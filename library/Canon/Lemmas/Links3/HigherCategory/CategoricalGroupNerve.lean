import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Normalised
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The nerve of a categorical group is a Duskin nerve

A categorical group `K` is a bicategory with one object. The normal simplices of its nerve are the
simplices of the Duskin nerve of this bicategory.

## Main results

* `Published2.DuskinNerve.normalisedNerveIso`: the isomorphism of simplicial sets.
* `Published2.DuskinNerve.exists_deformationRetraction_duskinNerve`: the Duskin nerve is a
  deformation retract of the nerve of `K`.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory Simplicial SSet stdSimplex
open FurtherTheory.FourthInvariant FurtherNotions.CategoricalGroupNerve

namespace Published2.DuskinNerve

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K] {n : ℕ}

/-- The simplex of the Duskin nerve that a normal simplex of the nerve of a categorical group is. -/
def ofNormal {s : Simplex K (Fin (n + 1))} (hs : IsNormal s) :
    Diagram (Δ[n] : SSet.{max u v}) (MonoidalSingleObj K) where
  obj _ := MonoidalSingleObj.star K
  map e := s.edge _ _ (le_of_edge e)
  comp {_ _ _ e f _} _ := asIso (s.triangle (le_of_edge e) (le_of_edge f))
  map_id x := (hs (x 0)).choose
  comp_idComp e := by
    refine (triangle_eq_unitEdgeLeft (hs _).choose_spec (le_of_edge e)).trans ?_
    rw [unitEdgeLeft, eqToIso.hom, MonoidalCategory.eqToHom_whiskerRight]
    rfl
  comp_compId e := by
    refine (triangle_eq_unitEdgeRight (hs _).choose_spec (le_of_edge e)).trans ?_
    rw [unitEdgeRight, eqToIso.hom, MonoidalCategory.whiskerLeft_eqToHom]
    rfl
  comp_assoc {_ _ _ _ ab bc cd _ _ _} _ _ _ _ _ _ _ _ _ :=
    s.triangle_assoc (le_of_edge ab) (le_of_edge bc) (le_of_edge cd)

/-- The tetrahedron with the vertices `i`, `j`, `l` and `m` of a standard simplex. -/
def stdTetrahedron {i j l m : Fin (n + 1)} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    (Δ[n] : SSet.{u}) _⦋3⦌ :=
  objMk ⟨![i, j, l, m], Fin.monotone_iff_le_succ.2 fun k => by fin_cases k <;> assumption⟩

variable (X : Diagram (Δ[n] : SSet.{max u v}) (MonoidalSingleObj K))

omit [IsCategoricalGroup K] in
/-- The edge from a vertex to itself is the unit object and multiplies by its unitor. -/
theorem comp_stdTriangle_self (i : Fin (n + 1)) :
    ∃ h : (X.map (stdEdge (le_refl i)) : K) = 𝟙_ K,
      ((X.comp (stdTriangle (le_refl i) (le_refl i))).hom :
        (X.map (stdEdge (le_refl i)) : K) ⊗ (X.map (stdEdge (le_refl i)) : K) ⟶
          (X.map (stdEdge (le_refl i)) : K)) = unitEdgeLeft (eqToIso h) _ := by
  have h : (X.map (stdEdge (le_refl i)) : K) = 𝟙_ K :=
    (congrArg X.map (stdEdge_refl i)).trans (X.map_id _)
  refine ⟨h, (X.comp_of_eq_idComp _ (stdEdge_refl i) (by ext j; fin_cases j <;> rfl)
    (congrArg (· ⊗ (X.map (stdEdge (le_refl i)) : K)) h)).trans ?_⟩
  rw [unitEdgeLeft, eqToIso.hom, MonoidalCategory.eqToHom_whiskerRight]
  rfl

/-- The normal simplex of the nerve of a categorical group that a simplex of the Duskin nerve is. -/
def toSimplex : Simplex K (Fin (n + 1)) where
  edge _ _ p := X.map (stdEdge p)
  triangle p q := (X.comp (stdTriangle p q)).hom
  triangle_assoc p q r := X.comp_assoc (stdTriangle q r) (stdTriangle (p.trans q) r)
    (stdTriangle p (q.trans r)) (stdTriangle p q) (stdTetrahedron p q r)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  exists_unit i := by
    obtain ⟨h, h'⟩ := comp_stdTriangle_self X i
    refine ⟨eqToIso h, ?_⟩
    rw [h', unitEdgeLeft, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
      leftUnitor_naturality]

/-- The simplex of the Duskin nerve is recovered. -/
theorem ofNormal_toSimplex : ofNormal (s := toSimplex X) (comp_stdTriangle_self X) = X :=
  Diagram.ext_heq (fun _ => rfl) (fun e => X.map_heq (stdEdge_edge e)) fun {_ _ _ e f _} t => by
    have h : (ofNormal (s := toSimplex X) (comp_stdTriangle_self X)).comp t =
        X.comp (stdTriangle (le_of_edge e) (le_of_edge f)) := Iso.ext rfl
    exact (heq_of_eq h).trans (X.comp_heq (stdTriangle_simplex t))

variable (K) in
/-- The normalised nerve of a categorical group is the Duskin nerve of the bicategory with one
object that it is. -/
def normalisedNerveIso :
    (normalisedNerve K : SSet.{max u v}) ≅ duskinNerve (MonoidalSingleObj K) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun s := ofNormal (n := n.unop.len) s.2
      invFun X := ⟨toSimplex (n := n.unop.len) X, comp_stdTriangle_self (n := n.unop.len) X⟩
      left_inv _ := rfl
      right_inv X := ofNormal_toSimplex (n := n.unop.len) X }) fun _ => rfl

variable (K) in
/-- **The Duskin nerve is a deformation retract.**  The strictly unital simplices of the nerve of a
categorical group `K` form the Duskin nerve of the bicategory with one object that `K` is, and this
is a deformation retract of the nerve of all simplices. -/
theorem exists_deformationRetraction_duskinNerve :
    ∃ (i : duskinNerve (MonoidalSingleObj K) ⟶ (classifyingSSet K : SSet.{max u v}))
      (r : (classifyingSSet K : SSet.{max u v}) ⟶ duskinNerve (MonoidalSingleObj K)),
      (∀ (n : ℕ) (X : Diagram Δ[n] (MonoidalSingleObj K)), i.app (.op ⦋n⦌) X = toSimplex X) ∧
        (∀ (n : ℕ) (s : Simplex K (Fin (n + 1))),
          IsNormal s ↔ ∃! X : Diagram Δ[n] (MonoidalSingleObj K), toSimplex X = s) ∧
        i ≫ r = 𝟙 _ ∧ Nonempty (SSet.Homotopy (𝟙 (classifyingSSet K)) (r ≫ i)) := by
  obtain ⟨r, hr, h⟩ := exists_deformationRetraction K
  refine ⟨(normalisedNerveIso K).inv ≫ (normalisedNerve K).ι, r ≫ (normalisedNerveIso K).hom,
    fun _ _ => rfl, fun n s => ⟨fun hs => ⟨ofNormal hs, rfl, fun X hX => ?_⟩, ?_⟩, ?_, ?_⟩
  · subst hX
    exact (ofNormal_toSimplex X).symm
  · rintro ⟨X, rfl, -⟩
    exact comp_stdTriangle_self X
  · rw [Category.assoc, reassoc_of% hr, Iso.inv_hom_id]
  · simpa using h

end Published2.DuskinNerve
