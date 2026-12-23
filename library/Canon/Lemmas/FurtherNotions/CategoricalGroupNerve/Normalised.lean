/-
The normalised nerve of a categorical group.
-/
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The normalised nerve of a categorical group

A simplex of the nerve is normal if its edges from a vertex to itself are the unit object and
multiply by its unitor. These edges can be replaced by the unit object in any simplex, by the only
isomorphism that keeps their multiplication, and with them every edge that is the same object. The
replacement commutes with faces and degeneracies and is joined to the identity by a homotopy.

* `FurtherNotions.CategoricalGroupNerve.normalisedNerve K`: the simplicial set of normal simplices,
  Duskin's nerve of the 2-groupoid with one object.
* `FurtherNotions.CategoricalGroupNerve.exists_deformationRetraction`: it is a deformation retract of
  the nerve.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial SSet
open FurtherTheory.FourthInvariant

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

section Simplex

variable {ι : Type} [Preorder ι]

/-- The edges from a vertex to itself are the unit object and multiply by its unitor. -/
def IsNormal (x : Simplex K ι) : Prop :=
  ∀ i, ∃ h : x.edge i i le_rfl = 𝟙_ K,
    x.triangle (le_refl i) (le_refl i) = unitEdgeLeft (eqToIso h) _

/-- A simplex carried along identities is itself. -/
theorem transport_eqToIso (x : Simplex K ι) {e : ∀ i j : ι, i ≤ j → K}
    {φ : ∀ i j (p : i ≤ j), e i j p ≅ x.edge i j p} (h : ∀ i j p, e i j p = x.edge i j p)
    (hφ : ∀ i j p, φ i j p = eqToIso (h i j p)) : x.transport e φ = x := by
  obtain rfl : e = x.edge := funext fun i => funext fun j => funext fun p => h i j p
  exact Simplex.ext_triangle rfl fun p q => heq_of_eq (by simp [Simplex.transport, hφ])

open Classical in
/-- The unit object in place of an edge from a vertex labelled `1` that is the same object as the
edge from this vertex to itself; any other edge is kept. -/
def normalEdge (s : ι → Fin 2) (x : Simplex K ι) (i j : ι) (p : i ≤ j) : K :=
  if s i = 1 ∧ x.edge i j p = x.edge i i le_rfl then 𝟙_ K else x.edge i j p

open Classical in
/-- The new edge is isomorphic to the old one. -/
def normalEdgeIso (s : ι → Fin 2) (x : Simplex K ι) (i j : ι) (p : i ≤ j) :
    normalEdge s x i j p ≅ x.edge i j p :=
  if h : s i = 1 ∧ x.edge i j p = x.edge i i le_rfl then
    eqToIso (if_pos h) ≪≫ (exists_unitEdge x i).choose.symm ≪≫ eqToIso h.2.symm
  else eqToIso (if_neg h)

/-- A simplex made normal at the vertices that are labelled `1`. -/
def normaliseAt (s : ι → Fin 2) (x : Simplex K ι) : Simplex K ι :=
  x.transport (normalEdge s x) (normalEdgeIso s x)

/-- Without a vertex labelled `1` nothing changes. -/
theorem normaliseAt_of_ne {s : ι → Fin 2} (x : Simplex K ι) (h : ∀ i, s i ≠ 1) :
    normaliseAt s x = x :=
  transport_eqToIso x (fun i _ _ => if_neg fun hc => h i hc.1) fun i _ _ =>
    dif_neg fun hc => h i hc.1

/-- In a normal simplex nothing changes. -/
theorem IsNormal.normaliseAt_eq {x : Simplex K ι} (hx : IsNormal x) (s : ι → Fin 2) :
    normaliseAt s x = x := by
  refine transport_eqToIso x (fun i j p => ?_) fun i j p => ?_
  · rw [normalEdge]
    split_ifs with h
    exacts [(hx i).choose.symm.trans h.2.symm, rfl]
  · rw [normalEdgeIso]
    split_ifs with h
    · have key {A B C D : K} (p : A = B) (q : C = B) (r : C = D) :
          eqToIso p ≪≫ (eqToIso q).symm ≪≫ eqToIso r = eqToIso (p.trans (q.symm.trans r)) := by
        subst p q r
        simp
      have hε := (exists_unitEdge x i).choose_spec.symm.trans (hx i).choose_spec
      rw [unitEdgeLeft, unitEdgeLeft, cancel_mono] at hε
      rw [Iso.ext ((tensorRight (x.edge i i le_rfl)).map_injective hε)]
      exact key _ _ _
    · rfl

/-- With all vertices labelled `1` the simplex becomes normal. -/
theorem isNormal_normaliseAt {s : ι → Fin 2} (x : Simplex K ι) (h : ∀ i, s i = 1) :
    IsNormal (normaliseAt s x) := by
  intro i
  have key {E E' : K} (φ : E' ≅ E) (ε : E ≅ 𝟙_ K) :
      (φ.hom ⊗ₘ φ.hom) ≫ unitEdgeLeft ε E ≫ φ.inv = unitEdgeLeft (φ ≪≫ ε) E' := by
    rw [unitEdgeLeft, unitEdgeLeft, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]
    simp
  refine ⟨if_pos ⟨h i, rfl⟩, ?_⟩
  change ((normalEdgeIso s x i i le_rfl).hom ⊗ₘ (normalEdgeIso s x i i le_rfl).hom) ≫
    x.triangle (le_refl i) (le_refl i) ≫ (normalEdgeIso s x i i le_rfl).inv = _
  rw [(exists_unitEdge x i).choose_spec, key, normalEdgeIso, dif_pos ⟨h i, rfl⟩]
  simp
  rfl

end Simplex

variable (K) in
/-- The normalised nerve of a categorical group: the normal simplices of its nerve. -/
def normalisedNerve : (classifyingSSet K).Subcomplex where
  obj _ := {x | IsNormal x}
  map f _ hx i := hx (f.unop.toOrderHom i)

variable (K) in
/-- The homotopy that makes the simplices of the nerve normal, one vertex after the other. -/
def normalHomotopy : classifyingSSet K ⊗ Δ[1] ⟶ classifyingSSet K where
  app _ := ↾fun p => normaliseAt (stdSimplex.objEquiv p.2).toOrderHom p.1
  naturality _ _ _ := rfl

variable (K) in
/-- **The normalised nerve is a deformation retract of the nerve.** -/
theorem exists_deformationRetraction : ∃ r : classifyingSSet K ⟶ normalisedNerve K,
    (normalisedNerve K).ι ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (𝟙 (classifyingSSet K)) (r ≫ (normalisedNerve K).ι)) := by
  refine ⟨{ app n := ↾fun x => ⟨(ι₁ ≫ normalHomotopy K).app n x,
      isNormal_normaliseAt x fun _ => rfl⟩, naturality _ _ _ := rfl }, ?_,
    ⟨{ h := normalHomotopy K, h₀ := ?_, h₁ := rfl, rel := ?_ }⟩⟩
  · ext n x
    exact Subtype.ext (IsNormal.normaliseAt_eq x.2 _)
  · ext n x
    exact normaliseAt_of_ne x fun _ => (zero_ne_one : (0 : Fin 2) ≠ 1)
  · ext n x
    exact x.1.2.elim

end FurtherNotions.CategoricalGroupNerve

end
