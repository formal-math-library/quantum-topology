/-
The relations of `sl_2` foams over a commutative ring are those over the integers.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FurtherTheory.PresentedBaseChange
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# `sl_2` foams over a commutative ring

The relations of foams have integral coefficients.  So the relations over a commutative ring `k` are
the integral ones, read with coefficients in `k`, and the foams over `k` between two ladders are
the extension of scalars of the integral foams.

* `FurtherTheory.PresentedBaseChange.isBaseChange_homOver`: extension of scalars for any presented
  2-category.
* `FurtherTheory.Sl2Foam.image_relations`, `FurtherTheory.Sl2Foam.image_relationsZero`: the
  relations of foams over `k`.
-/

open CategoryTheory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.PresentedBaseChange

variable {X L G k : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell ℤ L G)} {a : X} {x y : List L}

/-- The 2-morphisms over `k` are the extension of scalars of the integral ones. -/
theorem isBaseChange_homOver :
    IsBaseChange k (homOver k act reg dom cod R a x y).toIntLinearMap :=
  .of_lift_unique _ fun Q _ _ _ _ g => by
    let := Module.addCommMonoidToAddCommGroup k (M := Q)
    obtain ⟨g', hg, hu⟩ := existsUnique_lift_homOver (k := k) g.toAddMonoidHom
    exact ⟨g', LinearMap.ext hg, fun g'' h => hu g'' fun η => LinearMap.congr_fun h η⟩

/-- The same for any relations over `k` that are the integral ones, and for each degree. -/
theorem exists_isBaseChange {R' : X → List L → List L → Set (PreCell k L G)}
    (h : relationsOver k act reg dom cod R = R') (gdeg : G → ℤ) (a : X) (x y : List L) :
    ∃ φ : Hom₂ ℤ act reg dom cod R a x y →+ Hom₂ k act reg dom cod R' a x y,
      (∀ (ρ : PreCell ℤ L G) (hρ : ρ ∈ cells ℤ act reg dom cod a x y),
        φ (Hom₂.mk R ρ hρ) = Hom₂.mk R' (toRing k ρ) (toRing_mem_cells hρ)) ∧
      IsBaseChange k φ.toIntLinearMap ∧
      ∀ n : ℤ, Hom₂.degree gdeg R' a x y n =
        Submodule.span k (φ '' {η | η ∈ Hom₂.degree gdeg R a x y n}) := by
  subst h
  exact ⟨homOver k act reg dom cod R a x y, fun _ h => homOver_mk h, isBaseChange_homOver,
    degree_eq_span gdeg⟩

/-- If the extension of scalars of a direct sum is given, the span of a summand is the extension of
scalars of that summand. -/
theorem isBaseChange_summand {k M N ι : Type*} [CommRing k] [AddCommGroup M] [AddCommGroup N]
    [Module k N] [DecidableEq ι] {φ : M →+ N} (h : IsBaseChange k φ.toIntLinearMap)
    {A : ι → AddSubgroup M} (hA : DirectSum.IsInternal A) (i : ι) :
    IsBaseChange k ((φ.comp (A i).subtype).codRestrict (Submodule.span k (φ '' A i)) fun η =>
      Submodule.subset_span ⟨η, η.2, rfl⟩).toIntLinearMap := by
  refine .of_lift_unique _ fun Q _ _ _ _ g => ?_
  let := Module.addCommMonoidToAddCommGroup k (M := Q)
  let e : (DirectSum ι fun i => A i) ≃+ M := AddEquiv.ofBijective _ hA
  let p : M →+ A i := (DFinsupp.evalAddMonoidHom i).comp e.symm.toAddMonoidHom
  have hp (η : A i) : p η = η := by
    have h : e.symm η = DirectSum.of (fun i => A i) i η :=
      e.symm_apply_eq.2 (DirectSum.coeAddMonoidHom_of A i η).symm
    change e.symm η i = η
    rw [h]
    exact DFinsupp.single_eq_same
  have hl (η : A i) : h.lift (g ∘ₗ p.toIntLinearMap) (φ η) = g η :=
    (h.lift_eq _ _).trans (congrArg g (hp η))
  refine ⟨(h.lift (g ∘ₗ p.toIntLinearMap)).comp (Submodule.subtype _), LinearMap.ext hl,
    fun g' hg' => LinearMap.ext_on Submodule.span_span_coe_preimage ?_⟩
  rintro ⟨_, _⟩ ⟨η, hη, rfl⟩
  exact (LinearMap.congr_fun hg' ⟨η, hη⟩).trans (hl ⟨η, hη⟩).symm

/-- If the integral 2-morphisms of one degree are free of finite rank, so are those over `k`. -/
theorem free_finite_degree {R' : X → List L → List L → Set (PreCell k L G)}
    (h : relationsOver k act reg dom cod R = R') (gdeg : G → ℤ) {a : X} {x y : List L}
    {A : ℤ → AddSubgroup (Hom₂ ℤ act reg dom cod R a x y)} (hA : DirectSum.IsInternal A)
    (hA' : ∀ n η, η ∈ A n ↔ η ∈ Hom₂.degree gdeg R a x y n) {n : ℤ}
    (e : ∃ N : ℕ, Nonempty (A n ≃+ (Fin N → ℤ)))
    {D : Submodule k (Hom₂ k act reg dom cod R' a x y)}
    (hD : ∀ η, η ∈ D ↔ η ∈ Hom₂.degree gdeg R' a x y n) :
    Module.Free k D ∧ Module.Finite k D := by
  obtain ⟨φ, -, hφ, hn⟩ := exists_isBaseChange h gdeg a x y
  obtain ⟨N, ⟨e⟩⟩ := e
  obtain rfl : D = Submodule.span k (φ '' A n) := (Submodule.ext hD).trans ((hn n).trans
    (congrArg (fun s => Submodule.span k (φ '' s)) (Set.ext fun η => (hA' n η).symm)))
  have B := (isBaseChange_summand hφ hA n).basis (Module.Basis.ofEquivFun e.toIntLinearEquiv)
  exact ⟨.of_basis B, .of_basis B⟩

end FurtherTheory.PresentedBaseChange

namespace CategoryTheory.Bicategory.Shifted

/-- Between formal sums of shifted 1-morphisms the 2-morphisms are free of finite rank when the
homogeneous ones of each degree are. -/
theorem free_finite_formalSums {B k : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (h : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ) (D : Submodule k (f ⟶ g)),
      (∀ η, η ∈ D ↔ η ∈ Grading.deg f g n) → Module.Free k D ∧ Module.Finite k D)
    {a b : FormalSums (Shifted B)} (F G : a ⟶ b) :
    letI := formalSumsHomLinear k B hdeg a b
    Module.Free k (F ⟶ G) ∧ Module.Finite k (F ⟶ G) := by
  let := formalSumsHomLinear k B hdeg a b
  let D (i : F.ι) (j : G.ι) : Submodule k ((F.X i).1 ⟶ (G.X j).1) :=
    { Grading.deg (F.X i).1 (G.X j).1 ((F.X i).2 - (G.X j).2) with
      smul_mem' := fun r _ h => hdeg r h }
  have hD := fun i j => h _ _ _ (D i j) fun _ => Iff.rfl
  have := fun i j => (hD i j).1
  have := fun i j => (hD i j).2
  let E : (∀ i j, D i j) ≃ₗ[k] (F ⟶ G) :=
    { toFun := fun η i j => η i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun η i j => η i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨.of_equiv E, .equiv E⟩

end CategoryTheory.Bicategory.Shifted

namespace FurtherTheory.Sl2Foam

open PresentedBaseChange

variable {m : ℕ} (k : Type) [CommRing k] {x : Option (Labels m)} {u v : List (Rung m)}

/-- An elementary foam over `ℤ`, read over `k`. -/
@[simp]
theorem toRing_foamCell {lo hi : List (Rung m)} (p : Piece m lo hi) :
    toRing k (foamCell x u p v) = foamCell x u p v k := by
  unfold foamCell
  rcases wordAct Rung.act v x with _ | ℓ
  · exact map_zero _
  · dsimp only
    split_ifs
    · exact toRing_ι k _
    · exact map_zero _

/-- Closing and opening a rung labelled `2`, read over `k`. -/
@[simp]
theorem toRing_mergeSplit (a : Step m) :
    toRing k (mergeSplit x u a v) = mergeSplit x u a v k := by
  simp [mergeSplit]

/-- Passing two rungs past each other, read over `k`. -/
@[simp]
theorem toRing_pass (a b : Step m) : toRing k (pass x u a b v) = pass x u a b v k := by
  unfold pass
  split_ifs <;> simp

variable {k}

/-- An isotopy over `k` is one over `ℤ`. -/
theorem exists_isotopyRelation {ρ : Cell m k} (h : IsotopyRelation x u v ρ) :
    ∃ ρ' : Cell m, IsotopyRelation x u v ρ' ∧ toRing k ρ' = ρ := by
  cases h with
  | interchange p q mid => exact ⟨_, .interchange p q mid, by simp⟩
  | zigzag_left a hu => exact ⟨_, .zigzag_left a hu, by simp⟩
  | zigzag_right a hu => exact ⟨_, .zigzag_right a hu, by simp⟩
  | param_past r hu => exact ⟨_, .param_past r hu, by simp⟩
  | rungDot_create a => exact ⟨_, .rungDot_create a, by simp⟩
  | dot_past r j hs ht hu => exact ⟨_, .dot_past r j hs ht hu, by simp⟩
  | dot_source a ℓ hx h hu => exact ⟨_, .dot_source a ℓ hx h hu, by simp⟩
  | dot_target a ℓ hx h => exact ⟨_, .dot_target a ℓ hx h, by simp⟩
  | exchange_rotate a b h => exact ⟨_, .exchange_rotate a b h, by simp⟩
  | mergeSplit_rotate a => exact ⟨_, .mergeSplit_rotate a, by simp⟩
  | exchange_inverse a b h h' hu => exact ⟨_, .exchange_inverse a b h h' hu, by simp⟩
  | pass_triple a b c hab hbc hac h => exact ⟨_, .pass_triple a b c hab hbc hac h, by simp⟩
  | detour a ℓ hx hs ht => exact ⟨_, .detour a ℓ hx hs ht, by simp⟩
  | detour_inverse a ℓ hx hs ht => exact ⟨_, .detour_inverse a ℓ hx hs ht, by simp⟩
  | dot_exchange_left a b h => exact ⟨_, .dot_exchange_left a b h, by simp⟩
  | dot_exchange_right a b h => exact ⟨_, .dot_exchange_right a b h, by simp⟩

/-- A local relation over `k` is one over `ℤ`. -/
theorem exists_localRelation {ρ : Cell m k} (h : LocalRelation x u v ρ) :
    ∃ ρ' : Cell m, LocalRelation x u v ρ' ∧ toRing k ρ' = ρ := by
  obtain ⟨σ, hc, hd, h, rfl⟩ := h
  exact ⟨σ, ⟨σ, hc, hd, h, toRing_int σ⟩, rfl⟩

/-- An isotopy over `ℤ` is one over `k`. -/
theorem isotopyRelation_toRing {ρ : Cell m} (h : IsotopyRelation x u v ρ) :
    IsotopyRelation x u v (toRing k ρ) := by
  cases h <;>
    simp only [map_sub, map_mul, map_one, toRing_foamCell, toRing_mergeSplit, toRing_pass] <;>
    constructor <;> assumption

/-- A local relation over `ℤ` is one over `k`. -/
theorem localRelation_toRing {ρ : Cell m} (h : LocalRelation x u v ρ) :
    LocalRelation x u v (toRing k ρ) := by
  obtain ⟨σ, hc, hd, h, rfl⟩ := h
  exact ⟨σ, hc, hd, h, by rw [toRing_int]⟩

/-- **The relations of foams over `k`** are the integral ones. -/
theorem image_relations : toRing k '' relations x u v = relations x u v := by
  refine Set.ext fun ρ => ⟨?_, ?_⟩
  · rintro ⟨ρ, h | h | ⟨hx, hu, hv, rfl⟩, rfl⟩
    · exact .inl (isotopyRelation_toRing h)
    · exact .inr (.inl (localRelation_toRing h))
    · exact .inr (.inr ⟨hx, hu, hv, map_one _⟩)
  · rintro (h | h | ⟨hx, hu, hv, rfl⟩)
    · obtain ⟨ρ', h', rfl⟩ := exists_isotopyRelation h
      exact ⟨ρ', .inl h', rfl⟩
    · obtain ⟨ρ', h', rfl⟩ := exists_localRelation h
      exact ⟨ρ', .inr (.inl h'), rfl⟩
    · exact ⟨1, .inr (.inr ⟨hx, hu, hv, rfl⟩), map_one _⟩

/-- The same with vanishing parameter. -/
theorem image_relationsZero : toRing k '' relationsZero x u v = relationsZero x u v := by
  refine Set.ext fun ρ => ⟨?_, ?_⟩
  · rintro ⟨ρ, h | ⟨hu, hv, rfl⟩, rfl⟩
    · exact .inl (image_relations.subset ⟨ρ, h, rfl⟩)
    · exact .inr ⟨hu, hv, toRing_foamCell k _⟩
  · rintro (h | ⟨hu, hv, rfl⟩)
    · obtain ⟨ρ', h', rfl⟩ := image_relations.superset h
      exact ⟨ρ', .inl h', rfl⟩
    · exact ⟨_, .inr ⟨hu, hv, rfl⟩, toRing_foamCell k _⟩

end FurtherTheory.Sl2Foam
