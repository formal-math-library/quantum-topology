import Canon.Lemmas.GeometricCanonicalBasis.GradedAction
import Canon.Lemmas.GeometricCanonicalBasis.ShiftedSummands
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Objects that are cut out by elements of an algebra

Let the elements of a graded algebra `R` act on an object by morphisms. Then idempotents of `R` cut
out summands of the object, and the elements of `R` that decompose a projective module decompose
these summands.

## Main results

* `IsGradedDecomposition`: the elements of `R` that decompose a graded module `R e`.
* `exists_iso_of_isGradedDecomposition`: the decomposition of the summand that `e` cuts out.
-/

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The idempotent `e` of a graded algebra is a sum of orthogonal idempotents that are equivalent to
the idempotents `ε (b j)`, by elements of degree `±(a (b j) + s j)`. So the graded module `R e` is
the direct sum of the modules `R ε (b j)`, shifted by `a (b j) + s j`. -/
def IsGradedDecomposition {K R β : Type*} [CommSemiring K] [Ring R] [Algebra K R]
    (𝒜 : ℤ → Submodule K R) (e : R) (ε : β → R) (a : β → ℤ) {n : ℕ} (b : Fin n → β)
    (s : Fin n → ℤ) : Prop :=
  ∃ x y : Fin n → R, (∀ j, x j ∈ 𝒜 (-(a (b j) + s j)) ∧ y j ∈ 𝒜 (a (b j) + s j)) ∧
    (∀ j, x j * ε (b j) = x j ∧ y j * e = y j) ∧ ∑ j, x j * y j = e ∧
    (∀ j, y j * x j = ε (b j)) ∧ ∀ j k, j ≠ k → y j * x k = 0

variable {K R M C : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup M] [Module K M]
  {ρ : R →ₐ[K] Module.End K M} [Category* C] [Preadditive C] [Linear K C] [HasShift C ℤ]
  {E L : C} {φ : M →ₗ[K] ∀ n : ℤ, ShiftedHom E L n}

omit [Preadditive C] [Linear K C] in
/-- A composition through the summands of an object. -/
theorem comp_shift_comp {A B Z : C} {u v w : ℤ} (i : A ⟶ L) (y : ShiftedHom L L u) (p : L ⟶ B)
    (i' : B ⟶ L) (x : ShiftedHom L L v) (p' : L ⟶ Z) (e : v + u = w) :
    ShiftedHom.comp (Y := B) (i ≫ y ≫ p⟦u⟧' ) (i' ≫ x ≫ p'⟦v⟧' ) e =
      i ≫ y.comp ((ShiftedHom.mk₀ (0 : ℤ) rfl (p ≫ i')).comp x (add_zero v)) e ≫ p'⟦w⟧' := by
  have h := (shiftFunctorAdd' C v u w e).inv.naturality p'
  dsimp at h
  rw [ShiftedHom.mk₀_comp]
  simp [ShiftedHom.comp, h]

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [IsIdempotentComplete C] [HasFiniteBiproducts C]
  {β : Type*} {𝒜 : ℤ → Submodule K R} {ε : β → R} (a : β → ℤ)

/-- Let the homogeneous elements of a graded algebra act on an object `L`, and let morphisms of
certain degrees be determined by their action. Then idempotents `ε b` of degree zero give objects
`M b` such that a summand of `L` cut out by an idempotent `e` is a direct sum of shifts of the `M b`
in the same way as `R e` is one of shifts of the `R ε b`. -/
theorem exists_iso_of_isGradedDecomposition
    (hex : ∀ N, ∀ r ∈ 𝒜 N, ∃ h : ShiftedHom L L N, ActsAs ρ φ h r) {T : Set ℤ}
    (hT : ∀ N ∈ T, ∀ h : ShiftedHom L L N, ActsAs ρ φ h 0 → h = 0) (h0 : 0 ∈ T)
    (hε : ∀ b, ε b ∈ 𝒜 0 ∧ ε b * ε b = ε b) :
    ∃ M : β → C, ∀ {X : C} (ι : X ⟶ L) (π : L ⟶ X) (e : R) {n : ℕ} (b : Fin n → β) (s : Fin n → ℤ),
      ι ≫ π = 𝟙 X → ActsAs ρ φ (ShiftedHom.mk₀ (0 : ℤ) rfl (π ≫ ι)) e →
        IsGradedDecomposition 𝒜 e ε a b s →
          (∀ j k, a (b k) + s k - (a (b j) + s j) ∈ T) →
            Nonempty (X ≅ ⨁ fun j => (M (b j))⟦s j⟧) := by
  have huniq {N : ℤ} (hN : N ∈ T) {h h' : ShiftedHom L L N} {r : R} (H : ActsAs ρ φ h r)
      (H' : ActsAs ρ φ h' r) : h = h' := by
    have H'' := H.add H'.neg
    rw [add_neg_cancel] at H''
    exact sub_eq_zero.1 ((sub_eq_add_neg h h').trans (hT N hN _ H''))
  have hsplit (b : β) : ∃ (N : C) (i : N ⟶ L) (p : L ⟶ N), i ≫ p = 𝟙 N ∧
      ActsAs ρ φ (ShiftedHom.mk₀ (0 : ℤ) rfl (p ≫ i)) (ε b) := by
    obtain ⟨h, H⟩ := hex 0 (ε b) (hε b).1
    obtain ⟨f, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective h
    have hf : f ≫ f = f := by
      refine (ShiftedHom.homEquiv (0 : ℤ) rfl).injective (huniq h0 ?_ H)
      have H' := H.mul H (add_zero 0)
      rw [(hε b).2] at H'
      simpa using H'
    obtain ⟨N, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split L f hf
    exact ⟨N, i, p, hip, by rw [hpi]; exact H⟩
  choose N i p hip hpi using hsplit
  refine ⟨fun b => (N b)⟦a b⟧, fun {X} ι π e n b s hιπ he h hs => ?_⟩
  obtain ⟨x, y, hxy, hxy', hsum, hyx, hyx'⟩ := h
  choose Y hY using fun j => hex _ (y j) (hxy j).2
  choose Z hZ using fun j => hex _ (x j) (hxy j).1
  have hmk {A B D D' : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ D') :
      f ≫ ShiftedHom.mk₀ (0 : ℤ) rfl g ≫ h⟦(0 : ℤ)⟧' = ShiftedHom.mk₀ (0 : ℤ) rfl (f ≫ g ≫ h) := by
    rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.mk₀_comp_mk₀, comp_mk₀_eq]
  suffices h : Nonempty (X ≅ ⨁ fun j => (N (b j))⟦a (b j) + s j⟧) from
    h.map fun Φ => Φ ≪≫ biproduct.mapIso fun j =>
      (shiftFunctorAdd' C (a (b j)) (s j) _ rfl).app (N (b j))
  refine nonempty_iso_biproduct_shift (fun j => ι ≫ Y j ≫ (p (b j))⟦a (b j) + s j⟧' )
    (fun j => i (b j) ≫ Z j ≫ π⟦-(a (b j) + s j)⟧' ) ?_ (fun j => ?_) fun j k hjk => ?_
  · simp only [comp_shift_comp]
    have h1 := ActsAs.sum Finset.univ fun j =>
      (hY j).mul ((hpi (b j)).mul (hZ j) (add_zero _)) (neg_add_cancel _)
    rw [Finset.sum_congr rfl fun j _ => congrArg (· * y j) (hxy' j).1, hsum] at h1
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, huniq h0 h1 he, hmk, Category.assoc, hιπ,
      Category.comp_id, hιπ]
  · have h1 := (hZ j).mul (he.mul (hY j) (add_zero _)) (add_neg_cancel _)
    rw [(hxy' j).2, hyx] at h1
    rw [comp_shift_comp, huniq h0 h1 (hpi (b j)), hmk, Category.assoc, hip, Category.comp_id, hip]
  · have h1 := (hZ j).mul (he.mul (hY k) (add_zero _)) rfl
    rw [(hxy' k).2, hyx' k j hjk.symm] at h1
    rw [comp_shift_comp, hT _ (by simpa only [sub_eq_add_neg] using hs j k) _ h1, zero_comp,
      comp_zero]

end ComparisonTheorems.GeometricCanonicalBasis
