import Canon.Lemmas.LieSuper.Classical

/-!
# The symmetry `α ↦ -1 - α` of `D(2,1;α)`

The exchange of the first and the third copy of `sl(2)`, together with the exchange of the first
and the third index of the tensors, carries the bracket of `DTwoOneSpace` with parameters
`σ₃`, `σ₂`, `σ₁` to the bracket with parameters `σ₁`, `σ₂`, `σ₃`.  For the parameters
`1 + α`, `-1`, `-α` this says that `D(2,1;α)` and `D(2,1;-1-α)` are the same.

* `LieSuperalgebraB.IsSubquotientOf.of_linearEquiv`: transport of a subquotient along a linear
  automorphism of the ambient space.
* `LieSuperalgebraB.swapPlaces_dTwoOneBracket`: the exchange of places and the bracket.
* `LieSuperalgebraB.isDTwoOneAlpha_neg_one_sub`: the symmetry.
-/

namespace LieSuperalgebraB

section Transfer

variable {R : Type*} {L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M]

/-- A linear automorphism of the ambient space that preserves the subspace, the degrees and the
subspace that is divided out, and that carries a bracket `b'` to a bracket `b`, carries
subquotients for `b` to subquotients for `b'`. -/
theorem IsSubquotientOf.of_linearEquiv {g : LieSuperalgebraB R L} {p : ZMod 2 → Submodule R M}
    {b b' : M → M → M} {S Z : Submodule R M} (h : g.IsSubquotientOf p b S Z) (τ : M ≃ₗ[R] M)
    (hS : ∀ x ∈ S, τ x ∈ S) (hS' : ∀ x ∈ S, τ.symm x ∈ S) (hZ : ∀ x, τ x ∈ Z ↔ x ∈ Z)
    (hp : ∀ i x, x ∈ p i → τ x ∈ p i) (hp' : ∀ i x, x ∈ p i → τ.symm x ∈ p i)
    (hb : ∀ x y, τ (b' x y) = b (τ x) (τ y)) : g.IsSubquotientOf p b' S Z := by
  obtain ⟨hcl, hgr, φ, hφs, hφk, hφp, hφb⟩ := h
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_, φ ∘ₗ (τ : M →ₗ[R] M).restrict hS, ?_, ?_, ?_, ?_⟩
  · have h1 := hS' _ (hcl _ (hS x hx) _ (hS y hy))
    rwa [← hb, τ.symm_apply_apply] at h1
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr (hS x hx))
    have hx' : x = τ.symm u + τ.symm v := by
      rw [← map_add, huv, τ.symm_apply_apply]
    rw [hx']
    exact Submodule.add_mem_sup ⟨hS' _ hu.1, hp' 0 _ hu.2⟩ ⟨hS' _ hv.1, hp' 1 _ hv.2⟩
  · intro y
    obtain ⟨s, rfl⟩ := hφs y
    refine ⟨⟨τ.symm s, hS' _ s.2⟩, ?_⟩
    rw [LinearMap.comp_apply]
    congr 1
    exact Subtype.ext (τ.apply_symm_apply _)
  · intro x
    rw [LinearMap.comp_apply, hφk]
    exact hZ x
  · intro i x hx
    rw [LinearMap.comp_apply]
    exact hφp i _ (hp i _ hx)
  · intro x y z hz
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    refine hφb _ _ _ ?_
    change τ z = b (τ x) (τ y)
    rw [hz, hb]

end Transfer

section DTwoOneSymmetry

variable {R : Type*} [CommRing R]

/-- The exchange of the first and the third place of `DTwoOneSpace`: of the first and the third
matrix, and of the first and the third index of the tensor. -/
def swapPlaces (R : Type*) [CommRing R] : DTwoOneSpace R ≃ₗ[R] DTwoOneSpace R where
  toFun X := ((X.1.2.2, X.1.2.1, X.1.1), swapOuter X.2)
  invFun X := ((X.1.2.2, X.1.2.1, X.1.1), swapOuter X.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `swapPlaces R` sends `((A, B, C), T)` to `((C, B, A), swapOuter T)`. -/
theorem swapPlaces_apply (X : DTwoOneSpace R) :
    swapPlaces R X = ((X.1.2.2, X.1.2.1, X.1.1), swapOuter X.2) :=
  rfl

/-- The exchange of the first and the third place carries the bracket with parameters
`σ₃`, `σ₂`, `σ₁` to the bracket with parameters `σ₁`, `σ₂`, `σ₃`. -/
theorem swapPlaces_dTwoOneBracket (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) :
    swapPlaces R (dTwoOneBracket σ₃ σ₂ σ₁ X Y) =
      dTwoOneBracket σ₁ σ₂ σ₃ (swapPlaces R X) (swapPlaces R Y) := by
  obtain ⟨⟨A, B, C⟩, T⟩ := X
  obtain ⟨⟨A', B', C'⟩, T'⟩ := Y
  rw [swapPlaces_apply, swapPlaces_apply, swapPlaces_apply]
  unfold dTwoOneBracket
  dsimp only
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · rfl
  · dsimp only
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply, swapLeft,
        swapOuter] <;> ring
  · rfl
  · dsimp only
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actFirst_apply, swapLeft, swapOuter] <;> ring

/-- A Lie superalgebra that is given by the bracket of `DTwoOneSpace` with parameters
`σ₁`, `σ₂`, `σ₃` is also given by the bracket with parameters `σ₃`, `σ₂`, `σ₁`. -/
theorem isSubquotientOf_dTwoOneBracket_swap {L : Type*} [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (σ₁ σ₂ σ₃ : R)
    (h : g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₁ σ₂ σ₃) (dTwoOneSubmodule R) ⊥) :
    g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₃ σ₂ σ₁) (dTwoOneSubmodule R) ⊥ := by
  refine h.of_linearEquiv (swapPlaces R) ?_ ?_ ?_ ?_ ?_ (swapPlaces_dTwoOneBracket σ₁ σ₂ σ₃)
  · intro x hx
    rw [mem_dTwoOneSubmodule] at hx ⊢
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  · intro x hx
    rw [mem_dTwoOneSubmodule] at hx ⊢
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  · intro x
    rw [Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]
  · intro i x hx
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [mem_dTwoOnePart_zero] at hx ⊢
      change swapOuter x.2 = 0
      rw [hx]
      rfl
    · rw [mem_dTwoOnePart_one] at hx ⊢
      change (x.1.2.2, x.1.2.1, x.1.1) = 0
      rw [hx]
      rfl
  · intro i x hx
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [mem_dTwoOnePart_zero] at hx ⊢
      change swapOuter x.2 = 0
      rw [hx]
      rfl
    · rw [mem_dTwoOnePart_one] at hx ⊢
      change (x.1.2.2, x.1.2.1, x.1.1) = 0
      rw [hx]
      rfl

/-- The Lie superalgebras `D(2,1;α)` and `D(2,1;-1-α)` are the same. -/
theorem isDTwoOneAlpha_neg_one_sub {L : Type*} [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (α : R) : g.IsDTwoOneAlpha (-1 - α) ↔ g.IsDTwoOneAlpha α := by
  have e1 : (1 : R) + (-1 - α) = -α := by ring
  have e2 : -(-1 - α) = 1 + α := by ring
  constructor
  · intro h
    have h' := isSubquotientOf_dTwoOneBracket_swap g _ _ _ h
    rwa [e1, e2] at h'
  · intro h
    have h' := isSubquotientOf_dTwoOneBracket_swap g _ _ _ h
    change g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket (1 + (-1 - α)) (-1) (-(-1 - α)))
      (dTwoOneSubmodule R) ⊥
    rwa [e1, e2]

end DTwoOneSymmetry

end LieSuperalgebraB
