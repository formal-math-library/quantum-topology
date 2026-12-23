import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.RootSystem.WeylPairing

/-!
# The Weyl group of `sl₂`

The Cartan subalgebra of `sl₂` is spanned by `h`, so a linear form on it is determined by its
value at `h`. The coroot of a root `α` is `h` or `-h`, according to the sign of `α(h) = ±2`; the
reflection in a root is `-1`, and an element of the Weyl group acts on the linear forms as `1` or
as `-1`, which determines it.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Sl2Chevalley

open SpecialLinear LieModule LieAlgebra.IsKilling Module

variable (K : Type*) [Field K] [CharZero K]

/-- A linear form on the Cartan subalgebra of `sl₂` is determined by its value at `h`. -/
theorem dual_ext {μ ν : Dual K (cartan K)} (hμν : μ (hCartan K) = ν (hCartan K)) : μ = ν := by
  ext x
  rw [eq_smul_hCartan K x, map_smul, map_smul, hμν]

/-- The coroot of a root `α` of `sl₂` is `(α(h) / 2) h`: it is `h` or `-h`. -/
theorem coroot_eq (α : (cartan K).root) :
    coroot α.1 = (α.1 (hCartan K) / 2) • hCartan K := by
  have hnz : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  have h2 := root_apply_coroot hnz
  rw [weight_apply K α.1 (coroot α.1)] at h2
  rw [eq_smul_hCartan K (coroot α.1)]
  congr 1
  rcases root_apply_hCartan K α with h | h <;> rw [h] at h2 ⊢
  · linear_combination h2 / 2
  · linear_combination -h2 / 2

/-- The value of a linear form at the coroot of a root of `sl₂`. -/
theorem apply_coroot (μ : Dual K (cartan K)) (α : (cartan K).root) :
    μ (coroot α.1) = α.1 (hCartan K) / 2 * μ (hCartan K) := by
  rw [coroot_eq, map_smul, smul_eq_mul]

/-- The reflection in a root of `sl₂` is `-1`. -/
theorem reflection_apply (α : (cartan K).root) (μ : Dual K (cartan K)) :
    (rootSystem (cartan K)).reflection α μ = -μ := by
  apply dual_ext
  rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul]
  change _ - μ (coroot α.1) * α.1 (hCartan K) = _
  rw [apply_coroot]
  rcases root_apply_hCartan K α with h | h <;> rw [h] <;> ring

/-- The reflection in a root of `sl₂`, as an element of the Weyl group, acts as `-1`. -/
theorem ofIdx_smul (α : (cartan K).root) (μ : Dual K (cartan K)) :
    RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α • μ = -μ :=
  reflection_apply K α μ

/-- An element of the Weyl group of `sl₂` acts on the linear forms as `1` or as `-1`. -/
theorem weylGroup_smul (w : (rootSystem (cartan K)).weylGroup) :
    (∀ μ : Dual K (cartan K), w • μ = μ) ∨ ∀ μ : Dual K (cartan K), w • μ = -μ := by
  obtain ⟨w, hw⟩ := w
  simp only [Subgroup.mk_smul]
  induction hw using RootPairing.weylGroup.induction with
  | mem α => exact Or.inr fun μ => reflection_apply K α μ
  | one => exact Or.inl fun μ => one_smul _ μ
  | mul x y hx hy ihx ihy =>
    rcases ihx with ihx | ihx <;> rcases ihy with ihy | ihy
    · exact Or.inl fun μ => by rw [mul_smul, ihy, ihx]
    · exact Or.inr fun μ => by rw [mul_smul, ihy, ihx]
    · exact Or.inr fun μ => by rw [mul_smul, ihy, ihx]
    · exact Or.inl fun μ => by rw [mul_smul, ihy, ihx, neg_neg]

/-- An element of the Weyl group of `sl₂` that acts as `1` on the linear forms is `1`. -/
theorem weylGroup_eq_one {w : (rootSystem (cartan K)).weylGroup}
    (hw : ∀ μ : Dual K (cartan K), w • μ = μ) : w = 1 :=
  RootPairing.weylGroup_ext _ fun μ => by rw [hw, one_smul]

/-- An element of the Weyl group of `sl₂` that acts as `-1` on the linear forms is the reflection
in any root. -/
theorem weylGroup_eq_ofIdx {w : (rootSystem (cartan K)).weylGroup}
    (hw : ∀ μ : Dual K (cartan K), w • μ = -μ) (α : (cartan K).root) :
    w = RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α :=
  RootPairing.weylGroup_ext _ fun μ => by rw [hw, ofIdx_smul]

/-- The reflection in a root of `sl₂` is not `1`. -/
theorem ofIdx_ne_one (α : (cartan K).root) :
    RootPairing.weylGroup.ofIdx (rootSystem (cartan K)) α ≠ 1 := fun h1 => by
  have h2 := ofIdx_smul K α ((rootSystem (cartan K)).root α)
  rw [h1, one_smul] at h2
  have h3 := congrArg (fun μ : Dual K (cartan K) => μ (hCartan K)) h2
  simp only [LinearMap.neg_apply, rootSystem_root_apply] at h3
  change α.1 (hCartan K) = -α.1 (hCartan K) at h3
  rcases root_apply_hCartan K α with h | h <;> rw [h] at h3 <;> norm_num at h3

/-- The value at `h` of the image of a root of `sl₂` under an element of the Weyl group. -/
theorem smul_root_apply_hCartan (w : (rootSystem (cartan K)).weylGroup) (α : (cartan K).root) :
    (w • α).1 (hCartan K) = (w • (rootSystem (cartan K)).root α) (hCartan K) := by
  rw [← RootPairing.root_weylGroup_smul]
  rfl

/-- When the positive roots of `sl₂` are those with the value `2` at `h`, an element of the Weyl
group that acts as `-1` sends every positive root to a root that is not positive. -/
theorem not_isPos_smul (b : (rootSystem (cartan K)).Base)
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    {w : (rootSystem (cartan K)).weylGroup} (hw : ∀ μ : Dual K (cartan K), w • μ = -μ)
    {β : (cartan K).root} (hβ : b.IsPos β) : ¬ b.IsPos (w • β) := fun hpos => by
  have h2 := (hb _).1 hpos
  rw [smul_root_apply_hCartan, hw, LinearMap.neg_apply] at h2
  have h3 : (rootSystem (cartan K)).root β (hCartan K) = 2 := (hb β).1 hβ
  rw [h3] at h2
  norm_num at h2

/-- When the positive roots of `sl₂` are those with the value `2` at `h`, an element of the Weyl
group that acts as `1` sends every positive root to a positive root. -/
theorem isPos_smul (b : (rootSystem (cartan K)).Base)
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)
    {w : (rootSystem (cartan K)).weylGroup} (hw : ∀ μ : Dual K (cartan K), w • μ = μ)
    {β : (cartan K).root} (hβ : b.IsPos β) : b.IsPos (w • β) := by
  refine (hb _).2 ?_
  rw [smul_root_apply_hCartan, hw]
  exact (hb β).1 hβ

/-- A vector of the root space of a root `α` of `sl₂` with `α(h) = 2` is a multiple of `e`. -/
theorem eq_smul_e_of_mem_rootSpace {χ : cartan K → K} (hχ : χ (hCartan K) = 2)
    {x : sl (Fin 2) K} (hx : x ∈ rootSpace (cartan K) χ) : x = x.val 0 1 • e K := by
  have h1 := rootSpace_subset_strictUpper K hχ hx
  rw [SetLike.mem_coe, mem_strictUpper_iff] at h1
  have h2 := decomp K x
  rwa [h1.1, h1.2, zero_smul, zero_smul, zero_add, add_zero] at h2

/-- A vector of the root space of a root `α` of `sl₂` with `α(h) = -2` is a multiple of `f`. -/
theorem eq_smul_f_of_mem_rootSpace {χ : cartan K → K} (hχ : χ (hCartan K) = -2)
    {x : sl (Fin 2) K} (hx : x ∈ rootSpace (cartan K) χ) : x = x.val 1 0 • f K := by
  have h1 := rootSpace_subset_strictLower K hχ hx
  rw [SetLike.mem_coe, mem_strictLower_iff] at h1
  have h2 := decomp K x
  rwa [h1.1, h1.2, zero_smul, zero_smul, add_zero, add_zero] at h2

end LieAlgebra.Sl2Chevalley
