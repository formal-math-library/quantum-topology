import Canon.Lemmas.Homology.DifferentialModule
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Homology of a based differential module with a perfect matching off a critical set

Let `W` be a square matrix over a field with `W * W = 0`, indexed by a finite type `ι`, and let
`d` be the endomorphism `x ↦ x ᵥ* W` of `ι → K`.  Suppose the indices are divided into *critical*
ones, which `W` neither leaves nor enters, and the others, which an involution `τ` matches in
pairs `x ↔ τ x`, `x` *lower* and `τ x` *upper*, such that `W x (τ x) ≠ 0` and such that no other
upper index is reached from a lower index `x`.  Then the homology of `d` has the critical indices
as a basis; in particular its dimension is their number.

This is the cancellation of a cone of an isomorphism, written for one matrix: on the span of the
matched indices `h (τ x) = (W x (τ x))⁻¹ • x` is a contracting homotopy.

## Main results

* `DifferentialModule.Matching.mul_add_mul`: `W * H + H * W` is the projection along the critical
  indices.
* `DifferentialModule.Matching.homologyEquiv`: the homology is `{x // crit x} → K`.
* `DifferentialModule.Matching.finrank_homology`: its dimension is the number of critical indices.
-/

namespace DifferentialModule

namespace Matching

open Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The contracting homotopy of a matching, as a matrix: the entry at `(τ x, x)`, for a lower
non-critical index `x`, is the inverse of the entry of `W` at `(x, τ x)`; the other entries
vanish. -/
def homotopy (W : Matrix ι ι K) (crit : ι → Prop) [DecidablePred crit] (τ : ι → ι)
    (up : ι → Bool) : Matrix ι ι K :=
  fun y x => if ¬ crit x ∧ up x = false ∧ y = τ x then (W x y)⁻¹ else 0

section

variable (W : Matrix ι ι K) (crit : ι → Prop) [DecidablePred crit] (τ : ι → ι) (up : ι → Bool)

/-- The contraction identity of a matching: `W * H + H * W` is the diagonal matrix with entry
`0` at the critical indices and `1` at the others. -/
theorem mul_add_mul (hW : W * W = 0)
    (hτ : ∀ x, ¬ crit x → ¬ crit (τ x) ∧ τ (τ x) = x ∧ up (τ x) = !up x)
    (hne : ∀ x, ¬ crit x → up x = false → W x (τ x) ≠ 0)
    (huniq : ∀ x y, ¬ crit x → ¬ crit y → up x = false → up y = true → W x y ≠ 0 → y = τ x)
    (hout : ∀ u y, crit u → W u y = 0) (hin : ∀ u y, crit u → W y u = 0) :
    W * homotopy W crit τ up + homotopy W crit τ up * W =
      Matrix.diagonal fun x => if crit x then 0 else 1 := by
  ext a b
  have h1 : (W * homotopy W crit τ up) a b = W a (τ b) * homotopy W crit τ up (τ b) b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single (τ b) (fun y _ hy => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have : homotopy W crit τ up y b = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨-, -, h⟩
      exact hy h
    rw [this, mul_zero]
  have h2 : (homotopy W crit τ up * W) a b = homotopy W crit τ up a (τ a) * W (τ a) b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single (τ a) (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have : homotopy W crit τ up a x = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨hc, -, h⟩
      apply hx
      rw [h, (hτ x hc).2.1]
    rw [this, zero_mul]
  rw [Matrix.add_apply, h1, h2, Matrix.diagonal_apply]
  by_cases hca : crit a
  · -- a critical row
    have e1 : W a (τ b) = 0 := hout a _ hca
    have e2 : homotopy W crit τ up a (τ a) = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨hc, -, h⟩
      have := (hτ _ hc).1
      rw [← h] at this
      exact this hca
    rw [e1, e2]
    by_cases hab : a = b
    · subst hab; simp [hca]
    · simp [hab]
  by_cases hcb : crit b
  · -- a critical column, from a non-critical row
    have hab : a ≠ b := fun h => hca (h ▸ hcb)
    have e1 : homotopy W crit τ up (τ b) b = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨hc, -, -⟩
      exact hc hcb
    have e2 : W (τ a) b = 0 := hin b _ hcb
    rw [e1, e2]
    simp [hab]
  -- both indices are matched
  obtain ⟨hca', hτa, hupa⟩ := hτ a hca
  obtain ⟨hcb', hτb, hupb⟩ := hτ b hcb
  cases hpa : up a <;> cases hpb : up b
  · -- both lower
    have e2 : homotopy W crit τ up a (τ a) = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨-, h, -⟩
      rw [hupa, hpa] at h
      exact Bool.noConfusion h
    rw [e2, zero_mul, add_zero]
    by_cases hab : a = b
    · subst hab
      have : homotopy W crit τ up (τ a) a = (W a (τ a))⁻¹ := by
        unfold homotopy
        rw [if_pos ⟨hca, hpa, rfl⟩]
      rw [this, mul_inv_cancel₀ (hne a hca hpa)]
      simp [hca]
    · have : W a (τ b) = 0 := by
        by_contra h
        have h3 := huniq a (τ b) hca hcb' hpa (by rw [hupb, hpb]; rfl) h
        apply hab
        rw [← hτa, ← h3, hτb]
      rw [this, zero_mul]
      simp [hab]
  · -- a lower, b upper
    have hab : a ≠ b := by
      rintro rfl
      rw [hpa] at hpb
      exact Bool.noConfusion hpb
    have e1 : homotopy W crit τ up (τ b) b = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨-, h, -⟩
      rw [hpb] at h
      exact Bool.noConfusion h
    have e2 : homotopy W crit τ up a (τ a) = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨-, h, -⟩
      rw [hupa, hpa] at h
      exact Bool.noConfusion h
    rw [e1, e2]
    simp [hab]
  · -- a upper, b lower: the square of `W` vanishes
    have hab : a ≠ b := by
      rintro rfl
      rw [hpa] at hpb
      exact Bool.noConfusion hpb
    have hupa' : up (τ a) = false := by rw [hupa, hpa]; rfl
    have hupb' : up (τ b) = true := by rw [hupb, hpb]; rfl
    have e1 : homotopy W crit τ up (τ b) b = (W b (τ b))⁻¹ := by
      unfold homotopy
      rw [if_pos ⟨hcb, hpb, rfl⟩]
    have e2 : homotopy W crit τ up a (τ a) = (W (τ a) a)⁻¹ := by
      unfold homotopy
      rw [if_pos ⟨hca', hupa', hτa.symm⟩]
    have n1 : W b (τ b) ≠ 0 := hne b hcb hpb
    have n2 : W (τ a) a ≠ 0 := by
      have := hne (τ a) hca' hupa'
      rwa [hτa] at this
    -- the entry of `W * W` at `(τ a, τ b)` has exactly two terms
    have key : W (τ a) b * W b (τ b) + W (τ a) a * W a (τ b) = 0 := by
      have h0 : (W * W) (τ a) (τ b) = 0 := by rw [hW]; rfl
      rw [Matrix.mul_apply] at h0
      rw [← h0]
      symm
      have hba : b ≠ a := fun h => hab h.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)]
      rw [Finset.sum_eq_zero, add_zero]
      intro z hz
      have hza : z ≠ a := (Finset.mem_erase.1 hz).1
      have hzb : z ≠ b := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
      by_cases hcz : crit z
      · rw [hin z _ hcz, zero_mul]
      cases hpz : up z
      · have : W z (τ b) = 0 := by
          by_contra h
          have h3 := huniq z (τ b) hcz hcb' hpz hupb' h
          apply hzb
          rw [← (hτ z hcz).2.1, ← h3, hτb]
        rw [this, mul_zero]
      · have : W (τ a) z = 0 := by
          by_contra h
          have h3 := huniq (τ a) z hca' hcz hupa' hpz h
          apply hza
          rw [h3, hτa]
        rw [this, zero_mul]
    rw [e1, e2, if_neg hab]
    field_simp
    linear_combination key
  · -- both upper
    have e1 : homotopy W crit τ up (τ b) b = 0 := by
      unfold homotopy
      rw [if_neg]
      rintro ⟨-, h, -⟩
      rw [hpb] at h
      exact Bool.noConfusion h
    rw [e1, mul_zero, zero_add]
    have hupa' : up (τ a) = false := by rw [hupa, hpa]; rfl
    by_cases hab : a = b
    · subst hab
      have : homotopy W crit τ up a (τ a) = (W (τ a) a)⁻¹ := by
        unfold homotopy
        rw [if_pos ⟨hca', hupa', hτa.symm⟩]
      have n2 : W (τ a) a ≠ 0 := by
        have := hne (τ a) hca' hupa'
        rwa [hτa] at this
      rw [this, inv_mul_cancel₀ n2]
      simp [hca]
    · have : W (τ a) b = 0 := by
        by_contra h
        have h3 := huniq (τ a) b hca' hcb hupa' hpb h
        apply hab
        rw [h3, hτa]
      rw [this, mul_zero]
      simp [hab]

end

section Homology

variable (W : Matrix ι ι K) (crit : ι → Prop) [DecidablePred crit]

/-- The values of a cycle at the critical indices. -/
def restrict : LinearMap.ker W.vecMulLinear →ₗ[K] ({x // crit x} → K) :=
  (LinearMap.funLeft K K (Subtype.val : {x // crit x} → ι)) ∘ₗ
    (LinearMap.ker W.vecMulLinear).subtype

omit [DecidableEq ι] [DecidablePred crit] in
/-- The restriction of a cycle to the critical indices, evaluated. -/
theorem restrict_apply (f : LinearMap.ker W.vecMulLinear) (u : {x // crit x}) :
    restrict W crit f u = (f : ι → K) u := rfl

omit [DecidableEq ι] in
/-- Every function on the critical indices, extended by zero, is a cycle. -/
theorem restrict_surjective (hout : ∀ u y, crit u → W u y = 0) :
    Function.Surjective (restrict W crit) := by
  intro g
  refine ⟨⟨fun x => if h : crit x then g ⟨x, h⟩ else 0, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
    funext y
    rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : crit x
    · rw [hout x y hx, mul_zero]
    · rw [dif_neg hx, zero_mul]
  · funext u
    rw [restrict_apply]
    change (if h : crit u then g ⟨u, h⟩ else 0) = g u
    rw [dif_pos u.2]

variable (τ : ι → ι) (up : ι → Bool)

/-- The cycles vanishing at the critical indices are the boundaries. -/
theorem ker_restrict (hW : W * W = 0)
    (hτ : ∀ x, ¬ crit x → ¬ crit (τ x) ∧ τ (τ x) = x ∧ up (τ x) = !up x)
    (hne : ∀ x, ¬ crit x → up x = false → W x (τ x) ≠ 0)
    (huniq : ∀ x y, ¬ crit x → ¬ crit y → up x = false → up y = true → W x y ≠ 0 → y = τ x)
    (hout : ∀ u y, crit u → W u y = 0) (hin : ∀ u y, crit u → W y u = 0) :
    LinearMap.ker (restrict W crit) =
      (LinearMap.range W.vecMulLinear).submoduleOf (LinearMap.ker W.vecMulLinear) := by
  ext f
  rw [LinearMap.mem_ker]
  change restrict W crit f = 0 ↔ (f : ι → K) ∈ LinearMap.range W.vecMulLinear
  constructor
  · intro hf
    have hfu : ∀ x, crit x → (f : ι → K) x = 0 := fun x hx => congrFun hf ⟨x, hx⟩
    have hfW : Matrix.vecMul (f : ι → K) W = 0 := f.2
    have hid := mul_add_mul W crit τ up hW hτ hne huniq hout hin
    have h1 : Matrix.vecMul (f : ι → K) (Matrix.diagonal fun x => if crit x then (0 : K) else 1)
        = (f : ι → K) := by
      funext x
      rw [Matrix.vecMul_diagonal]
      by_cases hx : crit x
      · rw [if_pos hx, mul_zero, hfu x hx]
      · rw [if_neg hx, mul_one]
    refine ⟨Matrix.vecMul (f : ι → K) (homotopy W crit τ up), ?_⟩
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← hid, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hfW, Matrix.zero_vecMul, zero_add] at h1
    exact h1
  · rintro ⟨g, hg⟩
    funext u
    rw [restrict_apply, ← hg, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    exact Finset.sum_eq_zero fun x _ => by rw [hin u x u.2, mul_zero]

/-- The homology of a based differential module with a matching off the critical indices is
the space of functions on the critical indices: a class goes to the values of any of its
cycles there. -/
noncomputable def homologyEquiv (hW : W * W = 0)
    (hτ : ∀ x, ¬ crit x → ¬ crit (τ x) ∧ τ (τ x) = x ∧ up (τ x) = !up x)
    (hne : ∀ x, ¬ crit x → up x = false → W x (τ x) ≠ 0)
    (huniq : ∀ x y, ¬ crit x → ¬ crit y → up x = false → up y = true → W x y ≠ 0 → y = τ x)
    (hout : ∀ u y, crit u → W u y = 0) (hin : ∀ u y, crit u → W y u = 0) :
    (LinearMap.ker W.vecMulLinear ⧸
      (LinearMap.range W.vecMulLinear).submoduleOf (LinearMap.ker W.vecMulLinear)) ≃ₗ[K]
      ({x // crit x} → K) :=
  (Submodule.quotEquivOfEq _ _ (ker_restrict W crit τ up hW hτ hne huniq hout hin).symm).trans
    ((restrict W crit).quotKerEquivOfSurjective (restrict_surjective W crit hout))

/-- The dimension of the homology of a based differential module with a matching off the
critical indices is the number of critical indices. -/
theorem finrank_homology (hW : W * W = 0)
    (hτ : ∀ x, ¬ crit x → ¬ crit (τ x) ∧ τ (τ x) = x ∧ up (τ x) = !up x)
    (hne : ∀ x, ¬ crit x → up x = false → W x (τ x) ≠ 0)
    (huniq : ∀ x y, ¬ crit x → ¬ crit y → up x = false → up y = true → W x y ≠ 0 → y = τ x)
    (hout : ∀ u y, crit u → W u y = 0) (hin : ∀ u y, crit u → W y u = 0) :
    finrank K (LinearMap.ker W.vecMulLinear ⧸
      (LinearMap.range W.vecMulLinear).submoduleOf (LinearMap.ker W.vecMulLinear)) =
      Fintype.card {x // crit x} := by
  rw [(homologyEquiv W crit τ up hW hτ hne huniq hout hin).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

end Homology

end Matching

end DifferentialModule
