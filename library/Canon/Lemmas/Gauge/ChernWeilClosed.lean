/-
Chern–Weil forms are closed.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Gauge.ChernWeilPullback
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The Chern–Weil form is closed

An invariant form on a Lie algebra is infinitesimally invariant, and the curvature
`Ω = dA + [A, A]` of a one-form `A` satisfies the Bianchi identity: the cyclic sum of its
derivatives `D_u Ω (v, w)` is the cyclic sum of `[Ω (v, w), A u]`.  So the Chern–Weil form
`⟨Ω ∧ ⋯ ∧ Ω⟩` is closed, in every degree.

## Main results

* `LieGroup.invariantForms.sum_lie_eq_zero`: infinitesimal invariance.
* `LieGroup.bianchi`: the Bianchi identity on a normed space.
* `LieGroup.extDeriv_chernWeilForm`: the Chern–Weil form of a smooth one-form on a manifold is
  closed.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

section Signed

variable {n : ℕ} {α : Type*}

/-- A signed sum over the permutations changes by the sign of a permutation of the arguments. -/
theorem sum_sign_mul_comp_perm_real (f : (Fin n → α) → ℝ) (τ : Equiv.Perm (Fin n)) (w : Fin n → α) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * f ((w ∘ σ) ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * f (w ∘ σ) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have hs : Equiv.Perm.sign τ * Equiv.Perm.sign (σ * τ) = Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, mul_comm (Equiv.Perm.sign σ), ← mul_assoc, Int.units_mul_self,
      one_mul]
  rw [← mul_assoc, Equiv.coe_mulRight, ← Int.cast_mul, ← Units.val_mul, hs]
  rfl

/-- Alternating the first argument with the remaining ones, after these are alternated, is the
alternation of all the arguments. -/
theorem sum_neg_one_pow_mul_sum_sign (f : α → (Fin n → α) → ℝ) (w : Fin (n + 1) → α) :
    ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          f (w k) (k.removeNth w ∘ σ) =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        f ((w ∘ π) 0) (Fin.tail (w ∘ π)) := by
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  set e : Fin (n + 1) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) := fun kσ =>
    (kσ.1.cycleRange)⁻¹ * Equiv.Perm.decomposeFin.symm (0, kσ.2) with he
  have he0 : ∀ kσ, e kσ 0 = kσ.1 := fun kσ => by
    rw [he]
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have hes : ∀ kσ (j : Fin n), e kσ j.succ = kσ.1.succAbove (kσ.2 j) := fun kσ j => by
    rw [he]
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have hinj : Function.Injective e := by
    rintro ⟨k, σ⟩ ⟨k', σ'⟩ h
    have hk : k = k' := by
      have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π 0) h
      simpa only [he0] using this
    subst hk
    have hσ : σ = σ' := Equiv.ext fun j => by
      have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π j.succ) h
      simp only [hes] at this
      exact Fin.succAbove_right_injective this
    rw [hσ]
  have hbij : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).2 ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ]
  refine Fintype.sum_bijective e hbij _ _ fun kσ => ?_
  have hsign : Equiv.Perm.sign (e kσ) = (-1) ^ (kσ.1 : ℕ) * Equiv.Perm.sign kσ.2 := by
    rw [he]
    simp [Equiv.Perm.sign_mul, Fin.sign_cycleRange]
  have htail : Fin.tail (w ∘ e kσ) = kσ.1.removeNth w ∘ kσ.2 := by
    funext j
    simp [Fin.tail, hes, Fin.removeNth_apply]
  rw [htail, Function.comp_apply, he0, hsign, Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val,
    mul_assoc]
  simp

end Signed

namespace LieGroup

section Algebra

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The three positions `0`, `2i + 1`, `2i + 2` of the `i`-th derivative term, permuted
cyclically. -/
def cyclePerm {q : ℕ} (i : Fin q) : Equiv.Perm (Fin (2 * q + 1)) :=
  Equiv.swap 0 ⟨2 * i + 1, by omega⟩ * Equiv.swap ⟨2 * i + 1, by omega⟩ ⟨2 * i + 2, by omega⟩

/-- The cyclic permutation of three positions is even. -/
theorem sign_cyclePerm {q : ℕ} (i : Fin q) : Equiv.Perm.sign (cyclePerm i) = 1 := by
  rw [cyclePerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, Equiv.Perm.sign_swap]
  · rfl
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

/-- The cyclic permutation moves the first position to the second. -/
theorem cyclePerm_zero {q : ℕ} (i : Fin q) : cyclePerm i 0 = ⟨2 * i + 1, by omega⟩ := by
  simp [cyclePerm, Equiv.swap_apply_def, Fin.ext_iff]

/-- The cyclic permutation moves the second position to the third. -/
theorem cyclePerm_fst {q : ℕ} (i : Fin q) :
    cyclePerm i ⟨2 * i + 1, by omega⟩ = ⟨2 * i + 2, by omega⟩ := by
  simp [cyclePerm, Equiv.swap_apply_def, Fin.ext_iff]

/-- The cyclic permutation moves the third position to the first. -/
theorem cyclePerm_snd {q : ℕ} (i : Fin q) : cyclePerm i ⟨2 * i + 2, by omega⟩ = 0 := by
  simp [cyclePerm]

/-- The cyclic permutation fixes the other positions. -/
theorem cyclePerm_of_ne {q : ℕ} (i : Fin q) {m : Fin (2 * q + 1)} (h0 : (m : ℕ) ≠ 0)
    (h1 : (m : ℕ) ≠ 2 * i + 1) (h2 : (m : ℕ) ≠ 2 * i + 2) : cyclePerm i m = m := by
  simp [cyclePerm, Equiv.swap_apply_def, Fin.ext_iff, h0, h1, h2]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- If the cyclic sum of `T` is that of `(u, v, w) ↦ [Ω (v, w), α u]`, then the alternation of
`∑ᵢ ⟨Ω, …, T, …, Ω⟩`, with `T` in the `i`-th slot, vanishes by infinitesimal invariance. -/
theorem sum_sign_mul_sum_slot_eq_zero {q : ℕ} (P : MultilinearMap ℝ (fun _ : Fin q => E) ℝ)
    (B : E →L[ℝ] E →L[ℝ] E)
    (hinv : ∀ (η : E) (X : Fin q → E), ∑ i, P (update X i (B (X i) η)) = 0)
    (Ω : F → F → E) (α : F → E) (T : F → F → F → E)
    (hT : ∀ u v w, T u v w + T v w u + T w u v =
      B (Ω v w) (α u) + B (Ω w u) (α v) + B (Ω u v) (α w))
    (z : Fin (2 * q + 1) → F) :
    ∑ π : Equiv.Perm (Fin (2 * q + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (∑ i : Fin q, P (update (fun j : Fin q => Ω ((z ∘ π) ⟨2 * j + 1, by omega⟩)
        ((z ∘ π) ⟨2 * j + 2, by omega⟩)) i
          (T ((z ∘ π) 0) ((z ∘ π) ⟨2 * i + 1, by omega⟩)
            ((z ∘ π) ⟨2 * i + 2, by omega⟩)))) = 0 := by
  set X : (Fin (2 * q + 1) → F) → Fin q → E := fun y j =>
    Ω (y ⟨2 * j + 1, by omega⟩) (y ⟨2 * j + 2, by omega⟩) with hX
  set f : Fin q → (Fin (2 * q + 1) → F) → ℝ := fun i y =>
    P (update (X y) i (T (y 0) (y ⟨2 * i + 1, by omega⟩) (y ⟨2 * i + 2, by omega⟩))) with hf
  set g : Fin q → (Fin (2 * q + 1) → F) → ℝ := fun i y =>
    P (update (X y) i (B (X y i) (α (y 0)))) with hg
  have hcyc : ∀ (i : Fin q) (y : Fin (2 * q + 1) → F),
      f i y + f i (y ∘ cyclePerm i) + f i ((y ∘ cyclePerm i) ∘ cyclePerm i) =
        g i y + g i (y ∘ cyclePerm i) + g i ((y ∘ cyclePerm i) ∘ cyclePerm i) := fun i y => by
    have hrest : ∀ (y : Fin (2 * q + 1) → F) (a : E),
        update (X (y ∘ cyclePerm i)) i a = update (X y) i a := fun y a => by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
        rw [update_of_ne hj, update_of_ne hj]
        simp only [hX, Function.comp_apply]
        rw [cyclePerm_of_ne i (by simp) (by simp; omega) (by simp; omega),
          cyclePerm_of_ne i (by simp) (by simp; omega) (by simp; omega)]
    simp only [hf, hg, hrest]
    simp only [← P.map_update_add]
    refine congrArg (fun a => P (update (X y) i a)) ?_
    simp only [hX, Function.comp_apply, cyclePerm_zero, cyclePerm_fst, cyclePerm_snd]
    exact hT _ _ _
  have h3 : ∀ i : Fin q,
      ∑ π : Equiv.Perm (Fin (2 * q + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) * f i (z ∘ π) =
        ∑ π : Equiv.Perm (Fin (2 * q + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) * g i (z ∘ π) := by
    intro i
    have hshift : ∀ φ : (Fin (2 * q + 1) → F) → ℝ,
        ∑ π : Equiv.Perm (Fin (2 * q + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) *
          (φ (z ∘ π) + φ ((z ∘ π) ∘ cyclePerm i) +
            φ (((z ∘ π) ∘ cyclePerm i) ∘ cyclePerm i)) =
        3 * ∑ π : Equiv.Perm (Fin (2 * q + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) * φ (z ∘ π) := by
      intro φ
      have h1 := sum_sign_mul_comp_perm_real φ (cyclePerm i) z
      have h2 := sum_sign_mul_comp_perm_real (fun y => φ (y ∘ cyclePerm i)) (cyclePerm i) z
      simp only [mul_add, Finset.sum_add_distrib]
      rw [h1, h2, h1, sign_cyclePerm]
      simp
      ring
    have h := hshift (f i)
    simp only [hcyc] at h
    rw [hshift (g i)] at h
    linarith
  calc _ = ∑ i : Fin q, ∑ π : Equiv.Perm (Fin (2 * q + 1)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * f i (z ∘ π) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : Fin q, ∑ π : Equiv.Perm (Fin (2 * q + 1)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * g i (z ∘ π) := Finset.sum_congr rfl fun i _ => h3 i
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun π _ => ?_
        rw [← Finset.mul_sum, show ∑ i, g i (z ∘ π) = 0 from hinv _ _, mul_zero]

end Algebra

section VectorSpace

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {A : F → F [⋀^Fin 1]→L[ℝ] E} {s : Set F} {z₀ : F}

/-- The curvature `dA + [A, A]` of a one-form on a normed space. -/
def localCurvature (B : E →L[ℝ] E →L[ℝ] E) (A : F → F [⋀^Fin 1]→L[ℝ] E) (s : Set F) (z u v : F) :
    E :=
  extDerivWithin A s z ![u, v] + B (A z ![u]) (A z ![v])

/-- The derivative of the curvature along a vector. -/
theorem hasFDerivWithinAt_localCurvature (B : E →L[ℝ] E →L[ℝ] E)
    (hA : ContDiffWithinAt ℝ 2 A s z₀) (hs : UniqueDiffOn ℝ s) (hz : z₀ ∈ s) (v w : F) :
    HasFDerivWithinAt (fun z => localCurvature B A s z v w)
      (fderivWithin ℝ (fun z => extDerivWithin A s z ![v, w]) s z₀ +
        ((B.flip (A z₀ ![w])).comp (fderivWithin ℝ (fun z => A z ![v]) s z₀) +
          (B (A z₀ ![v])).comp (fderivWithin ℝ (fun z => A z ![w]) s z₀))) s z₀ := by
  have h1 : DifferentiableWithinAt ℝ (fderivWithin ℝ A s) s z₀ :=
    (hA.fderivWithin_right hs (by norm_num) hz).differentiableWithinAt one_ne_zero
  have h2 : DifferentiableWithinAt ℝ (fun z => extDerivWithin A s z ![v, w]) s z₀ :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F E).differentiableAt
      |>.comp_differentiableWithinAt z₀ h1).continuousAlternatingMap_apply_const _
  have ha : ∀ u : F, DifferentiableWithinAt ℝ (fun z => A z ![u]) s z₀ := fun u =>
    (hA.differentiableWithinAt (by norm_num)).continuousAlternatingMap_apply_const _
  have hB := ContinuousLinearMap.hasFDerivWithinAt_of_bilinear (𝕜 := ℝ) B
    (ha v).hasFDerivWithinAt (ha w).hasFDerivWithinAt
  refine (h2.hasFDerivWithinAt.add hB).congr_fderiv ?_
  ext d
  simp [add_comm]

/-- The **Bianchi identity** on a normed space: for an antisymmetric bracket `B` with the Jacobi
identity, the cyclic sum of the derivatives of the curvature is that of `[Ω (v, w), A u]`. -/
theorem bianchi (B : E →L[ℝ] E →L[ℝ] E) (hB : ∀ a b, B b a = -B a b)
    (hJ : ∀ a b c, B (B b c) a + B (B c a) b + B (B a b) c = 0)
    (hA : ContDiffWithinAt ℝ 2 A s z₀) (hs : UniqueDiffOn ℝ s) (hc : z₀ ∈ closure (interior s))
    (hz : z₀ ∈ s) (u v w : F) :
    fderivWithin ℝ (fun z => localCurvature B A s z v w) s z₀ u +
        fderivWithin ℝ (fun z => localCurvature B A s z w u) s z₀ v +
        fderivWithin ℝ (fun z => localCurvature B A s z u v) s z₀ w =
      B (localCurvature B A s z₀ v w) (A z₀ ![u]) + B (localCurvature B A s z₀ w u) (A z₀ ![v]) +
        B (localCurvature B A s z₀ u v) (A z₀ ![w]) := by
  have hu := hs z₀ hz
  have h1 : DifferentiableWithinAt ℝ (fderivWithin ℝ A s) s z₀ :=
    (hA.fderivWithin_right hs (by norm_num) hz).differentiableWithinAt one_ne_zero
  have h2 : DifferentiableWithinAt ℝ (extDerivWithin A s) s z₀ :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F E).differentiableAt
      |>.comp_differentiableWithinAt z₀ h1
  have hdd : extDerivWithin (extDerivWithin A s) s z₀ ![u, v, w] = 0 := by
    rw [extDerivWithin_extDerivWithin_apply hA
      (by simp [minSmoothness_of_isRCLikeNormedField]) hs hc hz]
    rfl
  have r0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by
    funext i; fin_cases i <;> rfl
  have r1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by
    funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by
    funext i; fin_cases i <;> rfl
  rw [extDerivWithin_apply h2 hu, Fin.sum_univ_three, r0, r1, r2] at hdd
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, neg_one_sq, Matrix.cons_val] at hdd
  have hswap : fderivWithin ℝ (fun z => extDerivWithin A s z ![w, u]) s z₀ v =
      -fderivWithin ℝ (fun z => extDerivWithin A s z ![u, w]) s z₀ v := by
    have e : (fun z => extDerivWithin A s z ![w, u]) =
        -fun z => extDerivWithin A s z ![u, w] := by
      funext z
      have hs' : (![w, u] : Fin 2 → F) = ![u, w] ∘ Equiv.swap 0 1 := by
        funext i; fin_cases i <;> rfl
      rw [Pi.neg_apply, hs']
      exact (extDerivWithin A s z).toAlternatingMap.map_swap (v := (![u, w] : Fin 2 → F))
        (by decide)
    rw [e, fderivWithin_neg hu]
    rfl
  have hd : ∀ a b : F, extDerivWithin A s z₀ ![a, b] =
      fderivWithin ℝ (fun z => A z ![b]) s z₀ a - fderivWithin ℝ (fun z => A z ![a]) s z₀ b := by
    intro a b
    have q0 : Fin.removeNth 0 ![a, b] = ![b] := by funext i; fin_cases i; rfl
    have q1 : Fin.removeNth 1 ![a, b] = ![a] := by funext i; fin_cases i; rfl
    rw [extDerivWithin_apply (hA.differentiableWithinAt (by norm_num)) hu, Fin.sum_univ_two,
      q0, q1]
    simp [sub_eq_add_neg]
  rw [(hasFDerivWithinAt_localCurvature B hA hs hz v w).fderivWithin hu,
    (hasFDerivWithinAt_localCurvature B hA hs hz w u).fderivWithin hu,
    (hasFDerivWithinAt_localCurvature B hA hs hz u v).fderivWithin hu]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    localCurvature, map_add, hd, map_sub, sub_apply, hswap]
  rw [hB (fderivWithin ℝ (fun z => A z ![w]) s z₀ u) (A z₀ ![v]),
    hB (fderivWithin ℝ (fun z => A z ![u]) s z₀ v) (A z₀ ![w]),
    hB (fderivWithin ℝ (fun z => A z ![v]) s z₀ w) (A z₀ ![u])]
  linear_combination (norm := abel) hdd - hJ (A z₀ ![u]) (A z₀ ![v]) (A z₀ ![w])

/-- A form on a normed space whose values are the alternated products `⟨Ω, …, Ω⟩` is closed. -/
theorem extDerivWithin_eq_zero_of_eventuallyEq {q : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) ℝ) (B : E →L[ℝ] E →L[ℝ] E)
    (hB : ∀ a b, B b a = -B a b)
    (hJ : ∀ a b c, B (B b c) a + B (B c a) b + B (B a b) c = 0)
    (hinv : ∀ (η : E) (X : Fin q → E), ∑ i, P (update X i (B (X i) η)) = 0)
    (hA : ContDiffWithinAt ℝ 2 A s z₀) (hs : UniqueDiffOn ℝ s) (hc : z₀ ∈ closure (interior s))
    (hz : z₀ ∈ s) (c : ℝ) (ψ : F → F [⋀^Fin (2 * q)]→L[ℝ] ℝ)
    (hψ : ∀ v : Fin (2 * q) → F, (fun z => ψ z v) =ᶠ[𝓝[s] z₀] fun z =>
      c * ∑ σ : Equiv.Perm (Fin (2 * q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        P fun i => localCurvature B A s z (v (σ ⟨2 * i, by omega⟩))
          (v (σ ⟨2 * i + 1, by omega⟩))) :
    extDerivWithin ψ s z₀ = 0 := by
  have hu := hs z₀ hz
  by_cases hd : DifferentiableWithinAt ℝ ψ s z₀
  swap
  · ext w
    simp [extDerivWithin, fderivWithin_zero_of_not_differentiableWithinAt hd,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  set T : F → F → F → E := fun u a b =>
    fderivWithin ℝ (fun z => localCurvature B A s z a b) s z₀ u with hT
  set G : F → (Fin (2 * q) → F) → ℝ := fun u y => ∑ i : Fin q,
    P (update (fun j : Fin q => localCurvature B A s z₀ (y ⟨2 * j, by omega⟩)
      (y ⟨2 * j + 1, by omega⟩)) i (T u (y ⟨2 * i, by omega⟩) (y ⟨2 * i + 1, by omega⟩)))
    with hG
  have hder : ∀ (v : Fin (2 * q) → F) (u : F), fderivWithin ℝ (fun z => ψ z v) s z₀ u =
      c * ∑ σ : Equiv.Perm (Fin (2 * q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * G u (v ∘ σ) := by
    intro v u
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * q)), HasFDerivWithinAt (fun z => P fun i =>
        localCurvature B A s z (v (σ ⟨2 * i, by omega⟩)) (v (σ ⟨2 * i + 1, by omega⟩))) _ s z₀ :=
      fun σ => (P.hasFDerivAt _).comp_hasFDerivWithinAt z₀ (hasFDerivWithinAt_pi.2 fun i =>
        (hasFDerivWithinAt_localCurvature B hA hs hz _ _).differentiableWithinAt.hasFDerivWithinAt)
    rw [((hψ v).fderivWithin_eq ((hψ v).self_of_nhdsWithin hz)),
      ((HasFDerivWithinAt.fun_sum fun σ _ => (hterm σ).const_mul _).const_mul c).fderivWithin hu]
    simp only [_root_.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
      ContinuousLinearMap.pi_apply, hG, hT, Function.comp_apply]
  ext w
  rw [extDerivWithin_apply hd hu]
  simp only [hder, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  rw [sum_neg_one_pow_mul_sum_sign G w]
  refine mul_eq_zero_of_right _ ?_
  exact sum_sign_mul_sum_slot_eq_zero P.toMultilinearMap B hinv
    (localCurvature B A s z₀) (fun u => A z₀ ![u]) T
    (fun a b d => bianchi B hB hJ hA hs hc hz a b d) w

end VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ F HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold J ∞ X]

/-- An invariant form is infinitesimally invariant: `∑ᵢ ⟨X₁, …, [η, Xᵢ], …, X_p⟩ = 0`. -/
theorem invariantForms.sum_lie_eq_zero {p : ℕ} (pol : invariantForms I G p)
    (η : GroupLieAlgebra I G) (X : Fin p → GroupLieAlgebra I G) :
    ∑ i, pol.1 (update X i ⁅η, X i⁆) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set P : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℝ :=
    { toMultilinearMap := (show MultilinearMap ℝ (fun _ : Fin p => E) ℝ from pol.1)
      cont := MultilinearMap.continuous_of_finiteDimensional_real _ } with hP
  set a : Fin p → G → E := fun i g => @id E (adjoint I G g⁻¹ (X i)) with ha
  set z₁ : E := extChartAt I (1 : G) 1
  have hd : ∀ i, HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, E) 1 (a i))
      (show E →L[ℝ] E from mfderiv I 𝓘(ℝ, E) (a i) 1) (range I) z₁ := fun i =>
    (((contMDiff_adjoint_apply I).comp ((contMDiff_id.inv).prodMk contMDiff_const)
      ).mdifferentiableAt (x := (1 : G)) (by simp)).hasMFDerivAt.2
  have h := (P.hasFDerivAt fun i => writtenInExtChartAt I 𝓘(ℝ, E) 1 (a i) z₁
    ).comp_hasFDerivWithinAt z₁ (hasFDerivWithinAt_pi.2 hd)
  have hconst : ∀ g : G, P (fun i => a i g) = pol.1 X := fun g => pol.2.2 g⁻¹ X
  have h0 := (hasFDerivWithinAt_const (𝕜 := ℝ) (pol.1 X) z₁ (range I)).congr
    (f₁ := P ∘ fun z i => writtenInExtChartAt I 𝓘(ℝ, E) 1 (a i) z)
    (fun z _ => hconst _) (hconst _)
  have h1 := congrArg (fun L : E →L[ℝ] ℝ => L η) ((I.uniqueDiffOn _ (mem_range_self _)).eq h h0)
  have hbase : (fun i => writtenInExtChartAt I 𝓘(ℝ, E) 1 (a i) z₁) = fun i => @id E (X i) := by
    funext i
    show @id E (adjoint I G ((extChartAt I 1).symm z₁)⁻¹ (X i)) = _
    rw [extChartAt_to_inv, inv_one, show adjoint I G 1 = ContinuousLinearMap.id ℝ E from ?_]
    · rfl
    · unfold adjoint
      rw [show (fun h : G => 1 * h * (1 : G)⁻¹) = id from funext fun h => by simp, mfderiv_id]
      rfl
  rw [hbase] at h1
  have h2 : ∑ i, pol.1 (update X i (-⁅η, X i⁆)) = 0 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((ContinuousMultilinearMap.linearDeriv_apply P _ _).symm.trans h1)
    exact congrArg (fun b : E => P (update (fun i => @id E (X i)) i b))
      (mfderiv_adjoint_inv_apply I η (X i)).symm
  simpa only [MultilinearMap.map_update_neg, Finset.sum_neg_distrib, neg_eq_zero] using h2

/-- **The Chern–Weil form is closed** (Proposition A.5): for every invariant form and every smooth
one-form `Θ` on a manifold, `d ⟨Ω ∧ ⋯ ∧ Ω⟩ = 0`. -/
theorem extDeriv_chernWeilForm {p : ℕ} (pol : invariantForms I G p)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Manifold.IsSmoothForm J (oneForm Θ)) :
    Manifold.extDeriv J (invariantForms.chernWeilForm I J pol Θ) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B₀ : E →ₗ[ℝ] E →ₗ[ℝ] E := show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ]
      GroupLieAlgebra I G from LinearMap.mk₂ ℝ (fun a b => ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  let B : E →L[ℝ] E →L[ℝ] E := B₀.toContinuousBilinearMap
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) ℝ :=
    { toMultilinearMap := (show MultilinearMap ℝ (fun _ : Fin p => E) ℝ from pol.1)
      cont := MultilinearMap.continuous_of_finiteDimensional_real _ }
  have hskew : ∀ a b : GroupLieAlgebra I G, ⁅b, a⁆ = -⁅a, b⁆ := fun a b => (lie_skew b a).symm
  have hjac : ∀ a b c : GroupLieAlgebra I G, ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ + ⁅⁅a, b⁆, c⁆ = 0 := by
    intro a b c
    rw [hskew a ⁅b, c⁆, hskew b ⁅c, a⁆, hskew c ⁅a, b⁆, ← neg_add, ← neg_add, lie_jacobi,
      neg_zero]
  have hinv : ∀ (η : GroupLieAlgebra I G) (Y : Fin p → GroupLieAlgebra I G),
      ∑ i, pol.1 (update Y i ⁅Y i, η⁆) = 0 := by
    intro η Y
    simp only [hskew η, MultilinearMap.map_update_neg, Finset.sum_neg_distrib,
      invariantForms.sum_lie_eq_zero pol η Y, neg_zero]
  funext x
  set z₀ := extChartAt J x x
  refine extDerivWithin_eq_zero_of_eventuallyEq (A := Manifold.formInChartB J x (oneForm Θ))
    P B ?_ ?_ ?_ ?_ J.uniqueDiffOn (J.range_subset_closure_interior (mem_range_self _))
    (mem_range_self _) (2 ^ p : ℝ)⁻¹ _ ?_
  · exact hskew
  · exact hjac
  · exact hinv
  · exact ((hΘ x z₀ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).of_le ENat.LEInfty.out
  · intro v
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    set y := (extChartAt J x).symm z
    set D : F →L[ℝ] F := tangentCoordChange J x y y
    have hd : ∀ a b : F, extDerivWithin (formInChart I J Θ y) (range J) (extChartAt J y y)
        ![D a, D b] = extDerivWithin (Manifold.formInChartB J x (oneForm Θ)) (range J) z
          ![a, b] := by
      intro a b
      rw [← (formInChartB_oneForm_eventuallyEq Θ y).extDerivWithin_eq_of_mem (mem_range_self _),
        ← Manifold.formInChart_extDeriv hΘ x hz]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    refine (congrArg ((2 ^ p : ℝ)⁻¹ • ·)
      (MultilinearMap.alternatization_apply (chernWeilProduct I J pol Θ y).1 _)).trans ?_
    simp only [smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
    rw [Units.smul_def, zsmul_eq_mul]
    refine congrArg _ (congrArg pol.1 (funext fun i => ?_))
    set e := (Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2))) with he
    have h0 : e ⟨i, 0⟩ = ⟨2 * i, by omega⟩ := by
      ext; simp [he, finProdFinEquiv]
    have h1 : e ⟨i, 1⟩ = ⟨2 * i + 1, by omega⟩ := by
      ext; simp [he, finProdFinEquiv]; ring
    have hw : (fun j : Fin 2 => D (v (σ (e ⟨i, j⟩)))) =
        ![D (v (σ ⟨2 * i, by omega⟩)), D (v (σ ⟨2 * i + 1, by omega⟩))] := by
      funext j
      fin_cases j
      · exact congrArg (fun m => D (v (σ m))) h0
      · exact congrArg (fun m => D (v (σ m))) h1
    show @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I J Θ y) (range J)
        (extChartAt J y y) (fun j : Fin 2 => D (v (σ (e ⟨i, j⟩))))) +
        ⁅Θ y (D (v (σ (e ⟨i, 0⟩)))), Θ y (D (v (σ (e ⟨i, 1⟩))))⁆ = _
    rw [hw, h0, h1, hd]
    rfl

end LieGroup
