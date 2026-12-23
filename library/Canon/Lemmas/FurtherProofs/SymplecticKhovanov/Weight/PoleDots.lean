/-
The limits of the dots at the poles over the middle of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleVolume

/-!
# Dots at the poles

Over the middle of the bigon the dots of the total space are the points where the first row has a
given root of the determinant as a common zero.  So this also holds for their limits at the poles.
There the first row is a multiple of a linear polynomial.  Its zero may be the root, or the other
factors are zero at the root.  In both cases this is one more condition on the pole, with a
derivative that does not depend on that of the function whose zeros are the poles.

## Main definitions

* `SymplecticKhovanov.IsPoleTarget.condition`: a function of the coordinates near the poles as a
  condition on the points of the target.

## Main results

* `SymplecticKhovanov.IsFirstRow.exists_conditions`: the poles at which the first row has a given
  zero.
* `SymplecticKhovanov.IsFirstRow.exists_conditions_totalDot`: the limits of the dots.
-/

open EmbeddedKahler FloerAnalysis Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

/-- The determinant changes only in its low coefficients. -/
theorem mixedDet_poleTail_mem {n : ℕ} (hn : n ≠ 0) (z u : Slice n) :
    mixedDet (poleMatrix z) (poleTail n u) ∈ degreeLT ℂ (2 * n - 1) := by
  have h1 := sub_mem (det_poleMatrix_sub_mem hn (z + (1 : ℂ) • u))
    (det_poleMatrix_sub_mem hn (z + (-1 : ℂ) • u))
  have h2 : C (1 / 2) * ((poleMatrix (z + (1 : ℂ) • u)).det - X ^ (2 * n) -
      ((poleMatrix (z + (-1 : ℂ) • u)).det - X ^ (2 * n))) =
        mixedDet (poleMatrix z) (poleTail n u) := by
    have h3 : (C (1 / 2) : ℂ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; simp
    simp only [Matrix.det_fin_two, poleMatrix_add_smul, mixedDet, C_neg, C_1]
    linear_combination (exp := 1) (poleMatrix z 0 0 * poleTail n u 1 1 +
      poleMatrix z 1 1 * poleTail n u 0 0 - poleMatrix z 0 1 * poleTail n u 1 0 -
        poleMatrix z 1 0 * poleTail n u 0 1) * h3
  exact h2 ▸ C_mul_mem_degreeLT _ h1

variable {m : ℕ} {μ : Fin (2 * (m + 1)) → ℂ}

/-- Where the second row is zero at a root of the determinant, a change of the coordinates without
change of the determinant gives it the value of the first row there. -/
theorem exists_poleTail_eval_eq (hμ : Function.Injective μ) {z : Slice (m + 1)}
    (hz : z ∈ poleSet (m + 1) (fibrePolynomial μ)) {t : ℂ}
    (h0 : ∀ b, (poleMatrix z 1 b).eval t = 0) :
    ∃ u : Slice (m + 1), poleFunction (m + 1) u = 0 ∧
      mixedDet (poleMatrix z) (poleTail (m + 1) u) = 0 ∧
        ∀ b, (poleTail (m + 1) u 1 b).eval t = (poleMatrix z 0 b).eval t := by
  set P := poleMatrix z with hP
  set b := fun c => (P 0 c).eval t with hb
  have h1 : ∀ a, ∃ F, C (b 0) * P a 1 - C (b 1) * P a 0 = (X - C t) * F := fun a =>
    dvd_iff_isRoot.2 <| by
      rw [IsRoot, eval_sub, eval_mul, eval_mul, eval_C, eval_C, sub_eq_zero]
      revert a
      exact Fin.forall_fin_two.2 ⟨mul_comm _ _, by rw [h0, h0, mul_zero, mul_zero]⟩
  choose F hF using h1
  have hC : P 1 0 - X ^ m ∈ degreeLT ℂ m := by
    have h : P 1 0 - X ^ m = poleTail (m + 1) z 1 0 := add_sub_cancel_right _ _
    exact h ▸ poleTail_mem m.succ_ne_zero z (by simp)
  have hE : P 1 1 ∈ degreeLT ℂ m := by
    have h : P 1 1 = poleTail (m + 1) z 1 1 := add_zero _
    exact h ▸ poleTail_mem m.succ_ne_zero z (by simp)
  have hm : (P 1 0).Monic := by
    have h := monic_X_pow_add (mem_degreeLT.1 hC)
    rwa [add_sub_cancel] at h
  have hd : (P 1 0).degree = m := by
    have h := degree_add_eq_left_of_degree_lt (p := (X : ℂ[X]) ^ m) (q := P 1 0 - X ^ m)
      (by rw [degree_X_pow]; exact mem_degreeLT.1 hC)
    rwa [add_sub_cancel, degree_X_pow] at h
  have hs : (F 1).eval t ≠ 0 := by
    have hz' : P.det = fibrePolynomial μ := hz
    have h2 : (fibrePolynomial μ).eval t = 0 := by
      rw [← hz', Matrix.det_fin_two, eval_sub, eval_mul, eval_mul, h0, h0, mul_zero, mul_zero,
        sub_zero]
    have h3 := (separable_prod_X_sub_C_iff.2 fun i j h =>
      hμ (sub_left_injective h)).eval₂_derivative_ne_zero (RingHom.id ℂ) h2
    have h4 := congrArg (fun Q => (derivative Q).eval t) (hF 1)
    change (derivative (fibrePolynomial μ)).eval t ≠ 0 at h3
    rw [← hz', Matrix.det_fin_two] at h3
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, eval_sub, eval_add,
      eval_mul, eval_C, eval_X, h0] at h3 h4
    refine fun h => h3 ?_
    rw [h] at h4
    linear_combination h4
  have hF1 : F 1 ∈ degreeLT ℂ m := by
    have h2 : (X - C t) * F 1 ∈ degreeLT ℂ (m + 1) := hF 1 ▸ sub_mem
      (degreeLT_mono m.le_succ (C_mul_mem_degreeLT _ hE)) (C_mul_mem_degreeLT _ (mem_degreeLT.2
        (hd.trans_lt (Nat.cast_lt.2 m.lt_succ_self))))
    rw [mem_degreeLT, degree_mul, degree_X_sub_C, add_comm, Nat.cast_add] at h2
    exact mem_degreeLT.2 ((WithBot.add_lt_add_iff_right WithBot.one_ne_bot).1 h2)
  set R := C (b 0) * F 0 %ₘ P 1 0 with hR
  set Q := C (b 1) * F 0 - C (b 0) * F 0 /ₘ P 1 0 * P 1 1 with hQ
  set c := (X * (C (b 0) * F 1)).coeff m
  have hR' : R ∈ degreeLT ℂ m := mem_degreeLT.2 (hd ▸ degree_modByMonic_lt _ hm)
  have hb1 := fun a => C_mul_mem_degreeLT a hF1
  have h2 : P 0 0 * (C (b 1) * F 1) + P 1 1 * R - P 0 1 * (C (b 0) * F 1) = P 1 0 * Q := by
    have h3 := modByMonic_add_div (C (b 0) * F 0) (P 1 0)
    rw [hR, hQ]
    linear_combination (exp := 1) P 1 1 * h3 - F 1 * hF 0 + F 0 * hF 1
  have hQ' : Q - C c * X ^ (m + 1) ∈ degreeLT ℂ (m + 1) := by
    obtain ⟨u, -, -, -, hu⟩ := exists_poleTail_eq 0 0 hR' (zero_mem _) (hb1 (b 0)) (hb1 (b 1))
    have h3 := mixedDet_poleTail_mem m.succ_ne_zero z u
    have h4 : mixedDet P (poleTail (m + 1) u) = P 1 0 * (Q - C c * X ^ (m + 1)) := by
      rw [mul_sub, ← h2, hu, mixedDet]
      change _ + _ - _ - _ * (0 + C c * X ^ (m + 1)) = _
      rw [zero_add]
      rfl
    rw [h4, show 2 * (m + 1) - 1 = m + (m + 1) by omega, mem_degreeLT, degree_mul, hd,
      Nat.cast_add] at h3
    exact mem_degreeLT.2 ((WithBot.add_lt_add_iff_left (WithBot.coe_ne_bot)).1 h3)
  obtain ⟨u, hu, -, -, hu'⟩ := exists_poleTail_eq 0 0 hR' hQ' (hb1 (b 0)) (hb1 (b 1))
  rw [sub_add_cancel] at hu'
  refine ⟨((F 1).eval t)⁻¹ • u, by rw [map_smul, hu, smul_zero], ?_, fun a => ?_⟩
  · have h3 : mixedDet P (poleTail (m + 1) u) = 0 := by
      rw [hu', mixedDet, ← sub_eq_zero.2 h2]
      rfl
    rw [mixedDet] at h3 ⊢
    simp only [map_smul, Matrix.smul_apply, mul_smul_comm, ← smul_add, ← smul_sub, h3, smul_zero]
  · have h3 : poleTail (m + 1) u 1 a = C (b a) * F 1 := by
      rw [hu']
      revert a
      exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    rw [map_smul, Matrix.smul_apply, eval_smul, h3, eval_mul, eval_C, smul_eq_mul, mul_left_comm,
      inv_mul_cancel₀ hs, mul_one]

section Target

variable {n : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}

/-- The vectors of the coordinates near the poles. -/
theorem exists_differentialAt_eq [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] (hn : n ≠ 0)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) (z : P) {u : Slice n}
    (hu : mixedDet (poleMatrix (κ z)) (poleTail n u) = 0) :
    ∃ v : Fin (2 * n) → ℂ, differentialAt (d := 2 * n) κ z v = u :=
  (mem_tangent_range_iff hκ).1 (hZ ▸ ((isRegularFibre_poleSet hn hμ).mem_tangent_iff
    (hZ ▸ mem_range_self z)).2 (funext fun k => by
      rw [fderiv_poleEquation_apply, hu, coeff_zero]
      rfl))

variable (h : IsPoleTarget ι κ j i) (hκ : IsKahlerEmbedding (d := 2 * n) κ)

/-- A function of the coordinates near the poles as a condition on the points of the target. -/
def IsPoleTarget.condition {U : Set (Slice n)} (hU : IsOpen U) (ℓ : Slice n →ₗ[ℂ] ℂ) (c : ℂ) :
    PointCondition (2 * n) X where
  source := i '' (κ ⁻¹' U)
  toFun := Function.extend i (fun z => ℓ (κ z) + c) 0
  isOpen_source := h.isLocalDiffeomorph.isOpenMap _ (hU.preimage hκ.1.contMDiff.continuous)
  contMDiffOn := by
    rintro _ ⟨z, -, rfl⟩
    refine ((h.isLocalDiffeomorph z).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [show Function.extend i (fun z => ℓ (κ z) + c) 0 ∘ i = fun z => ℓ (κ z) + c from
      funext fun z => h.injective.extend_apply _ _ z]
    exact ((((LinearMap.toContinuousLinearMap ℓ).contDiff.add contDiff_const).restrict_scalars
      ℝ).contMDiff.comp hκ.1.contMDiff) z

variable {U : Set (Slice n)} (hU : IsOpen U) {ℓ : Slice n →ₗ[ℂ] ℂ} {c : ℂ}

theorem IsPoleTarget.toFun_condition_comp :
    (h.condition hκ hU ℓ c).toFun ∘ i = fun z => ℓ (κ z) + c :=
  funext fun z => h.injective.extend_apply (fun z => ℓ (κ z) + c) 0 z

theorem IsPoleTarget.apply_mem_fibre_condition_iff (z : P) :
    i z ∈ (h.condition hκ hU ℓ c).fibre 0 ↔ κ z ∈ U ∧ ℓ (κ z) + c = 0 :=
  and_congr (h.injective.mem_set_image (s := κ ⁻¹' U))
    (congrFun (h.toFun_condition_comp hκ hU) z ▸ Iff.rfl)

theorem IsPoleTarget.form_condition {z : P} (hz : κ z ∈ U) (v : Fin (2 * n) → ℂ) :
    (h.condition hκ hU ℓ c).form (i z)
      (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) i z v) =
        ℓ (differentialAt (d := 2 * n) κ z v) := by
  have h1 := mfderiv_comp z (((h.condition hκ hU ℓ c).contMDiffOn.contMDiffAt
    ((h.condition hκ hU ℓ c).isOpen_source.mem_nhds ⟨z, hz, rfl⟩)).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
  rw [h.toFun_condition_comp hκ hU] at h1
  exact (congrArg (fun L => L v) h1).symm.trans (derivAt_comp hκ
    ((LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.add_const c) v)

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]

/-- Conditions are independent if they are so on the coordinates with a fixed determinant. -/
theorem IsPoleTarget.exists_form_condition_eq (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) {ν : Type*}
    [Nonempty ν] {ℓ : ν → Slice n →ₗ[ℂ] ℂ} {c : ν → ℂ}
    (hℓ : ∀ z ∈ U, z ∈ poleSet n (fibrePolynomial μ) → (∀ b, ℓ b z + c b = 0) → ∀ w : ν → ℂ,
      ∃ u, mixedDet (poleMatrix z) (poleTail n u) = 0 ∧ ∀ b, ℓ b u = w b) {x : X}
    (hx : ∀ b, x ∈ (h.condition hκ hU (ℓ b) (c b)).fibre 0) (w : ν → ℂ) :
    ∃ v : Fin (2 * n) → ℂ, ∀ b, (h.condition hκ hU (ℓ b) (c b)).form x v = w b := by
  obtain ⟨b₀⟩ := ‹Nonempty ν›
  obtain ⟨z, hz, rfl⟩ := (hx b₀).1
  obtain ⟨u, hu, hw⟩ := hℓ (κ z) hz (hZ ▸ mem_range_self z)
    (fun b => ((h.apply_mem_fibre_condition_iff hκ hU z).1 (hx b)).2) w
  obtain ⟨v, rfl⟩ := exists_differentialAt_eq hn hκ hμ hZ z hu
  exact ⟨_, fun b => (h.form_condition hκ hU hz v).trans (hw b)⟩

end Target

section Pairs

variable {m : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)}
  {j : M → X} {i : P → X} {r : X → Fin 2 → Fin (m + 1) → ℂ} {μ : Fin (2 * (m + 1)) → ℂ}

/-- **The poles at which the first row has a given zero** are common zeros of two functions with
independent derivatives, from a finite number of such pairs. -/
theorem IsFirstRow.exists_conditions (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
    (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ) (hμ : Function.Injective μ)
    (hY : range ι = fibre (m + 1) μ) (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {t : ℂ}
    (ht : (fibrePolynomial μ).eval t = 0) :
    ∃ G : Option (Fin 2) → Fin 2 → PointCondition (2 * (m + 1)) X,
      (∀ k x, (∀ b, x ∈ (G k b).fibre 0) → ∀ w : Fin 2 → ℂ, ∃ v, ∀ b, (G k b).form x v = w b) ∧
        ∀ x ∉ range j, (∀ b, (rowPolynomial (r x) b).eval t = 0) →
          ∃ k, ∀ b, x ∈ (G k b).fibre 0 := by
  let ℓ (a b : Fin 2) : Slice (m + 1) →ₗ[ℂ] ℂ :=
    leval t ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ poleTail (m + 1)
  have hℓ (z : Slice (m + 1)) (a b : Fin 2) :
      (poleMatrix z a b).eval t = ℓ a b z + (poleMatrix (0 : Slice (m + 1)) a b).eval t := by
    have h1 := poleMatrix_add_smul 0 z 1 a b
    rw [zero_add, one_smul, C_1, one_mul] at h1
    rw [h1, eval_add, add_comm]
    rfl
  have hU (b : Fin 2) : IsOpen {z : Slice (m + 1) | (poleMatrix z 0 b).eval t ≠ 0} := by
    have h1 := funext fun z => hℓ z 0 b
    exact isOpen_ne_fun (h1 ▸ (LinearMap.toContinuousLinearMap (ℓ 0 b)).continuous.add
      continuous_const) continuous_const
  refine ⟨fun k b => k.elim (h.condition hκ isOpen_univ
    (![poleFunction (m + 1), poleShift (m + 1) + (2 : ℂ) • poleSum (m + 1)] b) (![0, -t] b))
      fun a => h.condition hκ (hU a) (![poleFunction (m + 1), ℓ 1 a] b)
        (![0, (poleMatrix (0 : Slice (m + 1)) 1 a).eval t] b), ?_, ?_⟩
  · rintro (_ | a) x hx w
    · refine h.exists_form_condition_eq hκ isOpen_univ m.succ_ne_zero hμ hZ
        (fun z _ _ _ w => ?_) hx w
      obtain ⟨u, h1, h2, h3, h4⟩ := exists_poleTail_eq (m := m) (w 0) (w 1) (zero_mem _)
        (zero_mem _) (zero_mem _) (zero_mem _)
      refine ⟨u, ?_, Fin.forall_fin_two.2 ⟨h1, ?_⟩⟩
      · rw [h4, mixedDet]
        simp
      · change poleShift (m + 1) u + 2 * poleSum (m + 1) u = w 1
        rw [h2, h3]
        simp
    · refine h.exists_form_condition_eq hκ (hU a) m.succ_ne_zero hμ hZ
        (fun z hz hz' h0 w => ?_) hx w
      have h1 : ∀ b, (poleMatrix z 1 b).eval t = 0 := by
        have h1 : (poleMatrix z 1 a).eval t = 0 := (hℓ z 1 a).trans (h0 1)
        rw [← (hz' : (poleMatrix z).det = _), Matrix.det_fin_two, eval_sub, eval_mul,
          eval_mul] at ht
        obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
        · rw [h1, mul_zero, sub_zero] at ht
          exact Fin.forall_fin_two.2 ⟨h1, (mul_eq_zero.1 ht).resolve_left hz⟩
        · rw [h1, mul_zero, zero_sub, neg_eq_zero] at ht
          exact Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 ht).resolve_left hz, h1⟩
      obtain ⟨u, hu, hu', h2⟩ := exists_poleTail_eval_eq hμ hz' h1
      obtain ⟨v, hv, hv'⟩ := exists_poleTail_eq_zero m.succ_ne_zero
      refine ⟨(w 1 / (poleMatrix z 0 a).eval t) • u + w 0 • v, ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · rw [map_add, map_smul, map_smul, hv', smul_zero, add_zero]
        rw [mixedDet] at hu' ⊢
        simp only [Matrix.smul_apply, mul_smul_comm, ← smul_add, ← smul_sub, hu', smul_zero]
      · change poleFunction (m + 1) _ = _
        simp [hu, hv]
      · change ((poleTail (m + 1) _) 1 a).eval t = _
        rw [map_add, map_smul, map_smul, hv', smul_zero, add_zero, Matrix.smul_apply, eval_smul, h2]
        exact div_mul_cancel₀ _ hz
  · intro x hx h0
    obtain ⟨x, rfl⟩ | ⟨z, rfl, hz⟩ := h.exists_eq_or hY hZ x
    · exact absurd (mem_range_self x) hx
    rw [hr.apply_right] at h0
    simp only [rowPolynomial_poleRow_of_eq_zero hz, eval_mul, mul_eq_zero, forall_or_left,
      eval_sub, eval_X, eval_C] at h0
    rcases h0 with h0 | h0
    · refine ⟨none, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · exact (h.apply_mem_fibre_condition_iff hκ isOpen_univ z).2 ⟨mem_univ _, by simpa using hz⟩
      · refine (h.apply_mem_fibre_condition_iff hκ isOpen_univ z).2 ⟨mem_univ _, ?_⟩
        change poleShift (m + 1) (κ z) + 2 * poleSum (m + 1) (κ z) + -t = 0
        linear_combination -h0
    · obtain ⟨a, b, hab⟩ := exists_eval_ne_zero (hZ ▸ mem_range_self z :
        κ z ∈ poleSet (m + 1) (fibrePolynomial μ)) (fun i j h => hμ (sub_left_injective h)) t
      obtain rfl : a = 0 := by
        by_contra ha
        exact hab (by rw [show a = 1 by omega, h0])
      have key {ℓ c} := h.apply_mem_fibre_condition_iff hκ (hU b) (ℓ := ℓ) (c := c) z
      exact ⟨some b, Fin.forall_fin_two.2 ⟨key.2 ⟨hab, by simpa using hz⟩,
        key.2 ⟨hab, (hℓ (κ z) 1 b).symm.trans (h0 b)⟩⟩⟩

end Pairs

section Total

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Independent conditions on the first factor of a product. -/
theorem exists_form_comap_fst_eq {d n : ℕ} {X B ν : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
    {h : ν → PointCondition d X} {q : X × B} (hq : ∀ b, q.1 ∈ (h b).source)
    (hh : ∀ w : ν → ℂ, ∃ v, ∀ b, (h b).form q.1 v = w b) (w : ν → ℂ) :
    ∃ v ∈ verticalVectors d n, ∀ b,
      ((h b).comap (d := d + n) (contMDiff_fst.comp contMDiff_ofJoined)).form q v = w b := by
  obtain ⟨v, hv⟩ := hh w
  refine ⟨joinEquiv d n (v, 0), ?_, fun b => (derivAt_comp_fst v 0 ?_).trans (hv b)⟩
  · change ((joinEquiv d n).symm _).2 = 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · exact ((h b).contMDiffOn.contMDiffAt ((h b).isOpen_source.mem_nhds (hq b))).mdifferentiableAt
      (by simp)

variable {m N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [TopologicalSpace P]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ P]
  [TopologicalSpace X] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ X] {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)}
  {j : M → X} {i : P → X} {r : X → Fin 2 → Fin (m + 1) → ℂ} {μ : Fin (2 * (m + 1)) → ℂ}
  {a : Fin (2 * (m + 1))}
  (hv : ∀ b b', ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => rootValue μ (ι x) a b b')
  (hj : Manifold.IsChartExtension (Fin (2 * (m + 1)) → ℂ) j) {c : ℂ}

omit [TopologicalSpace P] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ P] in
/-- The limits of the dots over the middle of the bigon. -/
theorem IsFirstRow.eval_eq_zero_of_mem_closure (hr : IsFirstRow ι κ j i r)
    (hS : ∀ x, rootValue μ (ι x) a ∈ singularMatrices) {p : (X × (Fin N → ℂ)) × PlanePair}
    (hp : p ∈ closure ((totalDot hv hj N c).fibre 0)) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hq' : |q.2| ≤ 1 / 8) (hpq : p.2 = (rightCorner, stripForm planeBigon q)) (b : Fin 2) :
    (rowPolynomial (r p.1.1) b).eval (centred μ a) = 0 := by
  have h1 := eventually_mem_fibre_totalDot_iff (N := N) hv hj (c := c) hS hq hq'
  rw [← hpq] at h1
  have hc : Continuous fun p : (X × (Fin N → ℂ)) × PlanePair => r p.1.1 :=
    hr.contMDiff.continuous.comp (continuous_fst.comp continuous_fst)
  refine (isClosed_setOf_eval_rowPolynomial (centred μ a)).mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.1 hp).and_eventually (continuous_snd.continuousAt.eventually
      h1)).mono fun p' hp' => ?_) hc.continuousAt b
  obtain ⟨x, hx, -⟩ := (SymplecticKhovanov.mem_fibre_totalDot_iff hv hj).1 hp'.1
  have h2 := (hp'.2 x p'.1.2).1 (by rw [hx]; exact hp'.1)
  intro b
  rw [← hx, hr.apply_left, rowPolynomial_rowCoeff]
  exact congrFun h2 b

/-- **The limits of the dots at the poles** over the middle of the bigon are common zeros of two
conditions with independent derivatives, from a finite number of such pairs. -/
theorem IsFirstRow.exists_conditions_totalDot (hr : IsFirstRow ι κ j i r)
    (h : IsPoleTarget ι κ j i) (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ)
    (hμ : Function.Injective μ) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ))
    (hS : ∀ x, rootValue μ (ι x) a ∈ singularMatrices) :
    ∃ G : Option (Fin 2) → Fin 2 →
        PointCondition (2 * (m + 1) + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair),
      (∀ k p, (∀ b, p ∈ (G k b).fibre 0) → ∀ w : Fin 2 → ℂ,
        ∃ v ∈ verticalVectors (2 * (m + 1) + N) (1 + 1), ∀ b, (G k b).form p v = w b) ∧
      ∀ p ∈ closure ((totalDot hv hj N c).fibre 0), p.1.1 ∉ range j → ∀ q ∈ HeegaardFloer.strip,
        |q.2| ≤ 1 / 8 → p.2 = (rightCorner, stripForm planeBigon q) →
          ∃ k, ∀ b, p ∈ (G k b).fibre 0 := by
  obtain ⟨G, h1, h2⟩ := hr.exists_conditions h hκ hμ hY hZ (t := centred μ a) (by
    rw [fibrePolynomial, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [centred]))
  refine ⟨fun k b => ((G k b).comap (Z := X × (Fin N → ℂ)) (d := 2 * (m + 1) + N)
    (contMDiff_fst.comp contMDiff_ofJoined)).comap (contMDiff_fst.comp contMDiff_ofJoined),
      fun k p hp w => ?_,
      fun p hp hpj q hq hq' hpq => h2 p.1.1 hpj fun b =>
        hr.eval_eq_zero_of_mem_closure hv hj hS hp hq hq' hpq b⟩
  refine exists_form_comap_fst_eq (d := 2 * (m + 1) + N) (q := p) (h := fun b => (G k b).comap
    (contMDiff_fst.comp contMDiff_ofJoined)) (fun b => (hp b).1) (fun w => ?_) w
  obtain ⟨v, -, hv⟩ := exists_form_comap_fst_eq (n := N) (q := p.1) (fun b => (hp b).1)
    (h1 k p.1.1 hp) w
  exact ⟨v, hv⟩

end Total

end SymplecticKhovanov
