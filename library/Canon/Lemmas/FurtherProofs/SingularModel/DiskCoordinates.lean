/-
Coordinates about a disk in the 3-sphere that is crossed by a curve at its centre.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyUnitary
import Canon.Lemmas.FurtherProofs.SingularModel.Submersion
import Canon.Lemmas.StatementNotions.Tubes.Chart

/-!
# Coordinates about a disk in the 3-sphere

A disk embedded in the sphere of unit quaternions has a coordinate `w` in the plane and a height
`h` over the disk near it.  If a curve crosses the disk at its centre, they can be chosen so that
the curve is the line `w = 0` near the centre.

## Main definition

* `FurtherProofs.SingularModel.diskNormal`: the normal of a disk.

## Main result

* `FurtherProofs.SingularModel.exists_diskCoordinates`
-/

open scoped Quaternion ContDiff Topology Manifold
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

/-- An imaginary quaternion, an imaginary quaternion that is not a multiple of it, their commutator
and one are independent. -/
theorem eq_zero_of_smul_add_eq_zero {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (h : ∀ a b : ℝ, a • p + b • q = 0 → a = 0 ∧ b = 0) {a b c d : ℝ}
    (h0 : a • p + b • q + c • (p * q - q * p) + d • (1 : ℍ[ℝ]) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  set n₁ := p.imJ * q.imK - p.imK * q.imJ with h₁
  set n₂ := p.imK * q.imI - p.imI * q.imK with h₂
  set n₃ := p.imI * q.imJ - p.imJ * q.imI with h₃
  have e₀ := congrArg (fun y : ℍ[ℝ] => y.re) h0
  have e₁ := congrArg (fun y : ℍ[ℝ] => y.imI) h0
  have e₂ := congrArg (fun y : ℍ[ℝ] => y.imJ) h0
  have e₃ := congrArg (fun y : ℍ[ℝ] => y.imK) h0
  simp [hp, hq] at e₀ e₁ e₂ e₃
  have hn : 0 < n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 := by
    by_contra hn
    have k₁ : n₁ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    have k₂ : n₂ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    have k₃ : n₃ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    have m₁ := h (-q.imI) p.imI (by ext <;> simp [hp, hq] <;> linarith)
    have m₂ := h (-q.imJ) p.imJ (by ext <;> simp [hp, hq] <;> linarith)
    have m₃ := h (-q.imK) p.imK (by ext <;> simp [hp, hq] <;> linarith)
    exact one_ne_zero (h 1 0 (by ext <;> simp [hp, m₁, m₂, m₃])).1
  have hc : c = 0 := by
    refine (mul_eq_zero.1 (?_ : c * (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) = 0)).resolve_right hn.ne'
    linear_combination (n₁ * e₁ + n₂ * e₂ + n₃ * e₃) / 2
  subst hc
  have hab := h a b (by ext <;> simp [hp, hq] <;> linarith)
  exact ⟨hab.1, hab.2, rfl, by simpa [hab] using h0⟩

variable {X : ℂ → ℍ[ℝ]}

/-- The normal of a disk in the sphere of unit quaternions. -/
def diskNormal (X : ℂ → ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  X z * (star (X z) * fderiv ℝ X z 1 * (star (X z) * fderiv ℝ X z Complex.I) -
    star (X z) * fderiv ℝ X z Complex.I * (star (X z) * fderiv ℝ X z 1))

/-- The velocities of a disk on the sphere are tangent to the sphere. -/
theorem inner_fderiv_disk_eq_zero (hX : ContDiff ℝ ∞ X) (hn : ∀ z, ‖X z‖ = 1) (z v : ℂ) :
    inner ℝ (X z) (fderiv ℝ X z v) = (0 : ℝ) :=
  inner_fderiv_eq_zero (hX.differentiable (by simp) z) (Eventually.of_forall hn) v

/-- The velocities of an immersed disk in the sphere, its normal and its position are
independent. -/
theorem eq_zero_of_diskNormal (hX : ContDiff ℝ ∞ X) (hn : ∀ z, ‖X z‖ = 1) {z : ℂ}
    (hi : Function.Injective (fderiv ℝ X z)) {v : ℂ} {r l : ℝ}
    (h : fderiv ℝ X z v + r • diskNormal X z + l • X z = 0) : v = 0 ∧ r = 0 ∧ l = 0 := by
  have h1 : star (X z) * X z = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
    simp
  have hre (v : ℂ) : (star (X z) * fderiv ℝ X z v).re = 0 := by
    refine Eq.trans ?_ (inner_fderiv_disk_eq_zero hX hn z v)
    rw [inner_eq_components]
    simp
  have hv (v : ℂ) : fderiv ℝ X z v = v.re • fderiv ℝ X z 1 + v.im • fderiv ℝ X z Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hab (a b : ℝ) (h3 : a • (star (X z) * fderiv ℝ X z 1) +
      b • (star (X z) * fderiv ℝ X z Complex.I) = 0) : a = 0 ∧ b = 0 := by
    have h4 : star (X z) * fderiv ℝ X z ⟨a, b⟩ = 0 := by
      rw [hv, mul_add, mul_smul_comm, mul_smul_comm]
      exact h3
    have h5 := hi (((mul_eq_zero.1 h4).resolve_left
      (star_ne_zero.2 fun h => by simpa [h] using hn z)).trans (map_zero _).symm)
    exact ⟨congrArg Complex.re h5, congrArg Complex.im h5⟩
  have h2 := congrArg (fun y => star (X z) * y) h
  simp only [mul_add, mul_smul_comm, diskNormal, ← mul_assoc, h1, one_mul, mul_zero] at h2
  rw [hv v, mul_add, mul_smul_comm, mul_smul_comm] at h2
  obtain ⟨ha, hb, hr, hl⟩ := eq_zero_of_smul_add_eq_zero (hre 1) (hre Complex.I) hab
    (by simpa only [mul_assoc] using h2)
  exact ⟨Complex.ext ha hb, hr, hl⟩

/-- Coordinates about a disk in the sphere that is crossed by a curve at its centre. -/
theorem exists_diskCoordinates (hX : ContDiff ℝ ∞ X) (hn : ∀ z, ‖X z‖ = 1)
    (hi : ∀ z, ‖z‖ ≤ 1 → Function.Injective (fderiv ℝ X z)) (hj : Set.InjOn X (closedBall 0 1))
    {c : ℝ → ℍ[ℝ]} (hc : ContDiff ℝ ∞ c) (hcn : ∀ s, ‖c s‖ = 1) {t : ℝ} (hct : c t = X 0)
    (hd : ∀ v, fderiv ℝ X 0 v ≠ deriv c t) :
    ∃ (V : Set ℍ[ℝ]) (w : ℍ[ℝ] → ℂ) (h : ℍ[ℝ] → ℝ), IsOpen V ∧ ContDiffOn ℝ ∞ w V ∧
      ContDiffOn ℝ ∞ h V ∧ (∀ z, ‖z‖ ≤ 1 → X z ∈ V ∧ w (X z) = z ∧ h (X z) = 0) ∧
      (∀ y ∈ V, ‖y‖ = 1 → h y = 0 → y = X (w y)) ∧
      (∀ y ∈ V, ‖y‖ = 1 → w y = 0 → ∃ s, y = c s) ∧ (∀ᶠ s in 𝓝 t, w (c s) = 0) ∧
      ∀ z, ‖z‖ ≤ 1 → ∀ v, inner ℝ (X z) v = (0 : ℝ) → fderiv ℝ h (X z) v = 0 →
        v = fderiv ℝ X z (fderiv ℝ w (X z) v) := by
  have hX' (v : ℂ) : ContDiff ℝ ∞ fun z => fderiv ℝ X z v :=
    (hX.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hstar : ContDiff ℝ ∞ fun z => star (X z) := LinearTransport.contDiff_quaternion_star.comp hX
  have hN : ContDiff ℝ ∞ (diskNormal X) := hX.mul
    (((hstar.mul (hX' 1)).mul (hstar.mul (hX' Complex.I))).sub
      ((hstar.mul (hX' Complex.I)).mul (hstar.mul (hX' 1))))
  obtain ⟨a, r, l, harl⟩ : ∃ (a : ℂ) (r l : ℝ),
      fderiv ℝ X 0 a + r • diskNormal X 0 + l • X 0 = deriv c t := by
    let B : ℂ × ℝ × ℝ →ₗ[ℝ] ℍ[ℝ] := (fderiv ℝ X 0).toLinearMap.coprod
      ((LinearMap.toSpanSingleton ℝ _ (diskNormal X 0)).coprod
        (LinearMap.toSpanSingleton ℝ _ (X 0)))
    have hB : Function.Injective B := (injective_iff_map_eq_zero _).2 fun p hp => by
      obtain ⟨h1, h2, h3⟩ := eq_zero_of_diskNormal hX hn (hi 0 (by simp))
        ((add_assoc _ _ _).trans hp)
      exact Prod.ext h1 (Prod.ext h2 h3)
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex])).1 hB (deriv c t)
    exact ⟨p.1, p.2.1, p.2.2, (add_assoc _ _ _).trans hp⟩
  have hr : r ≠ 0 := by
    rintro rfl
    have h1 := congrArg (fun v => (inner ℝ (X 0) v : ℝ)) harl
    simp only [zero_smul, add_zero, inner_add_right, inner_fderiv_disk_eq_zero hX hn,
      inner_smul_right, real_inner_self_eq_norm_sq, hn] at h1
    rw [← hct, inner_deriv_eq_zero_of_norm_eq_one hcn
      (hc.differentiable (by simp) t).hasDerivAt] at h1
    exact hd a (by simpa [show l = 0 by simpa using h1] using harl)
  set ν : ℂ → ℍ[ℝ] := fun z => fderiv ℝ X z a + r • diskNormal X z + l • X z with hν
  have hνs : ContDiff ℝ ∞ ν := ((hX' a).add (hN.const_smul r)).add (hX.const_smul l)
  have hν0 : ν 0 = deriv c t := harl
  let F : ℂ × ℝ × ℝ → ℍ[ℝ] := fun p =>
    (1 + p.2.2) • (X p.1 + p.2.1 • ν p.1 + (c (t + p.2.1) - c t - p.2.1 • deriv c t))
  have hF : ContDiff ℝ ∞ F := by fun_prop
  have hF0 (z : ℂ) : F (z, 0, 0) = X z := by simp [F]
  have hFd (z : ℂ) (p : ℂ × ℝ × ℝ) :
      fderiv ℝ F (z, 0, 0) p = fderiv ℝ X z p.1 + p.2.1 • ν z + p.2.2 • X z := by
    have h1 : HasFDerivAt (fun p : ℂ × ℝ × ℝ => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))) (z, 0, 0) := hasFDerivAt_snd.fst
    have h2 : HasFDerivAt (fun p : ℂ × ℝ × ℝ => p.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))) (z, 0, 0) := hasFDerivAt_snd.snd
    have h3 (g : ℂ → ℍ[ℝ]) (hg : ContDiff ℝ ∞ g) : HasFDerivAt (fun p : ℂ × ℝ × ℝ => g p.1)
        ((fderiv ℝ g z).comp (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ))) (z, 0, 0) :=
      HasFDerivAt.comp (g := g) (z, (0 : ℝ), (0 : ℝ)) (hg.differentiable (by simp) z).hasFDerivAt
        hasFDerivAt_fst
    have h4 : HasDerivAt (fun s => c (t + s)) (deriv c t) 0 := by
      have := (hc.differentiable (by simp) (t + 0)).hasDerivAt.comp_const_add t 0
      rwa [add_zero] at this
    have h5 : HasFDerivAt (fun p : ℂ × ℝ × ℝ => c (t + p.2.1)) _ (z, 0, 0) :=
      HasFDerivAt.comp (g := fun s => c (t + s)) (z, (0 : ℝ), (0 : ℝ)) h4.hasFDerivAt h1
    have h6 := (h2.const_add 1).smul (((h3 X hX).add (h1.smul (h3 ν hνs))).add
      ((h5.sub_const (c t)).sub (h1.smul_const (deriv c t))))
    refine (DFunLike.congr_fun h6.fderiv p).trans ?_
    simp
  have hb (z : ℂ) (hz : ‖z‖ ≤ 1) : Function.Bijective (fderiv ℝ F (z, 0, 0)) := by
    have h1 : Function.Injective (fderiv ℝ F (z, 0, 0)).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun p (hp : fderiv ℝ F (z, 0, 0) p = 0) => by
        obtain ⟨h1, h2, h3⟩ := eq_zero_of_diskNormal hX hn (hi z hz) (v := p.1 + p.2.1 • a)
          (r := p.2.1 * r) (l := p.2.1 * l + p.2.2) (by
            rw [← hp, hFd, map_add, map_smul, hν]
            module)
        have h4 : p.2.1 = 0 := (mul_eq_zero.1 h2).resolve_right hr
        rw [h4, zero_smul, add_zero] at h1
        rw [h4, zero_mul, zero_add] at h3
        exact Prod.ext h1 (Prod.ext h4 h3)
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex])).1 h1⟩
  set A : Set (ℂ × ℝ × ℝ) := closedBall 0 1 ×ˢ {(0, 0)}
  have hA (p : ℂ × ℝ × ℝ) (hp : p ∈ A) : p = (p.1, 0, 0) ∧ ‖p.1‖ ≤ 1 :=
    ⟨Prod.ext rfl hp.2, mem_closedBall_zero_iff.1 hp.1⟩
  obtain ⟨W, hW, hAW, hWO, hWi, hV, -, hinv, -⟩ := StatementNotions.Tubes.exists_chart_nhdsSet
    (f := F) (A := A) (O := {p | -1 < p.2.2}) ((isCompact_closedBall 0 1).prod isCompact_singleton)
    (Eventually.of_forall fun _ => hF.contDiffAt)
    (fun p hp => (hA p hp).1 ▸ hb _ (hA p hp).2)
    (fun p hp q hq hpq => by
      rw [(hA p hp).1, (hA q hq).1, hF0, hF0] at hpq
      rw [(hA p hp).1, (hA q hq).1, hj hp.1 hq.1 hpq])
    (isOpen_lt continuous_const (by fun_prop)) (fun p hp => by
      rw [(hA p hp).1]
      norm_num)
  set Q := Function.invFunOn F W
  have hQ (p) (hp : p ∈ W) : Q (F p) = p := hWi.leftInvOn_invFunOn hp
  have hQ' (y) (hy : y ∈ F '' W) : Q y ∈ W ∧ F (Q y) = y := Function.invFunOn_pos hy
  have hXV (z : ℂ) (hz : ‖z‖ ≤ 1) : (z, (0 : ℝ), (0 : ℝ)) ∈ W :=
    hAW ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hQX (z : ℂ) (hz : ‖z‖ ≤ 1) : Q (X z) = (z, 0, 0) := by rw [← hF0, hQ _ (hXV z hz)]
  have hsm (y : ℍ[ℝ]) (hy : y ∈ F '' W) (hy1 : ‖y‖ = 1) (u : ℍ[ℝ]) (hu : ‖u‖ = 1)
      (h : F (Q y) = (1 + (Q y).2.2) • u) : y = u := by
    obtain ⟨hyW, hFy⟩ := hQ' y hy
    have h1 : (0 : ℝ) < 1 + (Q y).2.2 := by linarith [show -1 < (Q y).2.2 from hWO hyW]
    have h2 : ‖(1 + (Q y).2.2) • u‖ = 1 := by rw [← h, hFy, hy1]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos h1] at h2
    rw [← hFy, h, h2, one_smul]
  refine ⟨F '' W, fun y => (Q y).1, fun y => (Q y).2.1, hV, contDiff_fst.comp_contDiffOn hinv,
    contDiff_snd.fst.comp_contDiffOn hinv, fun z hz => ⟨⟨_, hXV z hz, hF0 z⟩, ?_, ?_⟩,
    fun y hy hy1 hy0 => ?_, fun y hy hy1 hy0 => ?_, ?_, fun z hz v hv hv' => ?_⟩
  · exact congrArg Prod.fst (hQX z hz)
  · exact congrArg (fun p => p.2.1) (hQX z hz)
  · exact hsm y hy hy1 _ (hn _) (by simp [F, show (Q y).2.1 = 0 from hy0])
  · refine ⟨t + (Q y).2.1, hsm y hy hy1 _ (hcn _) ?_⟩
    simp only [F, show (Q y).1 = 0 from hy0, hν0, ← hct]
    congr 1
    abel
  · have h1 : ∀ᶠ s in 𝓝 t, ((0 : ℂ), s - t, (0 : ℝ)) ∈ W :=
      (show ContinuousAt (fun s : ℝ => ((0 : ℂ), s - t, (0 : ℝ))) t by fun_prop).preimage_mem_nhds
        (hW.mem_nhds (by simpa using hXV 0 (by simp)))
    filter_upwards [h1] with s hs
    have h2 : F (0, s - t, 0) = c s := by
      simp only [F, hν0, ← hct, add_sub_cancel, add_zero, one_smul]
      abel
    rw [← h2, hQ _ hs]
  · obtain ⟨p, rfl⟩ := (hb z hz).2 v
    have hQd : DifferentiableAt ℝ Q (F (z, 0, 0)) :=
      (hinv.contDiffAt (hV.mem_nhds ⟨_, hXV z hz, rfl⟩)).differentiableAt (by simp)
    have h1 : fderiv ℝ Q (X z) (fderiv ℝ F (z, 0, 0) p) = p := by
      have h2 := (hQd.hasFDerivAt.comp _ (hF.differentiable (by simp) _).hasFDerivAt).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW.mem_nhds (hXV z hz)) hQ))
      rw [hF0] at h2
      exact DFunLike.congr_fun h2 p
    rw [hF0] at hQd
    have h3 : fderiv ℝ (fun y => (Q y).1) (X z) (fderiv ℝ F (z, 0, 0) p) = p.1 :=
      (DFunLike.congr_fun hQd.hasFDerivAt.fst.fderiv _).trans (congrArg Prod.fst h1)
    have h4 : p.2.1 = 0 := (congrArg (fun p => p.2.1) h1).symm.trans
      ((DFunLike.congr_fun hQd.hasFDerivAt.snd.fst.fderiv _).symm.trans hv')
    rw [h3]
    rw [hFd, h4, zero_smul, add_zero] at hv ⊢
    rw [inner_add_right, inner_fderiv_disk_eq_zero hX hn, inner_smul_right,
      real_inner_self_eq_norm_sq, hn] at hv
    rw [show p.2.2 = 0 by simpa using hv, zero_smul, add_zero]

end FurtherProofs.SingularModel
