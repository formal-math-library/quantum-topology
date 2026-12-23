/-
Lemmas only: fields in one complex dimension that solve one equation at both ends of the strip.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# The ratio of two solutions on the edges

Let a field on the strip, in one complex dimension, tend at both ends to solutions of one linear
equation that does not depend on the time.  The two solutions have a constant ratio.  If the field
is real on the edges and has no zeros there, it is on the edges a positive multiple of the solution
at the left end, and so is the solution at the right end.

## Main results

* `FurtherProofs.ContactClass.exists_edgeRatio`: the ratio, extended to the strip.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (unitVector eq_smul_of_commute tendsto_of_endLimit)

noncomputable section

namespace FurtherProofs.ContactClass

/-- A map of `ℂ¹` that commutes with `i` and keeps the real line is a real multiple. -/
theorem eq_re_smul_of_commute {V : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hV : Commute V (Gauge.mulI 1))
    (hr : V unitVector ∈ realVectors 1) : V = (V unitVector 0).re • 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [eq_smul_of_commute hV v]
  show _ = (V unitVector 0).re • v
  rw [← Complex.coe_smul, show (((V unitVector 0).re : ℝ) : ℂ) = V unitVector 0 from
    Complex.ext rfl (hr 0).symm]

/-- Two maps that carry `i` to one structure differ by a complex linear one. -/
theorem commute_inverse_mul {d : ℕ} {c A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (hcA : c * A = A * Gauge.mulI d) (hcB : c * B = B * Gauge.mulI d) :
    Commute (Ring.inverse A * B) (Gauge.mulI d) := by
  show _ * _ = _ * _
  rw [mul_assoc, ← hcB, ← mul_assoc, ← mul_assoc]
  congr 1
  calc Ring.inverse A * c = Ring.inverse A * (c * A) * Ring.inverse A := by
        rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hA, mul_one]
    _ = Gauge.mulI d * Ring.inverse A := by
        rw [hcA, ← mul_assoc, Ring.inverse_mul_cancel _ hA, one_mul]

variable {h : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {Z W c β : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {θ : Fin 1 → ℝ}

/-- Two solutions of one equation in one complex dimension have a constant ratio. -/
theorem eq_mul_of_equation (hZ : ContDiffOn ℝ ∞ Z (Icc 0 1))
    (hW : ContDiffOn ℝ ∞ W (Icc 0 1)) (hZu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Z s))
    (hcZ : ∀ s ∈ Icc (0 : ℝ) 1, c s * Z s = Z s * Gauge.mulI 1)
    (hcW : ∀ s ∈ Icc (0 : ℝ) 1, c s * W s = W s * Gauge.mulI 1)
    (hβZ : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin Z (Icc 0 1) s + β s * Z s = Z s * diagI θ)
    (hβW : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin W (Icc 0 1) s + β s * W s = W s * diagI θ) :
    ∀ s ∈ Icc (0 : ℝ) 1, W s = Z s * (Ring.inverse (Z 0) * W 0) := by
  set N : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun s => Ring.inverse (Z s) * W s with hN
  have hWN : ∀ s ∈ Icc (0 : ℝ) 1, W s = Z s * N s := fun s hs => by
    rw [hN, Ring.mul_inverse_cancel_left _ _ (hZu s hs)]
  have hNd : DifferentiableOn ℝ N (Icc 0 1) :=
    ((contDiffOn_inverse hZ hZu).mul hW).differentiableOn (by simp)
  suffices hconst : ∀ s ∈ Icc (0 : ℝ) 1, N s = N 0 from fun s hs => by
    rw [hWN s hs, hconst s hs]
  refine constant_of_derivWithin_zero hNd fun s hs => ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  have hU := uniqueDiffOn_Icc zero_lt_one s hs'
  have hprod : derivWithin W (Icc 0 1) s =
      derivWithin Z (Icc 0 1) s * N s + Z s * derivWithin N (Icc 0 1) s := by
    rw [← (((hZ.differentiableOn (by simp)) s hs').hasDerivWithinAt.mul
      (hNd s hs').hasDerivWithinAt).derivWithin hU]
    exact derivWithin_congr hWN (hWN s hs')
  have hD : N s * diagI θ = diagI θ * N s := by
    refine ContinuousLinearMap.ext fun v => ?_
    have e : ∀ w : Fin 1 → ℂ, diagI θ w = θ 0 • (Complex.I • w : Fin 1 → ℂ) := fun w =>
      funext fun k => by
        rw [Subsingleton.elim k 0]
        simp [diagI, CR.diagTerm_apply, mul_assoc]
    show N s (diagI θ v) = diagI θ (N s v)
    rw [e, e, map_smul,
      commute_mulI_iff.1 (commute_inverse_mul (hZu s hs') (hcZ s hs') (hcW s hs'))]
  have e0 : W s * diagI θ = (derivWithin Z (Icc 0 1) s + β s * Z s) * N s := by
    rw [hβZ s hs', hWN s hs', mul_assoc (Z s) (N s), hD, mul_assoc (Z s) (diagI θ)]
  have e1 := (hβW s hs').trans e0
  rw [hprod, hWN s hs'] at e1
  have e2 : derivWithin Z (Icc 0 1) s * N s + Z s * derivWithin N (Icc 0 1) s +
      β s * (Z s * N s) = (derivWithin Z (Icc 0 1) s + β s * Z s) * N s +
        Z s * derivWithin N (Icc 0 1) s := by
    rw [add_mul, mul_assoc]
    abel
  rw [e2, add_eq_left] at e1
  rw [← Ring.inverse_mul_cancel_left (Z s) (derivWithin N (Icc 0 1) s) (hZu s hs'), e1, mul_zero]

/-- The limit at an end of a field that is real on the edges is real there. -/
theorem endLimit_mem_realVectors {d : ℕ} {h : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} (hl : EndLimit h l σ) {j : ℝ}
    (hj : j ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ} (hv : ∀ t, h (j, t) v ∈ realVectors d) :
    l j v ∈ realVectors d := fun k => by
  have hc : Continuous fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (A v k).im := by fun_prop
  exact tendsto_nhds_unique ((hc.tendsto _).comp (tendsto_of_endLimit hl hj))
    (tendsto_const_nhds.congr fun t => (hv _ k).symm)

/-- **The ratio on the edges.** A field in one complex dimension that tends at the two ends to
solutions of one equation is on the edges a positive multiple of the solution at the left end,
and so is the solution at the right end. -/
theorem exists_edgeRatio (hh : ContDiffOn ℝ ∞ h strip) (hl : EndLimit h Z (-1))
    (hr : EndLimit h W 1) (hZu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Z s))
    (hWu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (W s))
    (hcZ : ∀ s ∈ Icc (0 : ℝ) 1, c s * Z s = Z s * Gauge.mulI 1)
    (hcW : ∀ s ∈ Icc (0 : ℝ) 1, c s * W s = W s * Gauge.mulI 1)
    (hβZ : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin Z (Icc 0 1) s + β s * Z s = Z s * diagI θ)
    (hβW : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin W (Icc 0 1) s + β s * W s = W s * diagI θ)
    (hch : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → c p.1 * h p = h p * Gauge.mulI 1)
    (hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      IsUnit (h p) ∧ ∀ v ∈ realVectors 1, h p v ∈ realVectors 1) :
    ∃ (ρ : ℝ × ℝ → ℝ) (μ : ℝ), ContDiffOn ℝ ∞ ρ strip ∧ (∀ p ∈ strip, 0 < ρ p) ∧ 0 < μ ∧
      EndLimit ρ (fun _ => 1) (-1) ∧ EndLimit ρ (fun _ => μ) 1 ∧
      (∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → h p = ρ p • Z p.1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, W s = μ • Z s := by
  have hone : (unitVector : Fin 1 → ℂ) ∈ realVectors 1 := fun _ => rfl
  have h01 : ∀ {j : ℝ}, j = 0 ∨ j = 1 → j ∈ Icc (0 : ℝ) 1 := fun {j} hj => by
    rcases hj with rfl | rfl
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hreal : ∀ {σ : ℤˣ} {l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}, EndLimit h l σ →
      ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ v ∈ realVectors 1, l j v ∈ realVectors 1 := fun hl j hj v hv =>
    endLimit_mem_realVectors hl (h01 hj) fun t => (hedge (j, t) ⟨h01 hj, mem_univ _⟩ hj).2 v hv
  -- the ratio on an edge
  set L : ℝ → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) → ℝ := fun j A =>
    ((Ring.inverse (Z j) * A) unitVector 0).re with hL
  have hLc : ∀ j, ContDiff ℝ ∞ (L j) := fun j =>
    (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      ((Ring.inverse (Z j)).comp (ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) unitVector)))).contDiff
  have hratio : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ {A : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)},
      c j * A = A * Gauge.mulI 1 → A unitVector ∈ realVectors 1 → A = L j A • Z j := by
    intro j hj A hA hAr
    have hu := hZu j (h01 hj)
    have e := eq_re_smul_of_commute (commute_inverse_mul hu (hcZ j (h01 hj)) hA)
      (inverse_mem_realVectors hu (hreal hl hj) hAr)
    calc A = Z j * (Ring.inverse (Z j) * A) := (Ring.mul_inverse_cancel_left _ _ hu).symm
      _ = Z j * (L j A • 1) := congrArg (Z j * ·) e
      _ = L j A • Z j := ContinuousLinearMap.ext fun v => map_smul (Z j) (L j A) v
  have hLZ : ∀ {j : ℝ}, j = 0 ∨ j = 1 → L j (Z j) = 1 := fun {j} hj => by
    show ((Ring.inverse (Z j) * Z j) unitVector 0).re = 1
    rw [Ring.inverse_mul_cancel _ (hZu j (h01 hj))]
    rfl
  have hedge' : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ t, h (j, t) = L j (h (j, t)) • Z j := fun {j} hj t =>
    hratio hj (hch (j, t) ⟨h01 hj, mem_univ _⟩ hj)
      ((hedge (j, t) ⟨h01 hj, mem_univ _⟩ hj).2 _ hone)
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, W s = L 0 (W 0) • Z s := fun s hs => by
    rw [eq_mul_of_equation hl.contDiffOn_limit hr.contDiffOn_limit hZu hcZ hcW hβZ hβW s hs,
      show Ring.inverse (Z 0) * W 0 = L 0 (W 0) • 1 from
        eq_re_smul_of_commute (commute_inverse_mul (hZu 0 (h01 (Or.inl rfl)))
          (hcZ 0 (h01 (Or.inl rfl))) (hcW 0 (h01 (Or.inl rfl))))
          (inverse_mem_realVectors (hZu 0 (h01 (Or.inl rfl))) (hreal hl (Or.inl rfl))
            (hreal hr (Or.inl rfl) _ hone))]
    exact ContinuousLinearMap.ext fun v => map_smul (Z s) (L 0 (W 0)) v
  set μ : ℝ := L 0 (W 0) with hμ
  have hLW : ∀ {j : ℝ}, j = 0 ∨ j = 1 → L j (W j) = μ := fun {j} hj => by
    have h1 : L j (μ • Z j) = μ * L j (Z j) := by
      show (Ring.inverse (Z j) (μ • Z j unitVector) 0).re = μ * _
      rw [map_smul]
      exact Complex.smul_re _ _
    rw [hW j (h01 hj), h1, hLZ hj, mul_one]
  have hzero : ∀ A : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ), (0 : ℝ) • A = 0 := fun A =>
    ContinuousLinearMap.ext fun v => zero_smul ℝ (A v)
  -- it is smooth, without zeros and tends to one at the left end
  have hline : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ContDiff ℝ ∞ fun t : ℝ => L j (h (j, t)) := fun {j} hj =>
    contDiffOn_univ.1 ((hLc j).comp_contDiffOn (hh.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => ⟨h01 hj, mem_univ _⟩))
  have hne : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ t, L j (h (j, t)) ≠ 0 := fun {j} hj t h0 => by
    have h1 := (hedge (j, t) ⟨h01 hj, mem_univ _⟩ hj).1
    rw [hedge' hj t, h0, hzero] at h1
    exact not_isUnit_zero h1
  have hlim : ∀ {j : ℝ}, j = 0 ∨ j = 1 →
      EndLimit (fun p : ℝ × ℝ => L j (h (j, p.2))) (fun _ => 1) (-1) ∧
      EndLimit (fun p : ℝ × ℝ => L j (h (j, p.2))) (fun _ => μ) 1 := fun {j} hj =>
    ⟨((hl.atEdge (h01 hj)).comp_contDiff (hLc j)).congr_limit fun _ _ => (hLZ hj).symm,
      ((hr.atEdge (h01 hj)).comp_contDiff (hLc j)).congr_limit fun _ _ => (hLW hj).symm⟩
  have hpos : ∀ {j : ℝ}, j = 0 ∨ j = 1 → ∀ t, 0 < L j (h (j, t)) := fun {j} hj t => by
    by_contra hneg
    have h1 := tendsto_of_endLimit (hlim hj).1 (h01 hj)
    obtain ⟨t', ht'⟩ := (h1.eventually (lt_mem_nhds one_pos)).exists
    obtain ⟨t₀, ht₀⟩ := mem_range_of_exists_le_of_exists_ge (hline hj).continuous
      ⟨t, not_lt.1 hneg⟩ ⟨_, ht'.le⟩
    exact hne hj t₀ ht₀
  have hμ0 : 0 < μ := by
    refine lt_of_le_of_ne (ge_of_tendsto (tendsto_of_endLimit (hlim (Or.inl rfl)).2
      (h01 (Or.inl rfl))) (Eventually.of_forall fun t => (hpos (Or.inl rfl) _).le)) fun h0 => ?_
    have h1 := hWu 0 (h01 (Or.inl rfl))
    rw [hW 0 (h01 (Or.inl rfl)), ← h0, hzero] at h1
    exact not_isUnit_zero h1
  have hpoly : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => p.1) (fun s => s) σ := fun σ =>
    EndLimit.of_fst contDiffOn_id σ
  have hinter : ∀ {σ : ℤˣ} {m : ℝ}, EndLimit (fun p : ℝ × ℝ => L 0 (h (0, p.2))) (fun _ => m) σ →
      EndLimit (fun p : ℝ × ℝ => L 1 (h (1, p.2))) (fun _ => m) σ →
      EndLimit (fun p : ℝ × ℝ => (1 - p.1) * L 0 (h (0, p.2)) + p.1 * L 1 (h (1, p.2)))
        (fun _ => m) σ := fun {σ} {m} h0 h1 =>
    (((hpoly σ).prodMk (h0.prodMk h1)).comp_contDiff
      (Φ := fun a : ℝ × ℝ × ℝ => (1 - a.1) * a.2.1 + a.1 * a.2.2)
      (by fun_prop)).congr_limit fun s _ => by ring
  refine ⟨fun p => (1 - p.1) * L 0 (h (0, p.2)) + p.1 * L 1 (h (1, p.2)), μ, ?_, fun p hp => ?_,
    hμ0, hinter (hlim (Or.inl rfl)).1 (hlim (Or.inr rfl)).1,
    hinter (hlim (Or.inl rfl)).2 (hlim (Or.inr rfl)).2, ?_, hW⟩
  · exact (((contDiff_const.sub contDiff_fst).mul ((hline (Or.inl rfl)).comp contDiff_snd)).add
      (contDiff_fst.mul ((hline (Or.inr rfl)).comp contDiff_snd))).contDiffOn
  · have h0 := hpos (Or.inl rfl) p.2
    have h1 := hpos (Or.inr rfl) p.2
    have hp1 := hp.1
    rcases eq_or_lt_of_le hp1.1 with e | e
    · simpa [← e] using h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hp1.2) h0.le) (mul_pos e h1)
  · rintro ⟨s, t⟩ - (rfl | rfl)
    · simpa using hedge' (Or.inl rfl) t
    · simpa using hedge' (Or.inr rfl) t

end FurtherProofs.ContactClass
end
