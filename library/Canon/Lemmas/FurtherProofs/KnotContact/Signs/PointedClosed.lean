/-
The closed sign of a problem that is cut off far out.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedSpaces

/-!
# Pointed problems on the closed disc

A problem on the closed disc, cut off far out and in the frame of a boundary point, has the same
sign as a problem with one end and on the closed disc, in every trivialisation that is the identity
far out.

## Main results

* `KnotContact.EndProblem.IsGauge.exists_isClosedGauge`: the trivialisation.
* `KnotContact.EndProblem.HasSign.hasClosedSign_cutOff`: the sign.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A field of frames that is the identity far out extends to the point at infinity. -/
theorem IsIdFarOut.exists_extension {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (h : IsIdFarOut Φ) : ∃ Ψ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Ψ upperHalf ∧
      Function.Bijective (Ψ 0) ∧ ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Φ (invert z) := by
  obtain ⟨R, hR⟩ := h
  have h1 : ContDiffOn ℝ ∞ (fun z => Φ z - .id ℂ Vec) upperHalf := hΦ.sub contDiffOn_const
  obtain ⟨g, hg, hgΦ⟩ := exists_invertForm_of_far h1 (R := R) fun z hz h => by
    rw [hR z hz h, sub_self]
  refine ⟨fun z => .id ℂ Vec + (starRingEnd ℂ) z ^ 2 • g z, contDiffOn_const.add
    (((Complex.conjCLE.contDiff.pow 2).contDiffOn).smul hg), ?_, fun z hz hz0 => ?_⟩
  · simpa using Function.bijective_id
  · have h1 : (starRingEnd ℂ) z ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).2 hz0)
    simp only [hgΦ z hz hz0, invertForm]
    rw [smul_inv_smul₀ h1, add_sub_cancel]

/-- Linear functions of values in another frame. -/
theorem exists_finsupp_frame (f : ℂ →₀ (Vec →L[ℝ] ℝ)) (Φ : ℂ → Vec →L[ℂ] Vec) :
    ∃ f' : ℂ →₀ (Vec →L[ℝ] ℝ), f'.support ⊆ f.support ∧
      ∀ ξ : ℂ → Vec, (f.sum fun z ℓ => ℓ (Φ z (ξ z))) = f'.sum fun z ℓ => ℓ (ξ z) := by
  classical
  refine ⟨.onFinset f.support (fun z => (f z).comp ((Φ z).restrictScalars ℝ)) fun z hz => ?_,
    Finsupp.support_onFinset_subset, fun ξ => ?_⟩
  · rw [Finsupp.mem_support_iff]
    rintro h
    exact hz (by rw [h, ContinuousLinearMap.zero_comp])
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    rfl

namespace EndProblem

variable {E : EndProblem} {ρ N : ℝ} {σ : ℤˣ}

/-- Real multiples of the coordinates commute with a boundary condition that is real where they are
not the identity. -/
private theorem frame_pointFrame (hρ : 0 < ρ)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ)) (s : ℝ) (v : Fin 3 → ℝ) :
    ∃ w : Fin 3 → ℝ, (pointFrame (2 * ρ) s fun i => (v i : ℂ)) = (fun i => (w i : ℂ)) ∧
      E.frame s w = pointFrame (2 * ρ) s (E.frame s v) := by
  rcases le_total |s| (2 * ρ) with h | h
  · rw [pointFrame_of_le (by positivity) (by simpa using h)]
    exact ⟨v, rfl, rfl⟩
  · refine ⟨fun i => (if i = 0 then 1 else Real.exp (pointExponent (2 * ρ) (‖(s : ℂ)‖ ^ 2))) * v i,
      ?_, ?_⟩
    · funext i
      rw [pointFrame_apply]
      split_ifs <;> simp [*]
    · rw [hF s h, hF s h]
      funext i
      rw [pointFrame_apply]
      split_ifs <;> simp [*]

/-- A trivialisation of a pointed problem gives one over the closed disc. -/
theorem IsGauge.exists_isClosedGauge (hρ : 0 < ρ)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ)) {Φ : ℂ → Vec →L[ℂ] Vec}
    (hΦ : (E.pointed (2 * ρ) N).IsGauge (pointOperator (2 * ρ)) Φ) :
    ∃ Ψ, E.IsClosedGauge Ψ ∧ IsIdFarOut Ψ := by
  obtain ⟨hΦs, hΦb, hΦ1, hΦF⟩ := hΦ
  have hP : ContDiffOn ℝ ∞ (pointFrame (2 * ρ)) upperHalf :=
    (contDiff_pointFrame (by positivity)).contDiffOn
  have hPb (z : ℂ) (_ : z ∈ upperHalf) : Function.Bijective (pointFrame (2 * ρ) z) :=
    bijective_pointFrame z
  have hPi (z : ℂ) := isInvertible_of_bijective (bijective_pointFrame (R := 2 * ρ) z)
  have hs := contDiffOn_comp hP (contDiffOn_comp hΦs (contDiffOn_frame_inverse hP hPb))
  have hfar : IsIdFarOut fun z => (pointFrame (2 * ρ) z).comp
      ((Φ z).comp (pointFrame (2 * ρ) z).inverse) := by
    obtain ⟨R, hR⟩ := hΦ1
    refine ⟨R, fun z hz h => ContinuousLinearMap.ext fun v => ?_⟩
    simp only [hR z hz h]
    exact (hPi z).self_apply_inverse v
  refine ⟨_, ⟨hs, fun z hz => (hPb z hz).comp ((hΦb z hz).comp (hPi z).inverse.bijective),
    hfar.exists_extension hs, fun s v => ?_⟩, hfar⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝ, ((pointFrame (2 * ρ) s).inverse fun i => (v i : ℂ)) =
      fun i => (u i : ℂ) :=
    ⟨fun i => (if i = 0 then 1 else Real.exp (pointExponent (2 * ρ) (‖(s : ℂ)‖ ^ 2)))⁻¹ * v i,
      funext fun i => by rw [inverse_pointFrame_apply, Complex.ofReal_mul]⟩
  obtain ⟨w, hw, hw'⟩ := frame_pointFrame (E := E) hρ hF s u
  obtain rfl : w = v := by
    rw [← hu, (hPi s).self_apply_inverse] at hw
    exact funext fun i => Complex.ofReal_injective (congrFun hw i).symm
  rw [hw']
  refine congrArg (pointFrame (2 * ρ) s) ((hΦF s u).trans (congrArg (Φ s) hu.symm))

/-- **The closed sign** of a problem that is cut off far out, in trivialisations that are the
identity there. -/
theorem HasSign.hasClosedSign_cutOff (hρ : 1 ≤ 2 * ρ) (hN : 0 < N)
    (hF : ∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ))
    (hB : ContDiffOn ℝ ∞ E.potential upperHalf)
    (hi : ∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
      ∀ z, E.image j z ≠ 0 → z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ)
    (hq : ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ) ∧
      ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z))
    (h : (E.pointed (2 * ρ) N).HasSign (pointOperator (2 * ρ)) (Pi.single 0 1) σ)
    {Ψ : ℂ → Vec →L[ℂ] Vec} (hΨ : E.IsClosedGauge Ψ) (hΨ1 : IsIdFarOut Ψ) :
    KnotContact.HasClosedSign (gaugePotential Ψ fun z =>
      Real.smoothTransition (2 - ‖z‖ / N) • E.potential z) (E.gaugedBorder Ψ) σ := by
  obtain ⟨hΨs, hΨb, -, hΨF⟩ := hΨ
  obtain ⟨R, hR⟩ := id hΨ1
  set P := pointFrame (2 * ρ)
  have hP : ContDiffOn ℝ ∞ P upperHalf := (contDiff_pointFrame (by positivity)).contDiffOn
  have hPb (z : ℂ) (_ : z ∈ upperHalf) : Function.Bijective (P z) := bijective_pointFrame z
  have hPi (z : ℂ) := isInvertible_of_bijective (bijective_pointFrame (R := 2 * ρ) z)
  have hPid {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) : P z = .id ℂ Vec := pointFrame_of_le (by linarith) hz
  set B : ℂ → Vec →L[ℝ] Vec := fun z => Real.smoothTransition (2 - ‖z‖ / N) • E.potential z
  have hBs : ContDiffOn ℝ ∞ B upperHalf := contDiffOn_cutOff hN hB
  let Φ (z : ℂ) : Vec →L[ℂ] Vec := (P z).inverse.comp ((Ψ z).comp (P z))
  have hΦs : ContDiffOn ℝ ∞ Φ upperHalf :=
    contDiffOn_comp (contDiffOn_frame_inverse hP hPb) (contDiffOn_comp hΨs hP)
  have hΦb (z : ℂ) (hz : z ∈ upperHalf) : Function.Bijective (Φ z) :=
    (hPi z).inverse.bijective.comp ((hΨb z hz).comp (hPb z hz))
  have hΦΨ {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) : Φ z = Ψ z := by
    simp only [Φ]
    rw [hPid hz, ContinuousLinearMap.inverse_id]
    rfl
  have hgauge : (E.pointed (2 * ρ) N).IsGauge (pointOperator (2 * ρ)) Φ := by
    refine ⟨hΦs, hΦb, ⟨R, fun z hz h => ContinuousLinearMap.ext fun v => ?_⟩, fun s v => ?_⟩
    · simp only [Φ]
      rw [hR z hz h]
      exact (hPi z).inverse_apply_self v
    · obtain ⟨w, hw, hw'⟩ := frame_pointFrame (E := E) (by linarith) hF s v
      have h1 : (fun i => (w i : ℂ)) = P s fun i => (v i : ℂ) := hw.symm
      change E.frame s v = (P s).inverse (Ψ s (P s fun i => (v i : ℂ)))
      rw [← h1, ← hΨF, hw']
      exact ((hPi s).inverse_apply_self _).symm
  have hsg := h.2 Φ hgauge
  have e1 (t : ℝ) (z : ℂ) (hz : z ∈ upperHalf) :
      (1 - t) • gaugePotential Φ (E.pointed (2 * ρ) N).potential z +
        t • (pointOperator (2 * ρ)).potential z =
      (1 - t) • gaugePotential P (gaugePotential Ψ B) z +
        t • (pointOperator (2 * ρ)).potential z := by
    refine congrArg (fun A => (1 - t) • A + t • (pointOperator (2 * ρ)).potential z) ?_
    refine (gaugePotential_comp B hP hΦs hz (hPb z hz)).symm.trans (Eq.trans
      (gaugePotential_congr B (fun w hw => ?_) hz) (gaugePotential_comp B hΨs hP hz (hΨb z hz)))
    exact ContinuousLinearMap.ext fun v => (hPi w).self_apply_inverse _
  have e2 : (fun j z => (Φ z).inverse (E.image j z)) = fun j z => (Ψ z).inverse (E.image j z) :=
    funext₂ fun j z => by
      by_cases hz : E.image j z = 0
      · simp only [hz, map_zero]
      · rw [hΦΨ ((hi j).2 z hz).2]
  have e3 : (fun (ξ : ℂ → Vec) i => E.form i fun z => Φ z (ξ z)) =
      fun ξ i => E.form i fun z => Ψ z (ξ z) := funext₂ fun ξ i => by
    obtain ⟨f, hf, hq⟩ := hq i
    rw [hq, hq]
    exact Finsupp.sum_congr fun z hz => by rw [hΦΨ (hf z hz).2]
  have himage (j) {z : ℂ} (hz : 2 * ρ < ‖z‖) : E.image j z = 0 :=
    not_imp_comm.1 ((hi j).2 z) fun h => hz.not_ge h.2
  refine HasClosedSign.of_transports hρ (contDiffOn_gauged hΨs hΨb hBs)
    ⟨max R (2 * N) + 1, fun z hz h => ?_⟩ (fun j => ⟨⟨fun z hz => ?_, contDiffOn_frame_apply
      (contDiffOn_frame_inverse hΨs hΨb) (puncturedHalf_elim0 ▸ (hi j).1.2.1), 2 * ρ + 1,
        fun z hz h => ?_⟩, fun z hz => ?_⟩) (fun j => ?_) ?_
  · have h1 : R < ‖z‖ := by linarith [le_max_left R (2 * N)]
    have h2 : Ψ =ᶠ[𝓝[upperHalf] z] fun _ => .id ℂ Vec := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_norm.continuousAt.eventually_const_lt h1)] with w hw hw' using hR w hw hw'.le
    rw [gaugePotential_of_eventuallyEq hz h2]
    have h3 : 2 - ‖z‖ / N ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hN]
      linarith [le_max_right R (2 * N)]
    exact ContinuousLinearMap.ext fun v => by simp [B, Real.smoothTransition.zero_of_nonpos h3]
  · rw [(hi j).1.1 z (puncturedHalf_elim0 ▸ hz), map_zero]
  · rw [himage j (by linarith), map_zero]
  · rw [himage j hz, map_zero]
  · obtain ⟨f, hf, hq⟩ := hq j
    obtain ⟨f', hf', hq'⟩ := exists_finsupp_frame f Ψ
    exact ⟨f', fun z hz => hf z (hf' hz), fun ξ => (hq _).trans (hq' ξ)⟩
  · have e4 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
        (1 - t) • gaugePotential Φ (E.pointed (2 * ρ) N).potential z +
          t • (pointOperator (2 * ρ)).potential z) = fun t => dbarOperator Fin.elim0 fun z =>
        (1 - t) • gaugePotential P (gaugePotential Ψ B) z +
          t • (pointOperator (2 * ρ)).potential z :=
      funext fun t => dbarOperator_eq_of_forall (e1 t)
    change TransportSign _ _ _ _ ⟨E.unknowns, E.equations, fun j z => (Φ z).inverse (E.image j z),
      fun (ξ : ℂ → Vec) i => E.form i fun z => Φ z (ξ z), 0⟩ _ _ at hsg
    rw [e2, e3, e4] at hsg
    exact hsg

end EndProblem

end KnotContact

end
