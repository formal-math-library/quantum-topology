/-
The part with one chord of `Z(K, K_ε)`: half of the linking number.
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Knot.Morse
import Canon.Knot.SelfLinking
import Canon.Lemmas.Checks.LinkingIntegral
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Lemmas.Kontsevich.ShearIntegral

/-!
# The first term of the preliminary framed integral

Let `K` be a framed Morse knot whose copy `K_ε`, at the distance `ε` along the framing, is a Morse
knot too.  The part of `Z(K, K_ε)` with one chord is the diagram `Θ` with one chord, times half of
the linking number of `K` and `K_ε`.

## Main results

* `Kontsevich.PushOff.apply_one`: the first term of `Z(K, K_ε)`.
* `Kontsevich.PushOff.eventually_apply_one`: for small `ε > 0` it is `w Θ / 2`, where `w` is the
  self-linking number.
-/

open ChordDiagram Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace Kontsevich.PushOff

open Checks.LinkingIntegral

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ}
  {P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}

/-- The regular levels of a framed knot and its copy are those of the link of the two. -/
theorem isRegularLevel_iff (h0 : P 0 = K.toFun 0) (h1 : P 1 = K.shiftPoint ε) (t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel K ε t ↔ integral.IsRegularLevel P t := by
  unfold preliminaryFramedIntegral.IsRegularLevel integral.IsRegularLevel
    preliminaryFramedIntegral.copy preliminaryFramedIntegral.height
  rw [← h0, ← h1]
  constructor
  · rintro ⟨⟨⟨s, hs⟩, s', hs'⟩, h⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin 2 × ℝ, P.height p.1 p.2 < t := hs.elim (⟨(0, s), ·⟩) (⟨(1, s), ·⟩)
    obtain ⟨q, hq⟩ : ∃ q : Fin 2 × ℝ, t < P.height q.1 q.2 :=
      hs'.elim (⟨(0, s'), ·⟩) (⟨(1, s'), ·⟩)
    exact ⟨⟨p, q, hp, hq⟩, Fin.forall_fin_two.2 ⟨fun s => (h s).1, fun s => (h s).2⟩⟩
  · rintro ⟨⟨⟨i, s⟩, ⟨j, s'⟩, hs, hs'⟩, h⟩
    refine ⟨⟨⟨s, ?_⟩, s', ?_⟩, fun s => ⟨h 0 s, h 1 s⟩⟩
    · fin_cases i
      exacts [Or.inl hs, Or.inr hs]
    · fin_cases j
      exacts [Or.inl hs', Or.inr hs']

/-- The coefficient of the diagram with one chord in `Z(K, K_ε)` is half of the linking number of
`K` and `K_ε`. -/
theorem coefficient_theta (h0 : P 0 = K.toFun 0) (h1 : P 1 = K.shiftPoint ε) (hP : P.IsMorse) :
    preliminaryFramedIntegral.coefficient K ε 1 theta = P.linkingNumber 0 1 / 2 := by
  have key : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ Q ∈ {Q : Fin 1 → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (Q j)) ∧
          preliminaryFramedIntegral.diagram Q = theta},
        ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0) (Q j).1 *
          preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) (Q j).2 *
          preliminaryFramedIntegral.pairForm K ε (Q j))) =
      ∑ᶠ p ∈ pairs P 0 1 (τ 0), pairForm P 0 1 p := by
    intro τ
    have hset : {Q : Fin 1 → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (Q j)) ∧
        preliminaryFramedIntegral.diagram Q = theta} = {Q | Q 0 ∈ pairs P 0 1 (τ 0)} := by
      ext Q
      unfold preliminaryFramedIntegral.diagram preliminaryFramedIntegral.IsPair
        preliminaryFramedIntegral.copy
      rw [← h0, ← h1]
      simp only [Set.mem_ofPred_eq, ofEndpoints_circle_one, Fin.forall_fin_one, and_true]
      rfl
    rw [hset]
    refine (finsum_mem_pairing_one _ fun q : ℝ × ℝ =>
      preliminaryFramedIntegral.sign (K.toFun 0) q.1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) q.2 *
        preliminaryFramedIntegral.pairForm K ε q).trans ?_
    unfold preliminaryFramedIntegral.pairForm preliminaryFramedIntegral.copy
    rw [← h0, ← h1]
    rfl
  unfold preliminaryFramedIntegral.coefficient
  simp only [key]
  have hdom : preliminaryFramedIntegral.levels K ε 1 =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {t | integral.IsRegularLevel P t} := by
    ext τ
    unfold preliminaryFramedIntegral.levels
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one, isRegularLevel_iff h0 h1]
    exact ⟨fun h => h.2, fun h => ⟨Subsingleton.strictAnti τ, h⟩⟩
  have hint : ∫ τ in preliminaryFramedIntegral.levels K ε 1,
      ∑ᶠ p ∈ pairs P 0 1 (τ 0), pairForm P 0 1 p =
        ∫ t : ℝ, ∑ᶠ p ∈ pairs P 0 1 t, pairForm P 0 1 p := by
    rw [hdom]
    refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (fun t => ∑ᶠ p ∈ pairs P 0 1 t, pairForm P 0 1 p)
      {t | integral.IsRegularLevel P t}).trans ?_
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_isRegularLevel hP 0] with t ht hn
    rw [show pairs P 0 1 t = ∅ from Set.eq_empty_of_forall_notMem fun p hp => hn (ht p.1 hp.2.2.1),
      finsum_mem_empty]
  rw [hint, linkingNumber_eq_integral hP (by decide)]
  have := Complex.I_ne_zero
  have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- **The first term of `Z(K, K_ε)`** is the diagram `Θ` with one chord times half of the linking
number of `K` and `K_ε`. -/
theorem apply_one (h0 : P 0 = K.toFun 0) (h1 : P 1 = K.shiftPoint ε) (hP : P.IsMorse) :
    (preliminaryFramedIntegral K ε 1 : Space ℂ 1) =
      (P.linkingNumber 0 1 / 2 : ℂ) • Space.of ℂ theta := by
  change preliminaryFramedIntegral.term K ε 1 = _
  unfold preliminaryFramedIntegral.term
  rw [finsum_eq_single _ theta]
  · rw [finsum_eq_if, if_pos order_theta, coefficient_theta h0 h1 hP]
  · intro D hD
    rw [finsum_eq_if, if_neg fun h => hD (eq_theta_of_order_eq_one h)]

/-- The copies of a framed Morse knot at small distances are Morse knots. -/
theorem eventually_isMorse_shift (hK : K.toLink.IsMorse) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t,
    deriv (fun s => K.shift 0 ε s 2) t = 0 → deriv (deriv fun s => K.shift 0 ε s 2) t ≠ 0 := by
  set h := K.toLink.height 0
  set u : ℝ → ℝ := fun t => K.unitFramed.framing 0 t 2
  have hh : ContDiff ℝ ∞ h := K.toLink.contDiff_height 0
  have hu : ContDiff ℝ ∞ u :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (K.unitFramed.contDiff_framing 0)
  have hh' : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
  have hu' : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.1 hu).2
  have hd (ε : ℝ) : deriv (fun s => K.shift 0 ε s 2) = fun t => deriv h t + ε * deriv u t := by
    funext t
    rw [K.shift_eq]
    exact ((hh.differentiable (by simp) t).hasDerivAt.add
      ((hu.differentiable (by simp) t).hasDerivAt.const_mul ε)).deriv
  have hdd (ε t : ℝ) : deriv (deriv fun s => K.shift 0 ε s 2) t =
      deriv (deriv h) t + ε * deriv (deriv u) t := by
    rw [hd]
    exact ((hh'.differentiable (by simp) t).hasDerivAt.add
      ((hu'.differentiable (by simp) t).hasDerivAt.const_mul ε)).deriv
  -- one of the two derivatives is not zero, and remains so nearby
  have hopen : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      deriv h t + ε * deriv u t = 0 → deriv (deriv h) t + ε * deriv (deriv u) t ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have c1 : Continuous fun p : ℝ × ℝ => deriv h p.2 + p.1 * deriv u p.2 := by
      have := hh'.continuous
      have := hu'.continuous
      fun_prop
    have c2 : Continuous fun p : ℝ × ℝ => deriv (deriv h) p.2 + p.1 * deriv (deriv u) p.2 := by
      have := (contDiff_infty_iff_deriv.1 hh').2.continuous
      have := (contDiff_infty_iff_deriv.1 hu').2.continuous
      fun_prop
    by_cases h0 : deriv h t = 0
    · exact (c2.continuousAt.eventually_ne (by simpa using hK 0 t h0)).mono fun _ hp _ => hp
    · exact (c1.continuousAt.eventually_ne (by simpa using h0)).mono fun _ hp hp' => (hp hp').elim
  filter_upwards [hopen] with ε hε t h1
  -- all functions have the period `2π`
  have hp {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
      Function.Periodic (deriv f) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const, show (fun y => f (y + 2 * Real.pi)) = f from funext hf]
  have h0 : Function.Periodic (fun s => K.shift 0 ε s 2) (2 * Real.pi) := fun s =>
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (K.periodic_shift 0 ε s)
  obtain ⟨s, hs, hst⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t =>
    (deriv (fun s => K.shift 0 ε s 2) t, deriv (deriv fun s => K.shift 0 ε s 2) t))
    (fun x => Prod.ext (hp h0 x) (hp (hp h0) x)) Real.two_pi_pos t
  obtain ⟨h3, h4⟩ := Prod.mk.inj hst
  rw [h3, hd] at h1
  rw [h4, hdd]
  exact hε s ⟨hs.1, hs.2.le⟩ h1

/-- **The first term of `Z(K, K_ε)` for small `ε`.**  For a framed Morse knot with self-linking
number `w` it is `w Θ / 2`. -/
theorem eventually_apply_one (hK : K.toLink.IsMorse) {w : ℤ} (hw : K.IsSelfLinkingNumber w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (preliminaryFramedIntegral K ε 1 : Space ℂ 1) =
      (w / 2 : ℂ) • Space.of ℂ theta := by
  obtain ⟨ε₁, hε₁, h1⟩ := K.exists_pos_forall_linkingIntegral_shift
  obtain ⟨ε₂, hε₂, h2⟩ := hw
  filter_upwards [Ioc_mem_nhdsGT hε₁, Ioc_mem_nhdsGT hε₂,
    (eventually_isMorse_shift hK).filter_mono nhdsWithin_le_nhds] with ε hε hε' hM
  obtain ⟨h3, P, hP0, hP1⟩ := h1 ε hε.1 hε.2 0
  obtain ⟨Q, hQ0, hQ1, rfl⟩ := h2 ε hε'.1 hε'.2
  have hP : P.IsMorse := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · unfold Knot.Link.height
      rw [hP0]
      exact hK 0
    · unfold Knot.Link.height
      rw [hP1]
      exact hM
  have hlk : P.linkingNumber 0 1 = Q.linkingNumber 0 1 := by
    have h4 := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
    have h5 := Q.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
    rw [hP0, hP1, h3] at h4
    rw [hQ0, hQ1] at h5
    exact_mod_cast mul_left_cancel₀ (by positivity) (h4.symm.trans h5)
  rw [apply_one hP0 hP1 hP, hlk]

end Kontsevich.PushOff
