/-
The glued arcs with their crossings of the middle circle of the neck at opposite parameters.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.AngleChange
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerAnalysis.HS.CircleBand

/-!
# Glued arcs through the neck

The circle of radius `1/4` cuts the glued surface into a left and a right side and meets a glued
arc in the two points of its curves in the neck.  So the arc has a regular periodic parameter
which is at these points at `0` and `π` and runs on the left in between and on the right after.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.leftPart`: the left side.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_neckCircle`: the parameter.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The left piece outside the disc of radius `1/4`. -/
def leftPart : Set (GluedSurface L H) :=
  left L H '' (L.endChart.symm '' closedBall 0 (1 / 4))ᶜ

/-- The side is open. -/
theorem isOpen_leftPart : IsOpen (leftPart L H) :=
  (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun _ hx => mem_left_of_notMem L H (by norm_num) hx

/-- The two sides are apart. -/
theorem disjoint_leftPart_rightPart : Disjoint (leftPart L H) (rightPart L H) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
    (mem_left_of_notMem L H (by norm_num) hx) (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
  have h4 : 1 / 4 < ‖z‖ :=
    not_le.1 fun h => hx ((symm_mem_disc_iff L hz1 (by norm_num)).2 h)
  refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  linarith

/-- A point off the two sides is at the radius `1/4` in the neck. -/
theorem exists_neckAt_of_notMem {p : GluedSurface L H} (hl : p ∉ leftPart L H)
    (hr : p ∉ rightPart L H) :
    ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt L H (1 / 4) θ = p := by
  have key : ∀ z : ℂ, ‖z‖ = 1 / 4 → left L H (L.endChart.symm z) = p →
      ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt L H (1 / 4) θ = p := fun z hz he => by
    obtain ⟨θ, hθ, he'⟩ := exists_neck_angle L H (1 / 4) (Complex.arg z)
    exact ⟨θ, hθ, by rw [he', neckAt, ← hz, Complex.norm_mul_exp_arg_mul_I, he]⟩
  rcases exists_left_or_right L H p with ⟨x, hx, -, rfl⟩ | ⟨y, hy, -, rfl⟩
  · by_cases hx' : x ∈ L.endChart.symm '' closedBall 0 (1 / 4)
    · obtain ⟨z, hz, rfl⟩ := hx'
      exact key z (le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩)) rfl
    · exact absurd ⟨x, hx', rfl⟩ hl
  · by_cases hy' : y ∈ H.endChart.symm '' closedBall 0 (1 / 4)
    · obtain ⟨z, hz, rfl⟩ := hy'
      have hn : ‖z‖ = 1 / 4 := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
      have hn' : ‖1 / (16 * z)‖ = 1 / 4 := by
        rw [norm_div, norm_one, norm_mul, hn]
        norm_num
      refine key _ hn' ?_
      rw [left_symm_eq_right L H (by rw [hn']; norm_num) (by rw [hn']; norm_num)]
      congr 2
      field_simp
    · exact absurd ⟨y, hy', rfl⟩ hr

/-- The neck point of an end at the radius `1/4` is on neither side. -/
theorem neckPoint_notMem_parts (q : Fin (4 * 1)) :
    neckPoint L H q (1 / 4) ∉ leftPart L H ∧ neckPoint L H q (1 / 4) ∉ rightPart L H := by
  have hn := norm_neck L H q (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨hs, he'⟩ := neckPoint_spec L H q (r := 1 / 4) ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨x, hx, he⟩
    exact hx ⟨_, mem_closedBall_zero_iff.2 hn.le,
      ((left L H).injOn (mem_left_of_notMem L H (by norm_num) hx) hs he).symm⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨z, -, hz1, hzx, rfl⟩ := (left_eq_right_iff L H hs
      (mem_right_of_notMem L H (by norm_num) hy)).1 he.symm
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [← L.endChart.symm.injOn (mem_endChart_target L (hn.trans_lt (by norm_num)))
      (mem_endChart_target L hz1) hzx, norm_div, norm_one, norm_mul, Complex.norm_ofNat, hn]
    norm_num

/-- A glued arc meets the circle of radius `1/4` only at the points of its own curves. -/
theorem exists_eq_neckPoint {l : Fin (2 * 1)} {p : GluedSurface L H} (hp : p ∈ gluedArc L H l)
    (hl : p ∉ leftPart L H) (hr : p ∉ rightPart L H) :
    ∃ q, W.reverse.matching q = l ∧ p = neckPoint L H q (1 / 4) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_neckAt_of_notMem L H hl hr
  obtain ⟨q, rfl⟩ : ∃ q, θ = neckAngle L H q (1 / 4) := by
    by_contra! h
    exact neckAt_notMem_lower L H ⟨by norm_num, by norm_num⟩ hθ h
      (mem_iUnion.2 ⟨.inr l, (range_gluedArcCircle L H l).symm ▸ hp⟩)
  refine ⟨q, by_contra fun hne => disjoint_left.1 (pairwise_disjoint_gluedArc L H hne)
    ((mem_gluedArc_iff L H _ _).2 (.inr (.inr ⟨q, rfl, 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩)))
    hp, rfl⟩

/-- **The parameter of a glued arc.**  It has a smooth regular parameter of period `2π`, injective
up to the period, at the two neck points of radius `1/4` at `0` and `π`, on the left in between
and on the right after. -/
theorem exists_neckCircle (l : Fin (2 * 1)) :
    ∃ (q : Fin (4 * 1)) (γ : ℝ → GluedSurface L H), W.reverse.matching q = l ∧
      (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ Periodic γ (2 * π) ∧ (∀ s, curveVelocity γ s ≠ 0) ∧
        ∀ s t, γ s = γ t → ∃ n : ℤ, s - t = n * (2 * π)) ∧
      range γ = gluedArc L H l ∧ γ 0 = neckPoint L H q (1 / 4) ∧
      γ π = neckPoint L H (W.reverse.partner q) (1 / 4) ∧
      (∀ s ∈ Ioo 0 π, γ s ∈ leftPart L H) ∧ ∀ s ∈ Ioo π (2 * π), γ s ∈ rightPart L H := by
  have hsurj : ∃ q, W.reverse.matching q = l := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun q =>
      W.reverse.matching q = l).card by rw [W.reverse.card_fiber]; norm_num)
    exact ⟨q, (Finset.mem_filter.1 hq).2⟩
  obtain ⟨q, hq⟩ := hsurj
  set c := gluedArcCircle L H l
  have hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := (lowerCircle_spec L H).1 (.inr l)
  have hrange : range c = gluedArc L H l := range_gluedArcCircle L H l
  set q' := W.reverse.partner q
  have hq' : W.reverse.matching q' = l := (W.reverse.matching_partner q).trans hq
  have hmem : ∀ a, W.reverse.matching a = l → neckPoint L H a (1 / 4) ∈ gluedArc L H l :=
    fun a ha => (mem_gluedArc_iff L H _ _).2
      (.inr (.inr ⟨a, ha, 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩))
  obtain ⟨hsm, hper, hne, hinj⟩ := hc.comp_circleExp (by simp)
  obtain ⟨u, hu⟩ := (hrange ▸ hmem q hq : neckPoint L H q (1 / 4) ∈ range c)
  obtain ⟨u', hu'⟩ := (hrange ▸ hmem q' hq' : neckPoint L H q' (1 / 4) ∈ range c)
  have h14 : (1 / 4 : ℝ) ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd : u ≠ u' := fun e => W.reverse.partner_ne q
    (neckPoint_injective L H (q := q') (q' := q) h14 h14 (by rw [← hu', ← hu, e])).1
  set θ₀ := Complex.arg u
  set θ₁ := toIcoMod Real.two_pi_pos θ₀ (Complex.arg u')
  have hθ₁ : Circle.exp θ₁ = u' := by
    have he : Circle.exp θ₁ = Circle.exp (Complex.arg u') := Circle.exp_eq_exp.2
      ⟨-toIcoDiv Real.two_pi_pos θ₀ (Complex.arg u'), by
        simp only [θ₁, toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
    rwa [Circle.exp_arg] at he
  have hθ : θ₁ - θ₀ ∈ Ioo 0 (2 * π) := by
    have h := toIcoMod_mem_Ico Real.two_pi_pos θ₀ (Complex.arg u')
    refine ⟨sub_pos.2 (h.1.lt_of_ne fun e => hd ?_), by linarith [h.2]⟩
    rw [← hθ₁, ← show θ₀ = θ₁ from e, Circle.exp_arg]
  obtain ⟨φ, hφ, hφd, hφp, hφ0, hφπ⟩ := exists_angleChange hθ
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφd
  set γ : ℝ → GluedSurface L H := fun s => c (Circle.exp (φ s))
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := hsm.comp hφ.contMDiff
  have hγp : Periodic γ (2 * π) := fun s => by
    simp only [γ, hφp, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hγv : ∀ s, curveVelocity γ s ≠ 0 := fun s h => by
    have hd' : HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ s)) s :=
      (hφ.differentiable (by simp) s).hasDerivAt.hasFDerivAt
    have hmd := mfderiv_comp_apply s (g := c ∘ Circle.exp) (f := φ)
      (hsm.mdifferentiableAt (by simp)) hd'.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
    rw [hd'.hasMFDerivAt.mfderiv] at hmd
    obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] ℂ,
        A = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) (φ s) := ⟨_, rfl⟩
    have h1 : A (deriv φ s) = (0 : ℂ) := by
      have h' := hmd.symm.trans h
      have he : ContinuousLinearMap.toSpanSingleton ℝ (deriv φ s) (1 : ℝ) = deriv φ s :=
        one_smul ℝ _
      rw [← he, hA]
      exact h'
    have h2 : A (1 : ℝ) = (0 : ℂ) := by
      have h3 : deriv φ s • A (1 : ℝ) = (0 : ℂ) := by
        rw [← map_smul, smul_eq_mul, mul_one, h1]
      exact (smul_eq_zero.1 h3).resolve_left (hφd s).ne'
    exact hne (φ s) (hA.symm.trans (ContinuousLinearMap.ext_ring h2))
  have hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, s - t = n * (2 * π) := fun s t h => by
    obtain ⟨n, hn⟩ := hinj _ _ h
    have hshift : φ (t + n * (2 * π)) = φ t + n * (2 * π) := by
      have hp : Periodic (fun x => φ x - x) (2 * π) := fun x => by simp only [hφp]; ring
      have : φ (t + n * (2 * π)) - (t + n * (2 * π)) = φ t - t := hp.int_mul n t
      linarith
    exact ⟨n, by linarith [hφmono.injective (show φ s = φ (t + n * (2 * π)) by linarith)]⟩
  have hγr : range γ = gluedArc L H l := by
    rw [← hrange]
    refine subset_antisymm (range_subset_iff.2 fun s => mem_range_self _) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨n, hn⟩ := exists_int_gt ((Complex.arg v - θ₀) / (2 * π))
    obtain ⟨m, hm⟩ := exists_int_lt ((Complex.arg v - θ₀) / (2 * π))
    have hk : ∀ j : ℤ, φ (j * (2 * π)) = θ₀ + j * (2 * π) := fun j => by
      have hp : Periodic (fun x => φ x - x) (2 * π) := fun x => by simp only [hφp]; ring
      have := hp.int_mul j 0
      simp only [zero_add, hφ0, sub_zero] at this
      linarith
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [lt_div_iff₀ (by positivity)] at hm
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc
      (show (m : ℝ) * (2 * π) ≤ n * (2 * π) by linarith) hφ.continuous.continuousOn
      (show Complex.arg v ∈ Icc (φ (m * (2 * π))) (φ (n * (2 * π))) by
        rw [hk, hk]; exact ⟨by linarith, by linarith⟩)
    exact ⟨s, by simp only [γ, hs, Circle.exp_arg]⟩
  have h0 : γ 0 = neckPoint L H q (1 / 4) := by
    simp only [γ, hφ0, θ₀, Circle.exp_arg, hu]
  have hπ : γ π = neckPoint L H q' (1 / 4) := by simp only [γ, hφπ, hθ₁, hu']
  -- between the two points the arc keeps to one side
  have hoff : ∀ s, (∀ n : ℤ, s ≠ n * π) → γ s ∈ leftPart L H ∪ rightPart L H := fun s hs => by
    by_contra h
    obtain ⟨a, ha, hae⟩ := exists_eq_neckPoint L H (hγr ▸ mem_range_self s)
      (fun h' => h (.inl h')) fun h' => h (.inr h')
    rcases W.reverse.eq_or_eq_partner (ha.trans hq.symm) with rfl | rfl
    · obtain ⟨n, hn⟩ := hγi s 0 (hae.trans h0.symm)
      exact hs (2 * n) (by push_cast; linarith)
    · obtain ⟨n, hn⟩ := hγi s π (hae.trans hπ.symm)
      exact hs (2 * n + 1) (by push_cast; linarith)
  have hside : ∀ a b : ℝ, (∀ n : ℤ, ∀ s ∈ Ioo a b, s ≠ n * π) →
      (∀ s ∈ Ioo a b, γ s ∈ leftPart L H) ∨ ∀ s ∈ Ioo a b, γ s ∈ rightPart L H := by
    intro a b hab
    rcases (isPreconnected_Ioo.image γ hγs.continuous.continuousOn).subset_or_subset
      (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H)
      (image_subset_iff.2 fun s hs => hoff s fun n => hab n s hs) with h | h
    · exact .inl fun s hs => h ⟨s, hs, rfl⟩
    · exact .inr fun s hs => h ⟨s, hs, rfl⟩
  have hI₀ : ∀ n : ℤ, ∀ s ∈ Ioo (0 : ℝ) π, s ≠ n * π := fun n s hs e => by
    have h1 : (0 : ℝ) < n := by nlinarith [hs.1, Real.pi_pos]
    have h2 : (n : ℝ) < 1 := by nlinarith [hs.2, Real.pi_pos]
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  have hI₁ : ∀ n : ℤ, ∀ s ∈ Ioo π (2 * π), s ≠ n * π := fun n s hs e => by
    have h1 : (1 : ℝ) < n := by nlinarith [hs.1, Real.pi_pos]
    have h2 : (n : ℝ) < 2 := by nlinarith [hs.2, Real.pi_pos]
    have h1' : (1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    omega
  have hpts : ∀ p ∈ gluedArc L H l, ∃ s, (s = 0 ∨ s = π ∨ s ∈ Ioo 0 π ∨ s ∈ Ioo π (2 * π)) ∧
      γ s = p := fun p hp => by
    obtain ⟨s, rfl⟩ := hγr ▸ hp
    obtain ⟨t, ht, he⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos s
    refine ⟨t, ?_, he.symm⟩
    rcases ht.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases lt_trichotomy t π with h' | h' | h'
    exacts [.inr (.inr (.inl ⟨h, h'⟩)), .inr (.inl h'), .inr (.inr (.inr ⟨h', ht.2⟩))]
  have hparts : ∀ a, W.reverse.matching a = l → ∀ p ∈ gluedArc L H l,
      p = neckPoint L H a (1 / 4) → p ∉ leftPart L H ∧ p ∉ rightPart L H :=
    fun a _ p _ e => e ▸ neckPoint_notMem_parts L H a
  have hboth : (∃ p ∈ gluedArc L H l, p ∈ leftPart L H) ∧
      ∃ p ∈ gluedArc L H l, p ∈ rightPart L H := by
    constructor
    · refine ⟨_, (mem_gluedArc_iff L H l _).2 (.inl ⟨_, hq ▸ rayPoint_half_mem L q, rfl⟩), _,
        notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (rayPoint_half_mem L q).2, rfl⟩
    · refine ⟨_, (mem_gluedArc_iff L H l _).2 (.inr (.inl
        ⟨_, (show W.matching q.rev = l from hq) ▸ rayPoint_half_mem H q.rev, rfl⟩)), _,
        notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
          (rayPoint_half_mem H q.rev).2, rfl⟩
  have hlr := disjoint_left.1 (disjoint_leftPart_rightPart L H)
  rcases hside 0 π hI₀ with hA | hA <;> rcases hside π (2 * π) hI₁ with hB | hB
  · obtain ⟨p, hp, hpr⟩ := hboth.2
    obtain ⟨s, hs, rfl⟩ := hpts p hp
    rcases hs with rfl | rfl | hs | hs
    · exact absurd hpr (hparts q hq _ hp h0).2
    · exact absurd hpr (hparts q' hq' _ hp hπ).2
    · exact absurd hpr (hlr (hA s hs))
    · exact absurd hpr (hlr (hB s hs))
  · exact ⟨q, γ, hq, ⟨hγs, hγp, hγv, hγi⟩, hγr, h0, hπ, hA, hB⟩
  · -- the parameter from the other point
    have hshift : ∀ s, γ (s + π + π) = γ s := fun s => by
      rw [show s + π + π = s + 2 * π by ring]; exact hγp s
    refine ⟨q', fun s => γ (s + π), hq', ⟨hγs.comp (contDiff_id.add contDiff_const).contMDiff,
      fun s => by show γ (s + 2 * π + π) = _; rw [show s + 2 * π + π = s + π + 2 * π by ring, hγp],
      fun s => ?_, fun s t h => ?_⟩, ?_, ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
    · have hlin : HasFDerivAt (fun u : ℝ => u + π) (ContinuousLinearMap.id ℝ ℝ) s :=
        (hasFDerivAt_id s).add_const π
      have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ fun u : ℝ => u + π) s (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (s + π)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + π) s (1 : ℝ)) :=
        mfderiv_comp_apply s (hγs.mdifferentiableAt (by simp))
          hlin.hasMFDerivAt.mdifferentiableAt _
      rw [hlin.hasMFDerivAt.mfderiv] at h
      exact fun h' => hγv (s + π) (h.symm.trans h')
    · obtain ⟨n, hn⟩ := hγi _ _ h
      exact ⟨n, by linarith⟩
    · rw [← hγr]
      exact (Equiv.addRight π).surjective.range_comp γ
    · simpa using hπ
    · show γ (π + π) = _
      rw [W.reverse.partner_partner, ← h0, ← hshift 0, zero_add]
    · exact hB _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · show γ (s + π) ∈ _
      rw [show s + π = s - π + π + π by ring, hshift]
      exact hA _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · obtain ⟨p, hp, hpl⟩ := hboth.1
    obtain ⟨s, hs, rfl⟩ := hpts p hp
    rcases hs with rfl | rfl | hs | hs
    · exact absurd hpl (hparts q hq _ hp h0).1
    · exact absurd hpl (hparts q' hq' _ hp hπ).1
    · exact absurd (hA s hs) (hlr hpl)
    · exact absurd (hB s hs) (hlr hpl)

end FloerTheory.BorderedUniqueness.Cap

end
