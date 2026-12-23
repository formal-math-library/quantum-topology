/-
The first step of the induction over a hierarchy in the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosedLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.DualRates
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.FibreDuals
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Balls
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideSheet

/-!
# The first context

In the closed manifold of a knot with a Seifert surface of least positive genus the squeezed angle
turns outside the first piece, and together with the two dual functions it is what the induction
over a hierarchy of the piece starts from.

## Main results

* `FurtherProofs.PropertyP.exists_isContext_closed`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Rates

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {F : N → ℂ}
  {x : N}

/-- At a real value of a map to the circle its turn rate is that of the imaginary part. -/
theorem rateAlong_im_eq {e : ℝ} (he : e * e = 1) (hx : F x = e)
    (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (F y).im) x = e * turnRate X F x := by
  rw [turnRate, hx, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc, he,
    one_mul]

private theorem mdifferentiableAt_im (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).im) x :=
  (Complex.imCLM.contDiff.contMDiff.comp hF).mdifferentiableAt (by simp)

end Rates

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The two dual functions and the angle have degree one, and the fibre of the angle is regular,
connected and of genus at least two. -/
theorem isOddFibre_closedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hF : F.HasGenus g) (hg : 0 < g) (c : ℝ)
    (h1 : ∀ p, closedAngle T φ p = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (closedAngle T φ) p ≠ 0) :
    IsOddFibre (narrowDual T c) (waistDual T) (closedAngle T φ) := by
  have ha := contMDiff_narrowDual T c
  have hb := contMDiff_waistDual T
  have hE := contMDiff_closedAngle T hX hT
  refine ⟨ha, hb, hE, norm_narrowDual T c, norm_waistDual T, norm_closedAngle T hX hT, h1,
    isConnected_fibre T hX hT, hasDualCurves_fibre T hX hT hF hg, fun p hp hpa hpb => ?_, ?_⟩
  · refine (surjective_mfderiv_three_iff (mdifferentiableAt_im ha) (mdifferentiableAt_im hb)
      (mdifferentiableAt_im hE)).2 fun r s t => ?_
    obtain ⟨v, h2, h3, h4⟩ := exists_turnRates_narrowDual T hX hT c
      ((narrowDual_eq_neg_one_iff T c p).1 hpa) t (-s) (-r)
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [hpa]; norm_num), h4]
      ring
    · rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [hpb]; norm_num), h3 hpb]
      ring
    · rw [rateAlong_im_eq (e := 1) (by norm_num) (by rw [hp]; norm_num), h2, one_mul]
  · have h2 : {p | closedAngle T φ p = 1 ∧ narrowDual T c p = -1 ∧ waistDual T p = -1} =
        {(gluing T).inr (dualPoint 1)} := by
      ext p
      rw [mem_singleton_iff, ← dual_eq_iff T hX hT, Circle.coe_one, mem_ofPred_eq,
        narrowDual_eq_neg_one_iff]
      tauto
    rw [h2, ncard_singleton]
    exact odd_one

/-- **The first context.** The closed manifold of a knot of positive genus has a side that is a copy
of a taut piece and with which the induction over a hierarchy starts. -/
theorem exists_isContext_closed (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) (hpos : 0 < g) :
    ∃ (P : Piece SphereThree) (c : ℝ) (h : Closed T → ℝ) (G : Closed T → ℂ),
      (P.IsTaut ∧ IsConnected P.edge ∧ P.sutures.Nonempty ∧ P.filled = ∅) ∧
      HasCopiesOf {⟨SphereThree, P⟩} h G ∧ IsContext h (narrowDual T c) (waistDual T) G ∧
      IsOddFibre (narrowDual T c) (waistDual T) (closedAngle T φ) ∧
      (∀ p, G p = 1 → closedAngle T φ p = 1) ∧
      ∀ p, closedAngle T φ p = 1 → G =ᶠ[𝓝 p] closedAngle T φ := by
  obtain ⟨P, ε, q, h, G, hP, H, hcopy⟩ := exists_isSqueezedAngle T hX hT hg hF
  have hG := H.turnsOutside.contMDiff
  have hin : ∀ p, 0 ≤ h p → p ∈ range (gluing T).inl := fun p hp => by
    by_contra h1
    exact (H.neg_of_notMem h1).not_ge hp
  have hsurf : ∀ p, surfaceDual T p = 1 → p ∉ range (gluing T).inl := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := (surfaceDual_eq_one_iff T p).1 hp
    refine inr_notMem_range_inl T fun h1 => ?_
    have h2 := h1.2
    rw [show torusCoord 2 y.1 = Circle.exp Real.pi from hy, Circle.coe_exp,
      Complex.exp_pi_mul_I] at h2
    norm_num [Complex.mem_slitPlane_iff] at h2
  obtain ⟨c, hc⟩ := exists_eventually_narrowDual_eq_one T H.turnsOutside.isCompactSide.isCompact
    fun p hp h1 => hsurf p h1 (hin p hp)
  have hodd : IsOddFibre (narrowDual T c) (waistDual T) (closedAngle T φ) := by
    refine isOddFibre_closedAngle T hX hT hF hpos c fun p hp h1 => ?_
    have h2 : G p = 1 := (H.eventually_eq p hp).self_of_nhds.trans hp
    have h3 : h p < 0 := not_le.1 fun h3 => by
      have := H.turnsOutside.re_neg p h3
      norm_num [h2] at this
    obtain ⟨v, hv, -⟩ := H.turnsOutside.exists_turn p h3.le
    have h4 : complexRate (fun _ => v) G p = 0 := by
      rw [complexRate, (H.eventually_eq p hp).mfderiv_eq, h1]
      rfl
    rw [turnRate_eq_im (hG.mdifferentiableAt (by simp)), h4, mul_zero, Complex.zero_im] at hv
    exact hv.false
  have hturn : ∀ p, narrowDual T c p = -1 → ∀ r s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) (fun y => (narrowDual T c y).im) p = r ∧
      (waistDual T p = -1 → rateAlong (fun _ => v) (fun y => (waistDual T y).im) p = s) ∧
      turnRate (fun _ => v) G p = t := fun p hp r s t => by
    have hp1 := (narrowDual_eq_neg_one_iff T c p).1 hp
    obtain ⟨k, hk, hkv⟩ := H.exists_turn p (hsurf p hp1)
    obtain ⟨v, h2, h3, h4⟩ := exists_turnRates_narrowDual T hX hT c hp1 (t / k) (-s) (-r)
    refine ⟨v, ?_, fun h5 => ?_, by rw [hkv, h2, mul_div_cancel₀ _ hk.ne']⟩
    · rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [hp]; norm_num), h4]
      ring
    · rw [rateAlong_im_eq (e := -1) (by norm_num) (by rw [h5]; norm_num), h3 h5]
      ring
  set z : Circle := ⟨ofHalfAngle q, mem_sphere_zero_iff_norm.2 (norm_ofHalfAngle q)⟩
  have hlevel : range (waistCurve T z) = {p | G p = -1 ∧ narrowDual T c p = -1} := by
    rw [range_waistCurve T hX hT]
    exact ext fun p => and_congr (H.eq_neg_one_iff p).symm (narrowDual_eq_neg_one_iff T c p).symm
  refine ⟨P, c, h, G, hP, fun p hp => ⟨_, rfl, _, _, 1, hcopy, hin p hp⟩, {
    H.turnsOutside, hodd.congr hG H.turnsOutside.norm_eq_one H.angle_eq_one H.eventually_eq with
    isPreconnected_level := H.isPreconnected_level hX hT
    eventually_eq_one := fun p hp => (hc p hp).and ?_
    surjective_turn := fun p hpa hpb u => ?_
    exists_dual := ⟨narrowDual T c, waistCurve T z, contMDiff_narrowDual T c, norm_narrowDual T c,
      hc, fun p hp hpc => ?_,
      ⟨continuous_waistCurve T z, periodic_waistCurve T z, fun t => hlevel ▸ mem_range_self t⟩,
      injOn_waistCurve T z, hlevel, hasDegree_waistCurve T z⟩ }, hodd, H.angle_eq_one,
    H.eventually_eq⟩
  · filter_upwards [(gluing T).isOpenEmbedding_inl.isOpen_range.mem_nhds (hin p hp)] with y hy
    obtain ⟨x, rfl⟩ := hy
    rfl
  · obtain ⟨v, h1, h2, h3⟩ := hturn p hpa u.1 u.2.1 u.2.2
    exact ⟨v, Prod.ext h1 (Prod.ext (h2 hpb) h3)⟩
  · refine (surjective_mfderiv_pair_iff (mdifferentiableAt_im hG)
      (mdifferentiableAt_im (contMDiff_narrowDual T c))).2 fun s t => ?_
    obtain ⟨v, h1, -, h2⟩ := hturn p hpc t 0 (-s)
    refine ⟨v, (rateAlong_im_eq (e := -1) (by norm_num) (by rw [hp]; norm_num) fun _ => v).trans ?_,
      h1⟩
    rw [h2]
    ring

end FurtherProofs.PropertyP

end
