/-
The two curves of the move of the basepoint in the band of the meridian and their crossings.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ProductProfiles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple

/-!
# The curves of the move of the basepoint

In the band of the meridian the two curves are the graphs of the heights of `ProductProfiles` at
the offsets from the radius opposite to that of the longitude.  For small parameters the second
curve of a twisted system meets them only where its strands are straight: their dips below a
quarter lie near the radius of the longitude, which it misses.

## Main definitions

* `KnotFloer.SurgeryFormula.dipHeight`, `lowHeight`: the two heights.

## Main results

* `KnotFloer.SurgeryFormula.im_graph_graph_ne_zero`: two graphs are transverse.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.im_graph_ne_zero`: so are a graph and the curve.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_clear`: the dips.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Real Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The height of the first curve of the move in the band of the meridian. -/
def dipHeight (κ s₀ s : ℝ) : ℝ :=
  dippedHeight κ (s - (s₀ + π))

/-- The height of the second curve of the move there. -/
def lowHeight (κ ν s₀ s : ℝ) : ℝ :=
  loweredHeight κ ν (s - (s₀ + π))

variable {κ ν s₀ : ℝ}

/-- Both heights are smooth and periodic. -/
theorem moveHeight_spec (κ ν s₀ : ℝ) :
    (ContDiff ℝ ∞ (dipHeight κ s₀) ∧ Periodic (dipHeight κ s₀) (2 * π)) ∧
      ContDiff ℝ ∞ (lowHeight κ ν s₀) ∧ Periodic (lowHeight κ ν s₀) (2 * π) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := productHeight_spec κ ν
  refine ⟨⟨h1.comp (contDiff_id.sub contDiff_const), fun s => ?_⟩,
    h3.comp (contDiff_id.sub contDiff_const), fun s => ?_⟩
  · rw [dipHeight, dipHeight, ← h2 (s - (s₀ + π))]
    ring_nf
  · rw [lowHeight, lowHeight, ← h4 (s - (s₀ + π))]
    ring_nf

/-- Their derivatives are those of the profiles. -/
theorem deriv_moveHeight (κ ν s₀ s : ℝ) :
    deriv (dipHeight κ s₀) s = deriv (dippedHeight κ) (s - (s₀ + π)) ∧
      deriv (lowHeight κ ν s₀) s - deriv (dipHeight κ s₀) s =
        deriv (fun u => loweredHeight κ ν u - dippedHeight κ u) (s - (s₀ + π)) := by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := productHeight_spec κ ν
  have d1 : deriv (dipHeight κ s₀) s = deriv (dippedHeight κ) (s - (s₀ + π)) :=
    deriv_comp_sub_const (f := dippedHeight κ) (a := s₀ + π) (x := s)
  have d3 : deriv (lowHeight κ ν s₀) s = deriv (loweredHeight κ ν) (s - (s₀ + π)) :=
    deriv_comp_sub_const (f := loweredHeight κ ν) (a := s₀ + π) (x := s)
  refine ⟨d1, ?_⟩
  rw [d1, d3, deriv_fun_sub (h3.differentiable (by simp) _) (h1.differentiable (by simp) _)]

/-- The heights stay in the band, the second one below the meridian. -/
theorem moveHeight_mem (hκ : 0 ≤ κ) (hν : 0 ≤ ν) (hκν : κ + ν < 1 / 8) (s₀ s : ℝ) :
    |dipHeight κ s₀ s| < 1 / 2 ∧ |lowHeight κ ν s₀ s| < 1 / 2 ∧ lowHeight κ ν s₀ s < 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := productHeight_mem hκ hν (s - (s₀ + π))
  exact ⟨abs_lt.2 ⟨by unfold dipHeight; linarith, by unfold dipHeight; linarith⟩,
    abs_lt.2 ⟨by unfold lowHeight; linarith, by unfold lowHeight; linarith⟩,
    by unfold lowHeight; linarith⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- **Two graphs of a band are transverse** if their slopes differ at their common points. -/
theorem im_graph_graph_ne_zero (j : Fin (t + 1)) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π))
    (hfb : ∀ s, |f s| < 1) (hgb : ∀ s, |g s| < 1)
    (hne : ∀ s, f s = g s → deriv f s ≠ deriv g s) (u w : Circle)
    (he : graphCircle (F.band j) f u = graphCircle (F.band j) g w) :
    ((starRingEnd ℂ) (velocity (graphCircle (F.band j) f) u) *
      velocity (graphCircle (F.band j) g) w).im ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective w
  simp only [graphCircle, Manifold.circleDescent_exp ((F.isBand j).periodic_graph hfp),
    Manifold.circleDescent_exp ((F.isBand j).periodic_graph hgp)] at he
  obtain ⟨h2, k, hk⟩ := (F.isBand j).injective (s, f s) (r, g r) (hfb s) (hgb r) he
  simp only at h2 hk
  have er : r = s + (-k : ℤ) * (2 * π) := by push_cast; linarith
  rw [Circle.exp_eq_exp.2 ⟨-k, er⟩]
  have hfg : f s = g s := h2.trans (by rw [er, hgp.int_mul (-k) s])
  rw [F.velocity_graph j hf hfp hfb, F.velocity_graph j hg hgp hgb, hfg]
  refine (F.isBand j).im_conj_mul_ne_zero (hgb s) ?_
  simpa [sub_ne_zero] using (hne s hfg).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ}
  {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- In the middle of the band the strands of the second curve are straight. -/
theorem deriv_twistLevel_middle (j : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    deriv (twistLevel q n m a ε b j) θ = 0 := by
  have hI : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := abs_le.1 hθ
  have hd := (contDiff_twistLevel (q := q) (n := n) (m := m) (a := a) (ε := ε) (b := b)
    (j := j)).differentiable (by simp) θ
  rw [← hd.derivWithin (uniqueDiffOn_Icc (by norm_num) θ hI)]
  refine ((hasDerivWithinAt_const θ (Icc (-(1 / 4) : ℝ) (1 / 4))
    (twistLevel q n m a ε b j 0)).congr_of_eventuallyEq ?_ ?_).derivWithin
      (uniqueDiffOn_Icc (by norm_num) θ hI)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [twistLevel_middle hx, twistLevel_middle (by norm_num)]
  · rw [twistLevel_middle hI, twistLevel_middle (by norm_num)]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **A graph in the middle of the band is transverse to the second curve**, if it leaves the
middle only off the second family. -/
theorem im_graph_ne_zero {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hper : Periodic h (2 * π))
    (hb : ∀ s, |h s| < 1)
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    (u w : Circle) (he : δ u = graphCircle (F.band F.μ) h w) :
    ((starRingEnd ℂ) (velocity δ u) * velocity (graphCircle (F.band F.μ) h) w).im ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  rw [F.velocity_graph F.μ hh hper hb]
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)] at he
  have hθ : |h s| ≤ 1 / 4 := (hclear s).resolve_right fun hn =>
    hn (mem_iUnion.2 ⟨F.μ, u, by rw [fractionalFamily_self]; exact he⟩)
  obtain ⟨l, rfl, k, hk⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
    D.second.injective (hθ.trans (by norm_num)) he
  rw [D.second.curve.velocity_exp_band D.second.strands D.second.frame D.second.injective l
    (hθ.trans_lt (by norm_num)), deriv_twistLevel_middle _ hθ, mul_zero]
  have e := congrArg (fun x => bandDeriv (F.band F.μ) (x, h s)) hk
  simp only [(F.isBand F.μ).bandDeriv_periodic_int] at e
  rw [← e]
  refine (F.isBand F.μ).im_conj_mul_ne_zero (hb s) ?_
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  simp [hq, D.first.frame.pos.ne']

/-- **The dips clear the second family.**  For small parameters the heights leave the middle of
the band only off the second family, and so is the segment below the first basepoint. -/
theorem exists_clear : ∃ κ₀ > 0, κ₀ ≤ 1 / 32 ∧
    (∀ θ ∈ Icc (-(1 / 4) - 3 * κ₀) (-(1 / 4)),
      F.band F.μ (F.s₀, θ) ∉ circleSet (fractionalFamily F δ)) ∧
    ∀ κ ν, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ ν → ν ≤ κ₀ → ∀ s,
      (|dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
        F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ)) ∧
      (|lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
        F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ)) := by
  have := F.isOfType.compactSpace
  have := F.isOfType.connectedSpace
  have := SmoothEmbedding.isManifold_real S
  have hδe : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ := D.second.curve.isSmoothEmbedding
  have hfam : CurveFamily.IsCurveFamily (fractionalFamily F δ) := by
    rw [← waveFamily_translate]
    exact isCurveFamily_waveFamily (by norm_num) hδe D.second.missesTunnels
  have hclosed : IsClosed (circleSet (fractionalFamily F δ)) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hfam.continuous k)).isClosed
  have h0 : F.band F.μ (F.s₀, -(1 / 4)) ∉ circleSet (fractionalFamily F δ) := fun h =>
    D.segment_notMem (x := -(1 / 4)) (by norm_num) (Or.inr h)
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhds_iff.1
    (((F.isBand F.μ).contMDiff.continuous.continuousAt).preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds h0))
  set w : ℝ := min (η₁ / 2) (1 / 8) with hw
  have hw0 : 0 < w := lt_min (by linarith) (by norm_num)
  have hw8 : w ≤ 1 / 8 := min_le_right _ _
  have hw1 : w < η₁ := (min_le_left _ _).trans_lt (by linarith)
  have hπ := Real.pi_gt_three
  set C : ℝ := smoothStep (Real.cos (1 / 4)) 1 (Real.cos w)
  have hcos := cos_lt_one_of_pos (w := 1 / 4) (by norm_num) (by linarith)
  have hC : C < 1 := by
    have h1 := strictMonoOn_smoothStep (lo := Real.cos (1 / 4)) (hi := 1)
      ⟨Real.cos_le_cos_of_nonneg_of_le_pi hw0.le (by linarith) (by linarith), Real.cos_le_one w⟩
      ⟨hcos.le, le_rfl⟩ (cos_lt_one_of_pos hw0 (by linarith))
    rwa [smoothStep_of_ge hcos le_rfl] at h1
  have hC0 : 0 ≤ C := smoothTransition.nonneg _
  set κ₀ : ℝ := min (min (1 / 32) (η₁ / 16)) ((1 - C) / 64) with hκ₀
  have hκ0 : 0 < κ₀ := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hκ32 : κ₀ ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hκη : κ₀ ≤ η₁ / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hκC : κ₀ ≤ (1 - C) / 64 := min_le_right _ _
  have hbox : ∀ s θ, |s - F.s₀| < η₁ → |θ - -(1 / 4)| < η₁ →
      F.band F.μ (s, θ) ∉ circleSet (fractionalFamily F δ) := fun s θ h1 h2 =>
    hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨h1, h2⟩)
  refine ⟨κ₀, hκ0, hκ32, fun θ hθ => hbox _ _ (by simpa using hη₁)
    (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), fun κ ν hκ hκ' hν hν' s => ?_⟩
  set u := s - (F.s₀ + π) with hu
  obtain ⟨b0, b1⟩ := (cosineHump_spec (1 / 4) π).2.2 u
  -- a deep point of either height is near the radius of the longitude
  have hdeep : C < cosineHump (1 / 4) π u → ∀ θ ∈ Icc (-(1 / 4) - 2 * κ₀) (-(1 / 4) : ℝ),
      F.band F.μ (s, θ) ∉ circleSet (fractionalFamily F δ) := fun hH θ hθ => by
    have hlt : Real.cos w < Real.cos (u - π) := lt_of_not_ge fun hge =>
      hH.not_ge (monotone_smoothStep hcos hge)
    set v := toIocMod Real.two_pi_pos (-π) (u - π)
    have hv : v ∈ Ioc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) (u - π)
      rwa [show -π + 2 * π = π by ring] at this
    obtain ⟨k, hk⟩ : ∃ k : ℤ, u - π = v + k * (2 * π) := ⟨toIocDiv Real.two_pi_pos (-π) (u - π), by
      rw [← zsmul_eq_mul]
      exact (toIocMod_add_toIocDiv_zsmul _ _ _).symm⟩
    rw [hk, Real.cos_add_int_mul_two_pi, ← Real.cos_abs v] at hlt
    have hvw : |v| < w := lt_of_not_ge fun hge => hlt.not_ge
      (Real.cos_le_cos_of_nonneg_of_le_pi hw0.le (abs_le.2 ⟨hv.1.le, hv.2⟩) hge)
    have hs : s = F.s₀ + v + ((k + 1 : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linarith
    rw [hs, (F.isBand F.μ).periodic_int]
    exact hbox _ _ (by rw [add_sub_cancel_left]; linarith)
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  obtain ⟨⟨d1, d2⟩, l1, l2⟩ := productHeight_mem hκ hν u
  constructor
  · rcases le_or_gt (-(1 / 4)) (dippedHeight κ u) with h | h
    · exact Or.inl (abs_le.2 ⟨h, by unfold dipHeight; linarith⟩)
    · refine Or.inr (hdeep ?_ _ ⟨by unfold dipHeight; linarith, h.le⟩)
      obtain ⟨a0, -⟩ := (cosineHump_spec (2 / 5) 2).2.2 u
      simp only [dippedHeight] at h
      nlinarith
  · rcases le_or_gt (-(1 / 4)) (loweredHeight κ ν u) with h | h
    · exact Or.inl (abs_le.2 ⟨h, by unfold lowHeight; linarith⟩)
    · refine Or.inr (hdeep ?_ _ ⟨by unfold lowHeight; linarith, h.le⟩)
      obtain ⟨c0, -⟩ := (cosineHump_spec (1 / 4) (3 / 4)).2.2 u
      simp only [loweredHeight] at h
      nlinarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
