/-
The triple of the zero surgery of a winding frame, and the two sides of its meridian.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.Supplements.TwoHandleTriple.Direction
import Canon.Lemmas.Links2.Proofs.SurgeryTriangle.Quadruple
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LoopShift
import Canon.Lemmas.Published5.CircleTranslates
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SubordinatePosition

/-!
# The triple of the zero surgery

The lower circles of a winding frame, its cores and the circles of the zero surgery are a triple
subordinate to a knot, for each of the two basepoints.  The longitude crosses the meridian once,
from the left to the right.  At the point of the meridian on the radius of the basepoints the region
of `z` is on the left and that of `w` on the right.

## Main results

* `FloerAnalysis.eventually_sidePoint_mem`: the regions on the two sides of a curve.
* `FloerAnalysis.Surgery.WindingFrame.isTwoHandleTriple_zeroFamily`: the triple.
* `FloerAnalysis.Surgery.WindingFrame.crossingSign_zeroFamily`: the crossing.
* `FloerAnalysis.Surgery.WindingFrame.eventually_sidePoint_core`: the two basepoints.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open Published2.Links.SurgeryTriangle (isPointedTriple_multiDiagram)

noncomputable section

namespace FloerAnalysis

/-- **The regions on the two sides of a curve.**  If a path that crosses the curve from the right to
the left is just after the crossing in one region and just before it in another one, then so are the
points beside the curve. -/
theorem eventually_sidePoint_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (hv : ∀ s, velocity c s ≠ 0)
    {θ : ℝ} {C : Set S} (hC : IsClosed C)
    (hloc : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ C → y ∈ range c) {σ : ℝ → S}
    (hσ : σ 0 = c (Circle.exp θ)) (hσc : ContinuousAt σ 0) {x : S}
    (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) {v : ℂ}
    (hd : HasDerivAt (fun ε => chartAt ℂ x (σ ε)) v 0)
    (hpos : 0 < (conj (coordVelocity c x (Circle.exp θ)) * v).im) {p q : S}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ ε ∈ connectedComponentIn Cᶜ p)
    (hq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ (-ε) ∈ connectedComponentIn Cᶜ q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint c θ ε ∈ connectedComponentIn Cᶜ p ∧
      sidePoint c θ (-ε) ∈ connectedComponentIn Cᶜ q := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have key : ∀ r : S, ∃ L R : ℤ, ∀ τ : ℝ → S, τ 0 = c (Circle.exp θ) → ContinuousAt τ 0 → ∀ w : ℂ,
      HasDerivAt (fun ε => chartAt ℂ x (τ ε)) w 0 →
      0 < (conj (coordVelocity c x (Circle.exp θ)) * w).im → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (τ ε ∈ connectedComponentIn Cᶜ r ↔ L = 1) ∧ (τ (-ε) ∈ connectedComponentIn Cᶜ r ↔ R = 1) :=
      fun r => by
    obtain ⟨L, R, h⟩ := exists_sides hinj hc hv hx
      (f := fun y => if y ∈ connectedComponentIn Cᶜ r then (1 : ℤ) else 0) (by
        filter_upwards [hloc] with y hy hyc
        have hyC : y ∈ Cᶜ := fun h => hyc (hy h)
        filter_upwards [hC.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyC)]
          with z hz
        have e := connectedComponentIn_eq hz
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · rw [connectedComponentIn_eq h, ← e]
          exact mem_connectedComponentIn hyC
        · rw [connectedComponentIn_eq h]
          exact hz)
    refine ⟨L, R, fun τ h0 hτ w hw hwp => ?_⟩
    filter_upwards [h.self_of_nhds.2 τ h0 hτ w hw hwp] with ε hε
    obtain ⟨-, -, h1, h2⟩ := hε
    constructor
    · rw [← h1]
      split_ifs with h <;> simp [h]
    · rw [← h2]
      split_ifs with h <;> simp [h]
  have hside : 0 < (conj (coordVelocity c x (Circle.exp θ)) *
      (Complex.I * coordVelocity c x (Circle.exp θ))).im := by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hv _) hx)
  have hs0 : sidePoint c θ 0 = c (Circle.exp θ) := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have hsc : ContinuousAt (sidePoint c θ) 0 := by
    rw [ContinuousAt, hs0]
    exact tendsto_sidePoint c θ
  obtain ⟨L, R, h⟩ := key p
  obtain ⟨L', R', h'⟩ := key q
  have h1 : L = 1 := by
    obtain ⟨ε, h1, h2⟩ := ((h σ hσ hσc v hd hpos).and hp).exists
    exact h1.1.1 h2
  have h2 : R' = 1 := by
    obtain ⟨ε, h1, h2⟩ := ((h' σ hσ hσc v hd hpos).and hq).exists
    exact h1.2.1 h2
  filter_upwards [h _ hs0 hsc _ (hasDerivAt_chartAt_sidePoint hx) hside,
    h' _ hs0 hsc _ (hasDerivAt_chartAt_sidePoint hx) hside] with ε h3 h4
  exact ⟨h3.1.2 h1, h4.2.2 h2⟩

namespace Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

omit [RiemannSurface S] in
/-- A point of the middle radius off the core is off all circles. -/
theorem notMem_zeroTriple {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0) :
    F.band F.μ (F.s₀, t) ∈ offTriple F.lower F.core F.zeroFamily := by
  have h1 := ht.trans_lt (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [offTriple, circleSet_zeroFamily, mem_compl_iff, mem_union, mem_union, not_or, not_or]
  exact ⟨⟨F.notMem_lower h1, F.notMem_core h1 h0⟩, F.notMem_loopShift ht⟩

/-- **The triple of the zero surgery** is subordinate to a knot. -/
theorem isTwoHandleTriple_zeroFamily {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0) :
    IsTwoHandleTriple F.lower F.core F.zeroFamily (F.band F.μ (F.s₀, t)) 1 := by
  have : Nonempty S := ⟨F.band F.μ 0⟩
  have h1 := ht.trans_lt (show (1 / 4 : ℝ) < 1 by norm_num)
  have hoff := F.notMem_zeroTriple ht h0
  rw [offTriple, circleSet_zeroFamily, union_right_comm] at hoff
  refine Supplements.TwoHandleTriple.isTwoHandleTriple_comp_inv
    ⟨isPointedTriple_multiDiagram (F.isWoundProfile_loopShift.triple hoff) rfl (0 : Fin 1) (i := 0)
      (j := 2) (l := 1) (by decide) (by decide) (by decide),
    F.hasSubordinatePosition_wound isShift_loopShift fun i hi p hp he => hi ?_⟩
  exact F.band_disjoint i F.μ p _ (hp.trans_lt (by norm_num)) h1 he

/-- **The crossing of the meridian and the longitude.** -/
theorem crossingSign_zeroFamily :
    F.core F.μ (Circle.exp (F.s₀ + loopShift 0)) = F.zeroFamily F.μ 1 ∧
      crossingSign (F.core F.μ) (F.zeroFamily F.μ) (Circle.exp (F.s₀ + loopShift 0)) 1 = -1 := by
  have e : F.zeroFamily F.μ 1 = F.band F.μ (F.s₀ + loopShift 0, 0) := by
    rw [zeroFamily, comp_apply, inv_one, ← Circle.exp_zero, F.wound_self_exp loopShift (by simp)]
  refine ⟨(F.core_exp _ _).trans e.symm, ?_⟩
  have hcore : velocity (F.core F.μ) (Circle.exp (F.s₀ + loopShift 0)) =
      Isotopy.bandDeriv (F.band F.μ) (F.s₀ + loopShift 0, 0) (1, 0) := by
    have := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl)
      (fun _ => abs_zero.trans_lt one_pos) (F.s₀ + loopShift 0)
    simpa [core] using this
  have him : ∀ u v : ℂ, (conj u * v).im = signedArea u v := fun u v => by
    simp [signedArea, Complex.mul_im]; ring
  have hpos : 0 < signedArea (Isotopy.bandDeriv (F.band F.μ) (F.s₀ + loopShift 0, 0) (1, 0))
      (Isotopy.bandDeriv (F.band F.μ) (F.s₀ + loopShift 0, 0) (0, 1)) :=
    F.band_pos F.μ (F.s₀ + loopShift 0, 0) (by simp)
  rw [zeroFamily, Published5.crossingSign_comp_inv, inv_one, crossingSign, hcore,
    ← Circle.exp_zero, F.velocity_wound isShift_loopShift (by simp), him, Isotopy.signedArea_map,
    sign_pos (by simpa using hpos)]
  rfl

omit [RiemannSurface S] in
/-- The meridian meets the longitude nowhere else. -/
theorem range_core_inter_zeroFamily : range (F.core F.μ) ∩ range (F.zeroFamily F.μ) =
    {F.core F.μ (Circle.exp (F.s₀ + loopShift 0))} := by
  rw [range_zeroFamily, F.range_core_inter_wound_self isShift_loopShift, F.core_exp]

omit [RiemannSurface S] in
/-- On the radius of the basepoints the meridian is off all other circles. -/
theorem core_notMem_zeroTriple :
    F.core F.μ (Circle.exp F.s₀) ∉ circleSet F.lower ∪ circleSet F.zeroFamily := by
  rw [F.core_exp, circleSet_zeroFamily, mem_union, not_or]
  exact ⟨F.notMem_lower (by simp), F.notMem_loopShift (by simp)⟩

/-- **The two sides of the meridian** on the radius of the basepoints: `z` is on the left and `w` on
the right. -/
theorem eventually_sidePoint_core : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    FloerAnalysis.sidePoint (F.core F.μ) F.s₀ ε ∈
        connectedComponentIn (offTriple F.lower F.core F.zeroFamily) F.zPoint ∧
      FloerAnalysis.sidePoint (F.core F.μ) F.s₀ (-ε) ∈
        connectedComponentIn (offTriple F.lower F.core F.zeroFamily) F.wPoint := by
  have hfc := F.isCurveFamily_core
  have hw := F.isCurveFamily_wound isShift_loopShift
  have hlc := F.isCurveFamily_lower
  have hclosed : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) := fun h =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (h.continuous i)).isClosed
  have hC : IsClosed (circleSet F.lower ∪ circleSet F.core ∪ circleSet F.zeroFamily) := by
    rw [circleSet_zeroFamily]
    exact ((hclosed hlc).union (hclosed hfc)).union (hclosed hw)
  have hx : F.core F.μ (Circle.exp F.s₀) = F.band F.μ (F.s₀, 0) := F.core_exp _ _
  have hband : Continuous fun u : ℝ => F.band F.μ (F.s₀, u) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  have hoff : ∀ u : ℝ, |u| ≤ 1 / 4 → u ≠ 0 →
      F.band F.μ (F.s₀, u) ∈ offTriple F.lower F.core F.zeroFamily := fun u hu h0 =>
    F.notMem_zeroTriple hu h0
  refine eventually_sidePoint_mem (hfc.injective F.μ) (hfc.contMDiff F.μ) (hfc.velocity_ne_zero F.μ)
    hC ?_ (σ := fun u => F.band F.μ (F.s₀, u)) hx.symm hband.continuousAt
    (x := F.core F.μ (Circle.exp F.s₀)) (mem_chart_source ℂ _)
    (v := Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (0, 1)) ?_ ?_ ?_ ?_
  · have h1 : F.core F.μ (Circle.exp F.s₀) ∉
        circleSet F.lower ∪ circleSet F.zeroFamily ∪ ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.core j) := by
      rintro (h | h)
      · exact F.core_notMem_zeroTriple h
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hfc.disjoint hj) h (mem_range_self _)
    have h2 : IsClosed (circleSet F.lower ∪ circleSet F.zeroFamily ∪
        ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.core j)) := by
      rw [circleSet_zeroFamily]
      exact ((hclosed hlc).union (hclosed hw)).union ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (hfc.continuous j)).isClosed)
    filter_upwards [h2.isOpen_compl.mem_nhds h1] with y hy hyC
    simp only [mem_compl_iff, mem_union, not_or] at hy
    rcases hyC with (h | h) | h
    · exact absurd h hy.1.1
    · obtain ⟨j, h⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hj
      · exact h
      · exact absurd (mem_iUnion₂.2 ⟨j, hj, h⟩) hy.2
    · exact absurd h hy.1.2
  · rw [hx]
    exact ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀, 0)).comp_hasDerivAt_of_eq
      (f := fun u : ℝ => (F.s₀, u)) 0 ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_id (0 : ℝ)))
      rfl
  · have hvel : coordVelocity (F.core F.μ) (F.core F.μ (Circle.exp F.s₀)) (Circle.exp F.s₀) =
        Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (1, 0) := by
      rw [(hasDerivAt_coordVelocity (hfc.contMDiff F.μ) (mem_chart_source ℂ _)).unique
        (hasDerivAt_velocity (hfc.contMDiff F.μ) F.s₀)]
      have := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl)
        (fun _ => abs_zero.trans_lt one_pos) F.s₀
      simpa [core] using this
    have him : ∀ u v : ℂ, (conj u * v).im = signedArea u v := fun u v => by
      simp [signedArea, Complex.mul_im]; ring
    rw [hvel, him]
    exact F.band_pos F.μ (F.s₀, 0) (by simp)
  · have hpre : IsPreconnected ((fun u : ℝ => F.band F.μ (F.s₀, u)) '' Ioc 0 (1 / 4)) :=
      isPreconnected_Ioc.image _ hband.continuousOn
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    refine hpre.subset_connectedComponentIn (x := F.zPoint) ⟨1 / 4, by norm_num, rfl⟩ ?_
      (mem_image_of_mem _ hε)
    rintro _ ⟨u, hu, rfl⟩
    exact hoff u (by rw [abs_of_pos hu.1]; exact hu.2) hu.1.ne'
  · have hpre : IsPreconnected ((fun u : ℝ => F.band F.μ (F.s₀, u)) '' Ico (-(1 / 4)) 0) :=
      isPreconnected_Ico.image _ hband.continuousOn
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε
    refine hpre.subset_connectedComponentIn (x := F.wPoint) ⟨-(1 / 4), by norm_num, rfl⟩ ?_
      (mem_image_of_mem _ (show -ε ∈ Ico (-(1 / 4) : ℝ) 0 from
        ⟨neg_le_neg hε.2, neg_lt_zero.2 hε.1⟩))
    rintro _ ⟨u, hu, rfl⟩
    exact hoff u (by rw [abs_of_neg hu.2]; linarith [hu.1]) hu.2.ne

end Surgery.WindingFrame

end FloerAnalysis

end
