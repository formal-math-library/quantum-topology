/-
The corners that the circles of a sided finger make in the regions which it crosses.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerOutside
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.CornerSplit
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.FingerTipCells

/-!
# Corners beside a sided finger

Over each of its verticals a sided finger has two new crossings.  The part of a square above the
finger has one corner at the upper one on each side, the part below has one at the lower one and
one on the line, and the part of the last bigon beyond the finger has one at each of the two.

## Main results

* `FloerAnalysis.BP.encard_corners_eq_card`: corners of a region at given crossings.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_below`: the part below is a square.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_above`: so is the part above.
* `FloerAnalysis.BP.IsSidedFinger.isPolygonRegion_beyond`: so is what is left of the bigon.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

/-- One quarter at a crossing lies in a region which is read in a disc by two positive signs. -/
theorem IsDisc.encard_quarters_eq_one {D : PointedDiagram} {φ : ℂ → D.Surface} {O : Set ℂ}
    (hφ : IsDisc φ O) {v : ℂ} (hv : v ∈ O)
    (hp : φ v ∈ circleSet D.lower ∩ circleSet D.upper) {T : Set D.Surface}
    (hT : ∃ y, T = connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) y)
    {sa sb : ℂ → ℝ} (hca : Continuous sa) (hcb : Continuous sb)
    (hev : ∀ᶠ u in 𝓝 v, (φ u ∈ circleSet D.lower ↔ sa u = 0) ∧
      (φ u ∈ circleSet D.upper ↔ sb u = 0) ∧ (φ u ∈ T ↔ 0 < sb u ∧ 0 < sa u))
    (hnear : ∀ j : ZMod 4, ∃ᶠ u in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb u ∧
      0 < (-1 : ℝ) ^ (j.val / 2) * sa u)
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) (φ v) c) :
    {j : ZMod 4 | cornerSet c j ⊆ T}.encard = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hev.and (hφ.isOpen.mem_nhds hv))
  have hrO : closedBall v r ⊆ O := fun u hu => (hsub hu).2
  have hi := hφ.injOn.mono hrO
  have hg := Jordan.continuousOn_invFunOn (isCompact_closedBall v r)
    (hφ.contMDiffOn.continuousOn.mono hrO) hi
  set g := invFunOn φ (closedBall v r)
  have hgl : ∀ u ∈ ball v r, g (φ u) = u := fun u hu =>
    hi.leftInvOn_invFunOn (ball_subset_closedBall hu)
  have hU : φ '' ball v r ∈ 𝓝 (φ v) := (hφ.isOpen_image isOpen_ball
    (ball_subset_closedBall.trans hrO)).mem_nhds (mem_image_of_mem φ (mem_ball_self hr))
  have hgU := hg.mono (image_mono (f := φ) ball_subset_closedBall)
  refine BP.encard_quarters_eq_one D hp hc hU (hca.comp_continuousOn hgU)
    (hcb.comp_continuousOn hgU) ?_ ?_ (fun j => ?_) hT ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [Function.comp_apply, hgl u hu]
    exact (hsub (ball_subset_closedBall hu)).1.1
  · rintro _ ⟨u, hu, rfl⟩
    rw [Function.comp_apply, hgl u hu]
    exact (hsub (ball_subset_closedBall hu)).1.2.1
  · refine (hφ.contMDiffOn.continuousOn.continuousAt (hφ.isOpen.mem_nhds hv)).tendsto.frequently
      (((hnear j).and_eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).mono fun u hu => ?_)
    simp only [Function.comp_apply, hgl u hu.2]
    exact hu.1
  · rintro _ ⟨u, hu, rfl⟩
    simp only [Function.comp_apply, hgl u hu]
    exact (hsub (ball_subset_closedBall hu)).1.2.2

/-- **Corners at given crossings.**  If among the crossings in a set only those of a finite set lie
in the closure of a region and each of these has one quarter in it, there are as many corners as
points. -/
theorem encard_corners_eq_card (D : PointedDiagram) {T S : Set D.Surface}
    (P : Finset D.Surface) {c : (circleSet D.lower ∩ circleSet D.upper : Set D.Surface) →
      OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : ∀ p : (circleSet D.lower ∩ circleSet D.upper : Set D.Surface),
      IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p.1 (c p))
    (hmem : ∀ p ∈ P, p ∈ circleSet D.lower ∩ circleSet D.upper ∧ p ∈ S)
    (honly : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, p ∈ S → p ∈ closure T → p ∈ P)
    (hone : ∀ p ∈ P, ∀ c, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p c →
      {j : ZMod 4 | cornerSet c j ⊆ T}.encard = 1) :
    {d : (circleSet D.lower ∩ circleSet D.upper : Set D.Surface) × ZMod 4 |
      (d.1 : D.Surface) ∈ S ∧ cornerSet (c d.1) d.2 ⊆ T}.encard = P.card := by
  classical
  have hex : ∀ q : P, ∃ j, {j : ZMod 4 | cornerSet (c ⟨q, (hmem q q.2).1⟩) j ⊆ T} = {j} :=
    fun q => encard_eq_one.1 (hone q q.2 _ (hc ⟨q, (hmem q q.2).1⟩))
  choose f hf using hex
  set ι : P → (circleSet D.lower ∩ circleSet D.upper : Set D.Surface) × ZMod 4 :=
    fun q => (⟨q, (hmem q q.2).1⟩, f q)
  have hι : Injective ι := fun a b h =>
    Subtype.ext (congrArg Subtype.val (congrArg Prod.fst h) :)
  rw [show {d : (circleSet D.lower ∩ circleSet D.upper : Set D.Surface) × ZMod 4 |
      (d.1 : D.Surface) ∈ S ∧ cornerSet (c d.1) d.2 ⊆ T} = range ι from ?_, ← image_univ,
    hι.injOn.encard_image]
  · simp
  ext ⟨p, i⟩
  constructor
  · rintro ⟨hS, hi⟩
    have hP := honly p p.2 hS (INV.mem_closure_of_cornerSet_subset (hc p) hi)
    exact ⟨⟨p, hP⟩, Prod.ext rfl ((hf ⟨p, hP⟩).le hi).symm⟩
  · rintro ⟨q, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    exact ⟨(hmem q q.2).2, (hf q).ge rfl⟩

/-- The height of the right circle against a positive height. -/
theorem arcHeight_lt_iff {x y : ℝ} (hy : 0 < y) :
    arcHeight x < y ↔ 0 < (x - 1 / 2) ^ 2 + y ^ 2 - 1 := by
  rw [arcHeight, Real.sqrt_lt' hy]
  constructor <;> intro <;> linarith

/-- The height of the circle is positive over a vertical of a finger. -/
theorem arcHeight_pos {c : ℝ} (h : 9 / 10 < c) (h' : c < 3 / 2) :
    0 < arcHeight c ∧ arcHeight c ^ 2 = 1 - (c - 1 / 2) ^ 2 := by
  have : 0 < 1 - (c - 1 / 2) ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.2 this, Real.sq_sqrt this.le⟩

namespace IsSidedFinger

open _root_.FloerAnalysis.BP.IsSidedFinger

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}
  (h : IsSidedFinger D R φ C j)

/-- In the rectangle the lower circles are the left round circle and the verticals, the upper
circles the right round circle and the old upper circles. -/
theorem mem_addPair_circles_iff {u : ℂ} (hu : u ∈ sidedBox) :
    (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ↔
        (u.re + 1 / 2) ^ 2 + u.im ^ 2 = 1 ∨ u.re ∈ C) ∧
      (φ u ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper ↔
        (u.re - 1 / 2) ^ 2 + u.im ^ 2 = 1 ∨ φ u ∈ circleSet D.upper) := by
  set P := h.isStraightFinger.isFingerDisc.pairData
  have hs : ∀ c : ℂ, ‖c‖ = 1 / 2 → (φ u ∈ φ '' sphere c 1 ↔ u ∈ sphere c 1) := fun c hc =>
    h.isDisc.injOn.mem_image_iff (((BP.ball_half_subset hc).2.1.trans
      closedBall_subset_fingerBox).trans fingerBox_subset) hu
  rw [P.circleSet_lower, P.circleSet_upper,
    show range P.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _,
    show range P.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _, mem_union, mem_union,
    hs _ (by simp), hs _ (by simp), mem_spheres_iff.1, mem_spheres_iff.2]
  exact ⟨or_congr_right (h.mem_lower u hu), Iff.rfl⟩

include h in
/-- A crossing on a new circle is a point of the right round circle over zero or over a
vertical. -/
theorem exists_of_newCrossing {p : D.Surface}
    (hp : p ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
      circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper)
    (hn : p ∈ range h.isStraightFinger.isFingerDisc.pairData.a ∪
      range h.isStraightFinger.isFingerDisc.pairData.b) :
    ∃ v ∈ closedBall (0 : ℂ) 2, φ v = p ∧ (v.re - 1 / 2) ^ 2 + v.im ^ 2 = 1 ∧
      (v.re = 0 ∨ v.re ∈ C) := by
  set P := h.isStraightFinger.isFingerDisc.pairData
  have hbox : closedBall (0 : ℂ) 2 ⊆ sidedBox :=
    closedBall_subset_fingerBox.trans fingerBox_subset
  have ha : range P.a = φ '' sphere (-(1 / 2)) 1 := range_discCircle φ _
  have hb : range P.b = φ '' sphere (1 / 2) 1 := range_discCircle φ _
  obtain ⟨v, hv, hold, rfl⟩ : ∃ v ∈ closedBall (0 : ℂ) 2,
      φ v ∉ circleSet D.upper ∧ φ v = p := by
    rcases hn with e | e
    · obtain ⟨v, hv, rfl⟩ := ha.le e
      refine ⟨v, (BP.ball_half_subset (c := -(1 / 2)) (by simp)).2.1 hv, fun hu => ?_, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact disjoint_left.1 (P.a_disjoint_upper i) e hi
    · obtain ⟨v, hv, rfl⟩ := hb.le e
      refine ⟨v, (BP.ball_half_subset (c := 1 / 2) (by simp)).2.1 hv, fun hu => ?_, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact disjoint_left.1 (P.b_disjoint i) e hi
  obtain ⟨hl, hu⟩ := hp
  rw [(h.mem_addPair_circles_iff (hbox hv)).1] at hl
  rw [(h.mem_addPair_circles_iff (hbox hv)).2, or_iff_left hold] at hu
  exact ⟨v, hv, rfl, hu, hl.imp_left fun e => (commonPair_spec.1 ⟨e, hu⟩).1⟩

include h in
/-- A crossing of the finger over a vertical is a crossing of the diagram on a new circle. -/
theorem mem_newCrossing {v : ℂ} (hC : v.re ∈ C) (hv : |v.im| = arcHeight v.re) :
    φ v ∈ circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower ∩
        circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper ∧
      φ v ∈ range h.isStraightFinger.isFingerDisc.pairData.a ∪
        range h.isStraightFinger.isFingerDisc.pairData.b ∧ v ∈ sidedBox := by
  have h1 := h.lt _ hC
  have h2 := h.lt_three_halves _ hC
  have him := abs_le.1 (hv.trans_le (arcHeight_le_one _))
  have hbox : v ∈ sidedBox :=
    ⟨⟨by linarith, by linarith⟩, by linarith [him.1], by linarith [him.2]⟩
  have hs : v ∈ sphere (1 / 2 : ℂ) 1 :=
    (mem_sphere_half_iff_arcHeight ⟨by linarith, h2⟩).2 hv
  refine ⟨⟨(h.mem_addPair_circles_iff hbox).1.2 (Or.inr hC), ?_⟩, Or.inr ?_, hbox⟩
  · exact (h.mem_addPair_circles_iff hbox).2.2 (Or.inl (mem_spheres_iff.2.1 hs))
  · exact (range_discCircle φ (1 / 2 : ℂ)).ge (mem_image_of_mem φ hs)

include h in
/-- At a crossing over a vertical one quarter lies in a region on one side of the vertical and
outside the circle. -/
theorem encard_quarters_arc {v : ℂ} (hC : v.re ∈ C) (hv : |v.im| = arcHeight v.re) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {T : Set D.Surface}
    (hT : ∃ y, T = connectedComponentIn (offFinger h) y)
    (hev : ∀ᶠ u in 𝓝 v,
      φ u ∈ T ↔ 0 < (u.re - 1 / 2) ^ 2 + u.im ^ 2 - 1 ∧ 0 < σ * (u.re - v.re))
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) (φ v) c) :
    {i : ZMod 4 | cornerSet c i ⊆ T}.encard = 1 := by
  obtain ⟨hp, -, hbox⟩ := h.mem_newCrossing hC hv
  have h1 := h.lt _ hC
  obtain ⟨hpos, hsq⟩ := arcHeight_pos h1 (h.lt_three_halves _ hC)
  have hvu : (v.re - 1 / 2) ^ 2 + v.im ^ 2 = 1 := by rw [← sq_abs v.im, hv, hsq]; ring
  have him : v.im ≠ 0 := fun e => by rw [e, abs_zero] at hv; linarith
  have him4 : -4 < v.im := by
    linarith [(abs_le.1 (hv.trans_le (arcHeight_le_one v.re))).1]
  refine IsDisc.encard_quarters_eq_one (D := h.isStraightFinger.isFingerDisc.pairData.addPair)
    h.isDisc hbox hp hT (sa := fun u => σ * (u.re - v.re))
    (sb := fun u => (u.re - 1 / 2) ^ 2 + u.im ^ 2 - 1) (by fun_prop) (by fun_prop) ?_
    (fun i => frequently_signs (La := fun d => σ * d.re) (Qa := fun _ => 0)
      (Lb := fun d => 2 * (v.re - 1 / 2) * d.re + 2 * v.im * d.im)
      (Qb := fun d => d.re ^ 2 + d.im ^ 2) (fun d t => ?_) (fun d t => ?_) (fun x y => ?_) i) hc
  · filter_upwards [hev, (h.isDisc.isOpen).mem_nhds hbox,
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (1 / 2 : ℝ) < v.re by linarith)),
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        ((C.erase v.re).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp : v.re ∉ _)),
      Complex.continuous_im.continuousAt.preimage_mem_nhds (Ioi_mem_nhds him4)]
      with u hu hubox hre hne himu
    refine ⟨?_, ?_, hu⟩
    · rw [(h.mem_addPair_circles_iff hubox).1]
      constructor
      · rintro (e | e)
        · nlinarith [show 1 / 2 < u.re from hre]
        · rw [show u.re = v.re from by_contra fun he =>
            hne (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨he, e⟩)), sub_self, mul_zero]
      · intro e
        rcases hσ with rfl | rfl <;> exact Or.inr (by rwa [show u.re = v.re by linarith])
    · rw [(h.mem_addPair_circles_iff hubox).2, sub_eq_zero]
      exact or_iff_left fun e => by linarith [h.mem_upper u hubox e, show -4 < u.im from himu]
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination hvu
  · refine ⟨⟨σ * x, (y - 2 * (v.re - 1 / 2) * (σ * x)) / (2 * v.im)⟩, ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> ring
    · field_simp
      ring

include h in
/-- Over a vertical one quarter of the crossing with the line lies in a region above the line on
one side. -/
theorem encard_quarters_line {v : ℂ} (hC : v.re ∈ C) (hv : v.im = -4) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {T : Set D.Surface}
    (hT : ∃ y, T = connectedComponentIn (offFinger h) y)
    (hev : ∀ᶠ u in 𝓝 v, φ u ∈ T ↔ 0 < u.im + 4 ∧ 0 < σ * (u.re - v.re))
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
      (circleSet h.isStraightFinger.isFingerDisc.pairData.addPair.upper) (φ v) c) :
    {i : ZMod 4 | cornerSet c i ⊆ T}.encard = 1 := by
  have h1 := h.lt _ hC
  have hbox : v ∈ sidedBox :=
    ⟨⟨by linarith, by linarith [h.lt_three_halves _ hC]⟩, by linarith, by linarith⟩
  have hp := And.intro ((h.mem_addPair_circles_iff hbox).1.2 (Or.inr hC))
    ((h.mem_addPair_circles_iff hbox).2.2 (Or.inr (h.line ⟨_, hC⟩ v hbox hv)))
  refine IsDisc.encard_quarters_eq_one (D := h.isStraightFinger.isFingerDisc.pairData.addPair)
    h.isDisc hbox hp hT (sa := fun u => σ * (u.re - v.re)) (sb := fun u => u.im + 4)
    (by fun_prop) (by fun_prop) ?_
    (fun i => frequently_signs (La := fun d => σ * d.re) (Qa := fun _ => 0)
      (Lb := fun d => d.im) (Qb := fun _ => 0) (fun d t => ?_) (fun d t => ?_) (fun x y => ?_) i)
    hc
  · filter_upwards [hev, (h.isDisc.isOpen).mem_nhds hbox,
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (1 / 2 : ℝ) < v.re by linarith)),
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        ((C.erase v.re).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp : v.re ∉ _)),
      Complex.continuous_im.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show v.im < -2 by linarith))]
      with u hu hubox hre hne himu
    refine ⟨?_, ?_, hu⟩
    · rw [(h.mem_addPair_circles_iff hubox).1]
      constructor
      · rintro (e | e)
        · nlinarith [show 1 / 2 < u.re from hre]
        · rw [show u.re = v.re from by_contra fun he =>
            hne (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨he, e⟩)), sub_self, mul_zero]
      · intro e
        rcases hσ with rfl | rfl <;> exact Or.inr (by rwa [show u.re = v.re by linarith])
    · rw [(h.mem_addPair_circles_iff hubox).2, or_iff_right fun e => by
        nlinarith [show u.im < -2 from himu]]
      exact ⟨fun e => by linarith [h.mem_upper u hubox e],
        fun e => h.line ⟨_, hC⟩ u hubox (by linarith)⟩
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    linear_combination hv
  · exact ⟨⟨σ * x, y⟩, by rcases hσ with rfl | rfl <;> ring, rfl⟩

end IsSidedFinger

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
