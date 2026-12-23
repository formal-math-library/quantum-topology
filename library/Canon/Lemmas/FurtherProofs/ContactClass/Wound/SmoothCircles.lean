/-
Disjoint circles of a surface made smooth by an isotopy that fixes a closed set which they meet.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Surface.CircleGraph
import Canon.Lemmas.Surface.CircleReparam
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Smoothing disjoint circles and fixing a closed set

Disjoint embedded circles of a closed smooth surface, with no smoothness, are carried by an isotopy
of the surface to smoothly embedded circles.  The isotopy can fix a closed set which meets the
circles in finitely many points, if they are smooth there already.

There is a smooth atlas in which the circles are straight.  Adding to the circles the boundaries of
small squares, which cross them at the given points, one can take the given charts there.  Then the
isotopy carries this atlas to the given one near the circles.

## Main result

* `FurtherProofs.ContactClass.exists_isotopy_smooth_circles_rel`: the isotopy.
-/

open Set Metric Topology Filter Function
open scoped Manifold ContDiff unitInterval
open Manifold (partialDiffeomorphOfChartSymm)

noncomputable section

namespace FurtherProofs.ContactClass

/-- The boundary of the square with the corners `±i` and `2 ± i`. -/
private def square : Set ℂ := frontier (Icc 0 2 ×ℂ Icc (-1) 1)

/-- The points of the four sides. -/
private theorem mem_square {w : ℂ} : w ∈ square ↔
    (w.re ∈ Icc 0 2 ∧ (w.im = -1 ∨ w.im = 1)) ∨ (w.re = 0 ∨ w.re = 2) ∧ w.im ∈ Icc (-1) 1 := by
  rw [square, Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc (by norm_num),
    frontier_Icc (by norm_num)]
  simp [Complex.mem_reProdIm]

/-- The boundary of the square is a circle. -/
private theorem exists_range_eq_square : ∃ b : Circle → ℂ, IsEmbedding b ∧ range b = square := by
  obtain ⟨h, -, -, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 1)
    (((convex_Icc 0 2).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Icc (-1) 1).is_linear_preimage Complex.imLm.isLinear))
    ⟨1, by simp [Complex.interior_reProdIm, Complex.mem_reProdIm]⟩
    (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  refine ⟨fun z => h.symm z, h.symm.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  calc
    range (fun z : Circle => h.symm z) = h.symm '' range ((↑) : Circle → ℂ) := range_comp _ _
    _ = h.symm '' sphere 0 1 := congrArg _ Subtype.range_coe
    _ = square := by rw [← hh, ← image_comp, h.symm_comp_self, image_id, square]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- Disjoint charts about finitely many points of a set, which is the real axis there. -/
private theorem exists_disjoint_charts {A P : Set X} (hP : P.Finite) (hPA : P ⊆ A)
    (hsm : ∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, p ∈ φ.source ∧
      ∀ᶠ y in 𝓝 p, y ∈ A ↔ (φ y).im = 0) :
    ∃ e : X → OpenPartialHomeomorph X ℂ, (P.PairwiseDisjoint fun p => (e p).source) ∧
      ∀ p ∈ P, p ∈ (e p).source ∧ e p p = 0 ∧ ball 0 4 ⊆ (e p).target ∧
        (∀ y ∈ (e p).source, y ∈ A ↔ (e p y).im = 0) ∧
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
          ∀ y ∈ (e p).source, y ∈ φ.source ∧ φ y = e p y := by
  obtain ⟨U, hU, hUd⟩ := hP.t2_separation
  have key (p : X) : ∃ e : OpenPartialHomeomorph X ℂ, p ∈ P → e.source ⊆ U p ∧ p ∈ e.source ∧
      e p = 0 ∧ ball 0 4 ⊆ e.target ∧ (∀ y ∈ e.source, y ∈ A ↔ (e y).im = 0) ∧
      ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        ∀ y ∈ e.source, y ∈ φ.source ∧ φ y = e y := by
    by_cases hp : p ∈ P
    swap
    · exact ⟨chartAt ℂ p, fun h => absurd h hp⟩
    obtain ⟨φ, hpφ, h⟩ := hsm p hp
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 h
    set e := φ.toOpenPartialHomeomorph.restrOpen _ (hOo.inter (hU p).2)
    have hpe : p ∈ e.source := ⟨hpφ, hpO, (hU p).1⟩
    obtain ⟨ρ, hρ, hρe⟩ := isOpen_iff.1 e.open_target _ (e.map_source hpe)
    have h4 : ((4 / ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    let τ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
      { toEquiv := (Equiv.subRight (φ p)).trans (Equiv.mulLeft₀ _ h4)
        contMDiff_toFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff
        contMDiff_invFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff }
    have hτ (z : ℂ) : τ z = (4 / ρ : ℝ) * (z - φ p) := rfl
    refine ⟨e.transHomeomorph τ.toHomeomorph, fun _ => ⟨fun y hy => hy.2.2, hpe, ?_, fun z hz => ?_,
      fun y hy => ?_, φ.trans τ.toPartialDiffeomorph, fun y hy => ⟨⟨hy.1, mem_univ _⟩, rfl⟩⟩⟩
    · show τ (φ p) = 0
      rw [hτ, sub_self, mul_zero]
    · refine hρe (mem_ball.2 ?_)
      show dist (((4 / ρ : ℝ) : ℂ)⁻¹ * z + φ p) (φ p) < ρ
      rw [dist_eq_norm, add_sub_cancel_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_div, div_mul_eq_mul_div, div_lt_iff₀ four_pos]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hρ
    · have him : (φ p).im = 0 := (hO p hpO).1 (hPA hp)
      show _ ↔ (τ (φ y)).im = 0
      rw [hO y hy.2.1, hτ, Complex.im_ofReal_mul, Complex.sub_im, him, sub_zero, mul_eq_zero,
        or_iff_right (by positivity)]
  choose e he using key
  exact ⟨e, hUd.mono_on fun p hp => (he p hp).1, fun p hp => (he p hp).2⟩

/-- A smooth atlas in which disjoint circles are straight, and which agrees with the given one near
finitely many points where the circles are smooth.  A small square crosses the circles there. -/
private theorem exists_smoothFamily_rel [CompactSpace X] {ι : Type*} [Finite ι]
    {a : ι → Circle → X} (ha : ∀ i, IsEmbedding (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {P : Set X} (hP : P.Finite)
    (hPA : P ⊆ ⋃ i, range (a i))
    (hsm : ∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, p ∈ φ.source ∧
      ∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), Port.IsSmoothFamily 𝒜 ∧
      (∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) ∧
      (∀ p ∈ P, ∃ χ ∈ 𝒜, p ∈ χ.source ∧ ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        ∀ y ∈ χ.source, y ∈ φ.source ∧ φ y = χ y) ∧
      ∀ q ∈ ⋃ i, range (a i), ∃ χ ∈ 𝒜, q ∈ χ.source ∧
        ((∀ᶠ y in 𝓝 q, y ∈ (⋃ i, range (a i)) ↔ (χ y).im = 0) ∨
          ∀ᶠ y in 𝓝 q, y ∈ (⋃ i, range (a i)) ↔ (χ y).re = 0) := by
  set A : Set X := ⋃ i, range (a i) with hA
  obtain ⟨e, hdis, he⟩ := exists_disjoint_charts hP hPA hsm
  obtain ⟨b, hb, hbr⟩ := exists_range_eq_square
  have hfin : Finite P := hP.to_subtype
  -- the squares
  have hsq (p : P) : square ⊆ (e p).target := fun w hw => (he p p.2).2.2.1 <| by
    have h : |w.re| ≤ 2 ∧ |w.im| ≤ 1 := by
      rw [abs_le, abs_le]
      rcases mem_square.1 hw with ⟨⟨h0, h1⟩, h2 | h2⟩ | ⟨h0 | h0, h1, h2⟩ <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith))
  set s : P → Circle → X := fun p z => (e p).symm (b z) with hs
  have hbs (z : Circle) : b z ∈ square := hbr ▸ mem_range_self z
  have hsr (p : P) (y : X) : y ∈ range (s p) ↔ y ∈ (e p).source ∧ e p y ∈ square := by
    refine ⟨?_, fun ⟨hy, hyq⟩ => ?_⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(e p).map_target (hsq p (hbs z)), ?_⟩
      rw [(e p).right_inv (hsq p (hbs z))]
      exact hbs z
    · obtain ⟨z, hz⟩ := hbr ▸ hyq
      exact ⟨z, (congrArg (e p).symm hz).trans ((e p).left_inv hy)⟩
  have hse (p : P) : IsEmbedding (s p) := (((e p).continuousOn_symm.comp_continuous hb.continuous
    fun z => hsq p (hbs z)).isClosedEmbedding fun z z' h =>
      hb.injective ((e p).symm.injOn (hsq p (hbs z)) (hsq p (hbs z')) h)).isEmbedding
  set Q : Set X := ⋃ p ∈ P, (e p).symm '' {0, 2} with hQ
  have hAs (p : P) : A ∩ range (s p) ⊆ Q := fun y ⟨hy, hys⟩ => by
    obtain ⟨hye, hyq⟩ := (hsr p y).1 hys
    have him := ((he p p.2).2.2.2.1 y hye).1 hy
    refine mem_biUnion p.2 ⟨e p y, ?_, (e p).left_inv hye⟩
    rcases mem_square.1 hyq with ⟨-, h | h⟩ | ⟨h | h, -⟩
    · norm_num [him] at h
    · norm_num [him] at h
    · exact .inl (Complex.ext h him)
    · exact .inr (Complex.ext h him)
  have hall : ⋃ i, range (Sum.elim a s i) = A ∪ ⋃ p, range (s p) := iUnion_sum
  have hcross (p : X) (hp : p ∈ P) (w : ℂ) (hw : w ∈ ({0, 2} : Set ℂ)) :
      ∃ c : OpenPartialHomeomorph X ℂ, (e p).symm w ∈ c.source ∧ c ((e p).symm w) = 0 ∧
        (∀ z ∈ c.target, c.symm z ∈ (⋃ i, range (Sum.elim a s i)) ↔ z.im = 0 ∨ z.re = 0) ∧
        ∀ y ∈ c.source, y ∈ (e p).source ∧ c y = e p y - w := by
    have hwe : w ∈ (e p).target := (he p hp).2.2.1 (mem_ball_zero_iff.2 <| by
      rcases hw with rfl | rfl <;> norm_num)
    set c := ((e p).symm.restrOpen (ball w 1) isOpen_ball).symm.transHomeomorph
      (Homeomorph.subRight w)
    have hc (y : X) : y ∈ c.source ↔ y ∈ (e p).source ∧ ‖e p y - w‖ < 1 := by
      rw [← dist_eq_norm]
      rfl
    refine ⟨c, (hc _).2 ⟨(e p).map_target hwe, ?_⟩, ?_, fun z hz => ?_, fun y hy =>
      ⟨((hc y).1 hy).1, rfl⟩⟩
    · rw [(e p).right_inv hwe, sub_self, norm_zero]
      exact one_pos
    · show e p ((e p).symm w) - w = 0
      rw [(e p).right_inv hwe, sub_self]
    · have hy := (hc _).1 (c.map_target hz)
      have hyz : e p (c.symm z) - w = z := c.right_inv hz
      set y := c.symm z
      have hyw : e p y = z + w := by rw [← hyz, sub_add_cancel]
      have hys : y ∈ ⋃ p, range (s p) ↔ e p y ∈ square := by
        refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨⟨p, hp⟩, (hsr ⟨p, hp⟩ y).2 ⟨hy.1, h⟩⟩⟩
        obtain ⟨p', h⟩ := mem_iUnion.1 h
        obtain ⟨h1, h2⟩ := (hsr p' y).1 h
        rwa [hdis.elim_set p'.2 hp y h1 hy.1] at h2
      rw [hyz] at hy
      obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hy.2)
      obtain ⟨h3, h4⟩ := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hy.2)
      rw [hall, mem_union, (he p hp).2.2.2.1 y hy.1, hys, mem_square, hyw, Complex.add_re,
        Complex.add_im]
      rcases hw with rfl | rfl
      · simp only [Complex.zero_re, Complex.zero_im, add_zero]
        refine or_congr_right ⟨?_, fun h => .inr ⟨.inl h, h3.le, h4.le⟩⟩
        rintro (⟨-, h | h⟩ | ⟨h | h, -⟩) <;> linarith
      · simp only [Complex.re_ofNat, Complex.im_ofNat, add_zero]
        refine or_congr_right ⟨?_, fun h => .inr ⟨.inr (by linarith), h3.le, h4.le⟩⟩
        rintro (⟨-, h | h⟩ | ⟨h | h, -⟩) <;> linarith
  -- the charts about the crossings; about the points of `P` they are smooth
  have hchart (x : X) : ∃ c : OpenPartialHomeomorph X ℂ, x ∈ Q → x ∈ c.source ∧ c x = 0 ∧
      (∀ z ∈ c.target, c.symm z ∈ (⋃ i, range (Sum.elim a s i)) ↔ z.im = 0 ∨ z.re = 0) ∧
      (∀ y ∈ c.source, y ∈ A ↔ (c y).im = 0) ∧
      (x ∈ P → ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        ∀ y ∈ c.source, y ∈ φ.source ∧ φ y = c y) := by
    by_cases hxP : x ∈ P
    · obtain ⟨hxe, hx0, -, hxA, φ, hφ⟩ := he x hxP
      have hx : (e x).symm 0 = x := hx0 ▸ (e x).left_inv hxe
      obtain ⟨c, h1, h2, h3, h4⟩ := hcross x hxP 0 (.inl rfl)
      rw [hx] at h1 h2
      simp only [sub_zero] at h4
      refine ⟨c, fun _ => ⟨h1, h2, h3, fun y hy => ?_, fun _ => ⟨φ, fun y hy => ?_⟩⟩⟩
      · rw [(h4 y hy).2, hxA y (h4 y hy).1]
      · rw [(h4 y hy).2]
        exact hφ y (h4 y hy).1
    by_cases hxQ : x ∈ Q
    · obtain ⟨p, hp, w, hw, rfl⟩ := mem_iUnion₂.1 hxQ
      obtain ⟨c, h1, h2, h3, h4⟩ := hcross p hp w hw
      refine ⟨c, fun _ => ⟨h1, h2, h3, fun y hy => ?_, fun h => absurd h hxP⟩⟩
      rw [(h4 y hy).2, (he p hp).2.2.2.1 y (h4 y hy).1, Complex.sub_im]
      rcases hw with rfl | rfl <;> simp
    · exact ⟨chartAt ℂ x, fun h => absurd h hxQ⟩
  choose c hc using hchart
  have hmeet : ∀ i k, i ≠ k → range (Sum.elim a s i) ∩ range (Sum.elim a s k) ⊆ Q := by
    rintro (i | p) (k | p') hik
    · exact (hd fun h => hik (congrArg _ h)).inter_eq.subset.trans (empty_subset _)
    · exact (inter_subset_inter_left _ (subset_iUnion _ i)).trans (hAs p')
    · rw [inter_comm]
      exact (inter_subset_inter_left _ (subset_iUnion _ k)).trans (hAs p)
    · rintro y ⟨hy, hy'⟩
      exact absurd (Subtype.ext (hdis.elim_set p.2 p'.2 y ((hsr p y).1 hy).1 ((hsr p' y).1 hy').1))
        fun h => hik (congrArg _ h)
  obtain ⟨𝒜, h𝒜, hcov, hver, hax⟩ := Surface.exists_smoothFamily_of_circles
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) (a := Sum.elim a s)
    (Sum.rec ha hse) (P := Q) (hP.biUnion fun p _ => (toFinite _).image _) hmeet c
    fun p hp => ⟨(hc p hp).1, (hc p hp).2.1, (hc p hp).2.2.1⟩
  refine ⟨𝒜, h𝒜, hcov, fun p hp => ?_, fun q hq => ?_⟩
  · have hpQ : p ∈ Q := mem_biUnion hp ⟨0, .inl rfl, (he p hp).2.1 ▸ (e p).left_inv (he p hp).1⟩
    obtain ⟨χ, hχ, hpχ, hs, hχc⟩ := hver p hpQ
    obtain ⟨φ, hφ⟩ := (hc p hpQ).2.2.2.2 hp
    exact ⟨χ, hχ, hpχ, φ, fun y hy => ⟨(hφ y (hs hy)).1, (hφ y (hs hy)).2.trans (hχc hy).symm⟩⟩
  by_cases hqQ : q ∈ Q
  · obtain ⟨χ, hχ, hqχ, hs, hχc⟩ := hver q hqQ
    refine ⟨χ, hχ, hqχ, .inl ?_⟩
    filter_upwards [χ.open_source.mem_nhds hqχ] with y hy
    rw [hχc hy, (hc q hqQ).2.2.2.1 y (hs hy)]
  · have hB : IsClosed (⋃ p, range (s p)) := isClosed_iUnion_of_finite fun p =>
      (isCompact_range (hse p).continuous).isClosed
    have hqB : q ∉ ⋃ p, range (s p) := fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact hqQ (hAs p ⟨hq, hp⟩)
    obtain ⟨χ, hχ, hqχ, h⟩ := hax q (hall ▸ .inl hq) hqQ
    have hev : ∀ᶠ y in 𝓝 q, y ∈ ⋃ i, range (Sum.elim a s i) ↔ y ∈ A := by
      filter_upwards [hB.isOpen_compl.mem_nhds hqB] with y hy
      rw [hall, mem_union, or_iff_left hy]
    refine ⟨χ, hχ, hqχ, h.imp (fun h => ?_) fun h => ?_⟩ <;>
    · filter_upwards [h, hev] with y hy hy'
      rw [← hy', hy]

/-- Near a compact set the charts of a second smooth structure are carried to charts of the first
one by an isotopy that fixes a closed set, if they are charts of the first one at the common
points. -/
private theorem exists_isotopy_charts_near {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] (b : S ≃ₜ X) {C K : Set X}
    (hC : IsClosed C) (hK : IsClosed K)
    (hCK : ∀ x ∈ C ∩ K, ∃ e ∈ atlas ℂ S, b.symm x ∈ e.source ∧
      ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, x ∈ φ.source ∧
        ∀ᶠ y in 𝓝 x, φ y = e (b.symm y)) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ s, ∀ x ∈ K, T s x = x) ∧
      ∀ e ∈ atlas ℂ S, ∀ x ∈ C, b.symm x ∈ e.source →
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, T 1 x ∈ φ.source ∧
          ∀ᶠ y in 𝓝 (T 1 x), φ y = e (b.symm ((T 1).symm y)) := by
  have hC' := hC.preimage b.continuous
  have hK' := hK.preimage b.continuous
  obtain ⟨O, hO, hCO, hOd⟩ := normal_exists_closure_subset (hC'.inter hK')
    (Port.isOpen_setOf_localDiffeomorphAt (J := 𝓘(ℝ, ℂ)) (f := b)) fun x hx => by
      obtain ⟨e, he, hxe, φ, hφ, hφe⟩ := hCK (b x) hx
      rw [b.symm_apply_apply] at hxe
      have hφx : φ (b x) = e x := by simpa using hφe.self_of_nhds
      have hxφ : e x ∈ φ.target := hφx ▸ φ.map_source hφ
      refine (((partialDiffeomorphOfChartSymm e (IsManifold.subset_maximalAtlas he)).symm.trans
        φ.symm).isLocalDiffeomorphAt _ _ _ ⟨hxe, hxφ⟩).congr_of_eventuallyEq ?_
      filter_upwards [b.continuous.continuousAt.eventually (hφe.and (φ.open_source.mem_nhds hφ))]
        with y hy
      show b y = φ.symm (e y)
      rw [← φ.left_inv hy.2]
      exact congrArg φ.symm (hy.1.trans (by simp))
  obtain ⟨M, hM, hMb, hM0, hMK, hMd⟩ := Port.exists_motion_localDiffeomorphAt (J := 𝓘(ℝ, ℂ)) b
    (K := closure O) (C := b ⁻¹' C \ O) (U := (b ⁻¹' K)ᶜ) isClosed_closure hOd
    (hC'.isCompact.diff hO)
    (fun x hx => ⟨(partialDiffeomorphOfChartSymm _ (restr_mem_maximalAtlas
        (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) (IsManifold.chart_mem_maximalAtlas x) hK'.isOpen_compl)).symm,
      ⟨mem_chart_source ℂ x, hK'.isOpen_compl.interior_eq.symm ▸
        fun h => hx.2 (hCO ⟨hx.1, h⟩)⟩, fun _ hy => interior_subset hy.2⟩)
    (fun x _ => ⟨(partialDiffeomorphOfChartSymm _
      (IsManifold.chart_mem_maximalAtlas (b x))).symm, mem_chart_source ℂ (b x)⟩)
  let W : I → S ≃ₜ X := fun s => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (b.bijective.comp (hMb s)))
    (b.continuous.comp (hM.comp (continuous_const.prodMk continuous_id)))
  have hW : ∀ s z, W s z = b (M s z) := fun _ _ => rfl
  refine ⟨fun s => b.symm.trans (W s), ?_, fun x => ?_, fun s x hx => ?_, fun e he x hx hxe => ?_⟩
  · exact b.continuous.comp
      (hM.comp (continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)))
  · simp [hW, hM0]
  · simp [hW, hMK s (b.symm x) (by simpa using hx)]
  · obtain ⟨Φ, hz, hΦ⟩ := hMd (b.symm x) <| by
      by_cases h : b.symm x ∈ O
      exacts [.inl (subset_closure h), .inr ⟨by simpa using hx, h⟩]
    have hval : W 1 (b.symm x) = Φ (b.symm x) := hΦ hz
    have hsrc : W 1 (b.symm x) ∈ Φ.target := hval ▸ Φ.map_source hz
    have hback : Φ.symm (W 1 (b.symm x)) = b.symm x := hval ▸ Φ.left_inv hz
    refine ⟨Φ.symm.trans (partialDiffeomorphOfChartSymm e (IsManifold.subset_maximalAtlas he)).symm,
      ⟨hsrc, ?_⟩, ?_⟩
    · show Φ.symm (W 1 (b.symm x)) ∈ e.source
      rwa [hback]
    · filter_upwards [Φ.open_target.mem_nhds hsrc] with y hy
      show e (Φ.symm y) = e (b.symm ((b.symm.trans (W 1)).symm y))
      congr 1
      apply (W 1).injective
      rw [show W 1 (Φ.symm y) = y from (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)]
      simp

/-- A smooth family of charts covering a closed surface is carried, near a closed set, to charts
of the given smooth structure by an isotopy that fixes a second closed set, if they are such charts
at the common points. -/
private theorem exists_isotopy_family_near {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [cX : ChartedSpace ℂ X] [mX : IsManifold 𝓘(ℝ, ℂ) ∞ X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : Port.IsSmoothFamily 𝒜)
    (hcov : ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) {C K : Set X} (hC : IsClosed C) (hK : IsClosed K)
    (hCK : ∀ x ∈ C ∩ K, ∃ e ∈ 𝒜, x ∈ e.source ∧
      ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, x ∈ φ.source ∧ ∀ᶠ y in 𝓝 x, φ y = e y) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ s, ∀ x ∈ K, T s x = x) ∧
      ∀ e ∈ 𝒜, ∀ x ∈ C, x ∈ e.source →
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, T 1 x ∈ φ.source ∧
          ∀ᶠ y in 𝓝 (T 1 x), φ y = e ((T 1).symm y) := by
  choose χ hχ hxχ using hcov
  let cs : ChartedSpace ℂ X :=
    { atlas := 𝒜
      chartAt := χ
      mem_chart_source := hxχ
      chart_mem_atlas := hχ }
  have hm : @IsManifold ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs := by
    refine @isManifold_of_contDiffOn ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs ?_
    intro e e' he he' z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    have hz1 : z ∈ e.target := hz.1
    have hreg := h𝒜 e' he' _ hz.2 e he (e.map_target hz1)
    simp only [OpenPartialHomeomorph.symm_symm] at hreg
    rw [e.right_inv hz1] at hreg
    exact hreg.contDiffAt.contDiffWithinAt
  exact @exists_isotopy_charts_near X _ _ _ cs hm X _ _ cX mX (Homeomorph.refl X) C K hC hK hCK

/-- **Disjoint circles are smoothed by an isotopy that fixes a closed set.**  The closed set `K`
may meet the circles in finitely many points, if the circles are smooth there already.  Nothing
moves near these points. -/
theorem exists_isotopy_smooth_circles_rel {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [cX : ChartedSpace ℂ X] [mX : IsManifold 𝓘(ℝ, ℂ) ∞ X] {ι : Type*} [Finite ι]
    {a : ι → Circle → X} (ha : ∀ i, IsEmbedding (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {K P : Set X}
    (hK : IsClosed K) (hP : P.Finite) (hKP : K ∩ (⋃ i, range (a i)) ⊆ P)
    (hsm : ∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, p ∈ φ.source ∧
      ∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0) :
    ∃ (T : I → X ≃ₜ X) (c : ι → Circle → X), Continuous (fun p : I × X => T p.1 p.2) ∧
      (∀ x, T 0 x = x) ∧ (∀ s, ∀ x ∈ K, T s x = x) ∧ (∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ s, T s y = y) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      ∀ i, range (c i) = T 1 '' range (a i) := by
  set A : Set X := ⋃ i, range (a i) with hA
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (ha i).continuous).isClosed
  obtain ⟨𝒜, h𝒜, hcov, hver, hline⟩ := exists_smoothFamily_rel ha hd (hP.inter_of_left A)
    inter_subset_right fun p hp => hsm p hp.1
  -- near the points of `P` the charts are smooth already
  set V : Set X := {x | x ∈ A → ∃ e ∈ 𝒜, x ∈ e.source ∧
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, x ∈ φ.source ∧ ∀ᶠ y in 𝓝 x, φ y = e y}
  have hPV : P ⊆ interior V := fun p hp => mem_interior_iff_mem_nhds.2 <| by
    by_cases hpA : p ∈ A
    · obtain ⟨χ, hχ, hpχ, φ, hφ⟩ := hver p ⟨hp, hpA⟩
      filter_upwards [χ.open_source.mem_nhds hpχ] with x hx _
      exact ⟨χ, hχ, hx, φ, (hφ x hx).1, eventually_of_mem (χ.open_source.mem_nhds hx)
        fun y hy => (hφ y hy).2⟩
    · filter_upwards [hAc.isOpen_compl.mem_nhds hpA] with x hx h
      exact absurd h hx
  obtain ⟨v, hv, hPv, hvV⟩ := normal_exists_closure_subset hP.isClosed isOpen_interior hPV
  obtain ⟨T, hT, hT0, hTK, hTd⟩ := exists_isotopy_family_near h𝒜 hcov hAc
    (hK.union (isClosed_closure (s := v))) fun x hx => by
      rcases hx.2 with h | h
      exacts [interior_subset (hPV (hKP ⟨h, hx.1⟩)) hx.1, interior_subset (hvV h) hx.1]
  have haxis : ∀ i z, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      T 1 (a i z) ∈ φ.source ∧ ∀ᶠ w in 𝓝 z, (φ (T 1 (a i w))).im = 0 := fun i z => by
    have hq : a i z ∈ A := mem_iUnion.2 ⟨i, mem_range_self z⟩
    obtain ⟨e, he, hqe, haxis⟩ := hline _ hq
    obtain ⟨φ, hφ, hφe⟩ := hTd e he _ hq hqe
    have hev : ∀ᶠ w in 𝓝 z, φ (T 1 (a i w)) = e (a i w) := by
      filter_upwards [((T 1).continuous.comp (ha i).continuous).continuousAt.eventually hφe]
        with w hw
      simpa using hw
    rcases haxis with h | h
    · refine ⟨φ, hφ, ?_⟩
      filter_upwards [hev, (ha i).continuous.continuousAt.eventually h] with w hw hw'
      rw [hw]
      exact hw'.1 (mem_iUnion.2 ⟨i, mem_range_self w⟩)
    · let L : ℂ ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero)
      refine ⟨φ.trans L.toDiffeomorph.toPartialDiffeomorph, ⟨hφ, mem_univ _⟩, ?_⟩
      filter_upwards [hev, (ha i).continuous.continuousAt.eventually h] with w hw hw'
      show (Complex.I • φ (T 1 (a i w))).im = 0
      rw [hw, smul_eq_mul, Complex.I_mul_im]
      exact hw'.1 (mem_iUnion.2 ⟨i, mem_range_self w⟩)
  choose c hc hcr hc1 using fun i =>
    Surface.exists_isSmoothEmbedding_range_eq ((T 1).isEmbedding.comp (ha i)) (haxis i)
  exact ⟨T, c, hT, hT0, fun s x hx => hTK s x (.inl hx), fun p hp => eventually_of_mem
    (hv.mem_nhds (hPv hp)) fun y hy s => hTK s y (.inr (subset_closure hy)), hc,
    fun i => (hcr i).trans (range_comp _ _)⟩

end FurtherProofs.ContactClass
