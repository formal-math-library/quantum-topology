/-
Boxes of the arcs of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcJoin
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcTube
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.LevelThick
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Places
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Squeeze
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ThickCoupons

/-!
# Boxes of the arcs of a framed graph

An arc of a framed graph in standard position is the middle line of a box, which continues the boxes
of the coupons at its attached ends.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.IsArcBox`: boxes of an arc.
* `FurtherTheory.GraphHQFT.FramedGraph.IsThickNormal.exists_isArcBox`: they exist.
-/

open Set Filter Topology RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT (IsThickOn IsRegularAt exists_isRegularAt exists_isThickOn_congr)

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- Near an attached end the box of an arc is a part of that of the coupon. -/
theorem exists_joint_eq_subBox {n : ℕ} (i : Fin n) (e top : Bool) : ∃ a b c d : ℝ, 0 < b * d ∧
    ∀ p : ℝ × ℝ × ℝ, joint n i e top p.1 (p.2.1 - level e) p.2.2 = subBox a b c d p := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have h0 : 0 < 4 * (n : ℝ) - 1 := by linarith
  by_cases h : e = top
  · refine ⟨(4 * i + 2) / (4 * n - 1), -(1 / (4 * n - 1)), level top + 3 * level e, -3,
      by rw [neg_mul_neg]; positivity, fun p => ?_⟩
    rw [joint, if_pos h]
    exact Prod.ext (by simp only [portPlace, subBox]; ring)
      (Prod.ext (by simp only [subBox]; ring) rfl)
  · refine ⟨(4 * i + 1) / (4 * n - 1), 1 / (4 * n - 1), level top - 3 * level e, 3,
      by positivity, fun p => ?_⟩
    rw [joint, if_neg h]
    exact Prod.ext (by simp only [portPlace, subBox]; ring)
      (Prod.ext (by simp only [subBox]; ring) rfl)

theorem spine_subset_box {A : Set Bool} : spine A ⊆ box := by
  rintro p (⟨h1, h2, h3⟩ | hp)
  · rw [mem_singleton_iff] at h1 h3
    exact ⟨by rw [h1]; norm_num, h2, by rw [h3]; norm_num⟩
  · obtain ⟨e, -, h1, h2, h3⟩ := mem_iUnion₂.1 hp
    exact ⟨h1, (mem_singleton_iff.1 h2) ▸ RibbonGraph.level_mem e, h3⟩

/-- The derivative of a box along its third coordinate. -/
theorem chartCoords_mfderiv_line {T : ℝ × ℝ × ℝ → W.W} {S : Set (ℝ × ℝ × ℝ)} {t : ℝ}
    (hS : ∀ z, (1 / 2, t, z) ∈ S)
    (hT : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T S (1 / 2, t, 0)) :
    chartCoords (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => T (1 / 2, t, z)) 0 (1 : ℝ)) =
      chartCoords (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T S (1 / 2, t, 0) (0, 0, 1)) := by
  have hc : HasDerivAt (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => T (1 / 2, t, z)) 0 :=
    mdifferentiableWithinAt_univ.1 (MDifferentiableWithinAt.comp (g := T) (0 : ℝ) hT
      hc.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt fun z _ => hS z)
  exact (mfderivWithin_apply_curve uniqueDiffOn_univ (mem_univ 0) hT hc (fun z _ => hS z)
    (fun _ _ => rfl) h1.hasMFDerivAt.hasMFDerivWithinAt).symm

namespace FramedGraph

/-- The ends of an arc that are on no coupon. -/
def freeEnds (legs : κ → Bool → List (ι × Bool)) (r : ι) : Set Bool :=
  {e | ∀ c top, (r, e) ∉ legs c top}

/-- The map `T` is a **box of the arc** `r`: it embeds the middle line and the squares at the
attached ends, continues the boxes of the coupons there, and its third coordinate runs along the
framing. -/
structure IsArcBox (Ω : FramedGraph W ι κ) (F : κ → ℝ × ℝ × ℝ → W.W)
    (legs : κ → Bool → List (ι × Bool)) (r : ι) (T : ℝ × ℝ × ℝ → W.W) : Prop where
  exists_isThickOn : ∀ p ∈ spine (freeEnds legs r)ᶜ, ∃ U ∈ 𝓝 p, IsThickOn W (freeEnds legs r) T U
  apply_line : ∀ t ∈ Icc (0 : ℝ) 1, T (1 / 2, t, 0) = Ω.arc r (1 - t)
  framing : ∀ t ∈ Icc (0 : ℝ) 1, chartCoords (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
    (fun z : ℝ => T (1 / 2, t, z)) 0 (1 : ℝ)) = chartCoords (Ω.framing (Ω.arc r (1 - t)))
  eq_coupon : ∀ c top (i : Fin (legs c top).length) (e : Bool), (legs c top).get i = (r, e) →
    ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, |p.2.1 - level e| < δ →
      T p = F c (joint (legs c top).length i e top p.1 (p.2.1 - level e) p.2.2)

variable {Ω : FramedGraph W ι κ} {F : κ → ℝ × ℝ × ℝ → W.W} {legs : κ → Bool → List (ι × Bool)}

/-- The framing at equal points. -/
theorem chartCoords_framing_congr {x y : W.W} (h : x = y) :
    chartCoords (Ω.framing x) = chartCoords (Ω.framing y) := by
  subst h
  rfl

/-- In a part of the box of a coupon the third coordinate runs along the framing. -/
theorem HasBoxes.framing_subBox (h : Ω.HasBoxes F) (c : κ) (a b c' d : ℝ) (p : ℝ × ℝ × ℝ) :
    chartCoords (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F c ∘ subBox a b c' d) p (0, 0, 1)) =
      chartCoords (Ω.framing (F c (subBox a b c' d p))) := by
  have h1 := ((h.contMDiff c).mdifferentiable (by simp) (subBox a b c' d p)).hasMFDerivAt.comp p
    (hasFDerivAt_subBox a b c' d p).hasMFDerivAt
  rw [h1.mfderiv]
  refine Eq.trans ?_ (h.spaceVelocity_framing c (subBox a b c' d p))
  exact congrArg (fun v => chartCoords (spaceVelocity (F c) (subBox a b c' d p) v))
    (Prod.ext (mul_zero b) (Prod.ext (mul_zero d) rfl))

/-- An attached end is a point of the coupon. -/
theorem IsNormal.exists_arc_eq (h : Ω.IsNormal F legs) {r : ι} {e : Bool} {c : κ} {top : Bool}
    {i : Fin (legs c top).length} (hi : (legs c top).get i = (r, e)) :
    (portPlace (legs c top).length i (1 / 2), level top) ∈ couponSquare ∧
      Ω.arc r (1 - level e) =
        Ω.coupon c (portPlace (legs c top).length i (1 / 2), level top) := by
  have h1 := (h.arc_eq c top i).self_of_nhds (by
    rw [add_zero]
    exact RibbonGraph.level_mem _)
  have h2 : joint (legs c top).length i e top (1 / 2) 0 0 =
      (portPlace (legs c top).length i (1 / 2), level top, 0) := by
    unfold joint
    split_ifs <;> norm_num
  have h3 : (portPlace (legs c top).length i (1 / 2), level top) ∈ couponSquare :=
    ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo i), RibbonGraph.level_mem top⟩
  rw [hi, add_zero, h2, h.hasBoxes.apply_zero c _ h3] at h1
  exact ⟨h3, h1⟩

/-- An end is attached at one place. -/
theorem IsNormal.eq_of_get_eq (h : Ω.IsNormal F legs) {r : ι} {e : Bool} {c c' : κ}
    {top top' : Bool} {i : Fin (legs c top).length} {i' : Fin (legs c' top').length}
    (hi : (legs c top).get i = (r, e)) (hi' : (legs c' top').get i' = (r, e)) :
    c = c' ∧ top = top' ∧ (i : ℕ) = i' := by
  obtain ⟨h1, h2⟩ := h.exists_arc_eq hi
  obtain ⟨h3, h4⟩ := h.exists_arc_eq hi'
  obtain ⟨rfl, h5⟩ := Ω.coupon_injective _ _ _ h1 _ h3 (h2.symm.trans h4)
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h5
  obtain rfl : top = top' := by cases top <;> cases top' <;> simp [level] at h6 ⊢
  exact ⟨rfl, rfl, congrArg Fin.val ((strictMono_portPlace _).injective h5)⟩

/-- The points of an arc on the boundary are its free ends. -/
theorem IsNormal.arc_mem_boundary_iff (h : Ω.IsNormal F legs) (r : ι) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Ω.arc r (1 - t) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      ∃ e ∈ freeEnds legs r, t = level e := by
  refine ⟨fun hb => ?_, fun ⟨e, he, ht⟩ => ht ▸ (h.transversal r e he).1⟩
  obtain ⟨e, rfl⟩ : ∃ e, t = level e := by
    rcases ((Ω.arc_mem_boundary_iff r _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 hb).1 with h | h
    exacts [⟨true, by simp only [level_true]; linarith⟩,
      ⟨false, by simp only [level_false]; linarith⟩]
  refine ⟨e, fun c top hm => ?_, rfl⟩
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  obtain ⟨h1, h2⟩ := h.exists_arc_eq hi
  exact Ω.coupon_notMem_boundary c _ h1 (h2 ▸ hb)

/-- The box of the arc `r` near its end `e`. -/
structure IsArcEnd (Ω : FramedGraph W ι κ) (F : κ → ℝ × ℝ × ℝ → W.W)
    (legs : κ → Bool → List (ι × Bool)) (r : ι) (e : Bool) (E : ℝ × ℝ × ℝ → W.W) : Prop where
  isBoxAlong : ∀ᶠ t in 𝓝[Ioo 0 1] level e, IsBoxAlong Ω.framing (fun t => Ω.arc r (1 - t)) E t
  exists_isThickOn : ∀ p ∈ spine (freeEnds legs r)ᶜ, p.2.1 = level e →
    ∃ U ∈ 𝓝 p, IsThickOn W (freeEnds legs r) E U
  apply_line : E (1 / 2, level e, 0) = Ω.arc r (1 - level e)
  framing : chartCoords (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ => E (1 / 2, level e, z)) 0
    (1 : ℝ)) = chartCoords (Ω.framing (Ω.arc r (1 - level e)))
  eq_coupon : ∀ c top (i : Fin (legs c top).length), (legs c top).get i = (r, e) →
    ∀ p : ℝ × ℝ × ℝ, E p = F c (joint (legs c top).length i e top p.1 (p.2.1 - level e) p.2.2)

/-- **The box at an attached end** is a part of that of the coupon. -/
theorem IsThickNormal.isArcEnd_joint (h : Ω.IsThickNormal F legs) {r : ι} {e : Bool} {c : κ}
    {top : Bool} {i : Fin (legs c top).length} (hi : (legs c top).get i = (r, e)) :
    Ω.IsArcEnd F legs r e fun p =>
      F c (joint (legs c top).length i e top p.1 (p.2.1 - level e) p.2.2) := by
  obtain ⟨η, hη, -, hr⟩ := exists_isRegularAt (h.isThick c)
  obtain ⟨a, b, c', d, hbd, hj⟩ := exists_joint_eq_subBox i e top
  have hs : ContDiff ℝ ∞ (subBox a b c' d) := by
    unfold subBox
    fun_prop
  have hreg : ∀ p : ℝ × ℝ × ℝ, p.2.1 = level e → p.1 ∈ Icc (0 : ℝ) 1 → p.2.2 ∈ Icc (-1 : ℝ) 1 →
      IsRegularAt (F c ∘ subBox a b c' d) p := fun p hp hp₁ hp₂ => by
    have hb := RibbonGraph.joint_mem i e top hp₁ hp₂
    have h0 := hj p
    rw [hp, sub_self] at h0
    rw [h0] at hb
    exact (hr _ ⟨⟨hb.1, trivial, hb.2.2⟩, ⟨by linarith [hb.2.1.1], by linarith [hb.2.1.2]⟩,
      fun h => h.elim, fun h => h.elim⟩).comp hs (by rwa [det_fderiv_subBox])
  have hG : (fun p : ℝ × ℝ × ℝ => F c (joint (legs c top).length i e top p.1 (p.2.1 - level e)
      p.2.2)) = F c ∘ subBox a b c' d := funext fun p => congrArg (F c) (hj p)
  have hl : ∀ᶠ t in 𝓝 (level e), t ∈ Icc (0 : ℝ) 1 →
      (F c ∘ subBox a b c' d) (1 / 2, t, 0) = Ω.arc r (1 - t) := by
    have h1 := ((continuous_sub_right (level e)).tendsto' _ _ (sub_self _)).eventually
      (h.arc_eq c top i)
    filter_upwards [h1] with t ht ht'
    rw [hi, add_sub_cancel] at ht
    exact (congrArg (F c) (hj (1 / 2, t, 0)).symm).trans (ht ht').symm
  have hl₀ := hl.self_of_nhds (RibbonGraph.level_mem e)
  rw [hG]
  refine ⟨?_, fun p hp hpe => ?_, hl₀, ?_, fun c₁ top₁ i₁ hi₁ p => ?_⟩
  · have h1 := eventually_line (eventually_isRegularAt (hreg (1 / 2, level e, 0) rfl
      (by norm_num) (by norm_num)))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hl.eventually_nhds,
      self_mem_nhdsWithin] with t h1 h2 ht
    have h3 : ∀ᶠ t in 𝓝 t, (F c ∘ subBox a b c' d) (1 / 2, t, 0) = Ω.arc r (1 - t) := by
      filter_upwards [h2, Ioo_mem_nhds ht.1 ht.2] with s hs hs'
      exact hs (Ioo_subset_Icc_self hs')
    exact ⟨h1, h3, h3.mono fun s hs => (h.hasBoxes.framing_subBox c a b c' d _).trans
      (chartCoords_framing_congr hs)⟩
  · exact (hreg p hpe (spine_subset_box hp).1 (spine_subset_box hp).2.2).exists_nhds_of_ne
      fun e' he' h1 => he' c top (by
        obtain rfl : e = e' := by
          have h2 := hpe.symm.trans h1
          cases e <;> cases e' <;> simp [level] at h2 ⊢
        exact hi ▸ List.get_mem _ _)
  · exact (chartCoords_mfderiv_line (fun _ => mem_univ _) ((hreg (1 / 2, level e, 0) rfl
      (by norm_num) (by norm_num)).1.contMDiffAt.mdifferentiableAt
        (by simp)).mdifferentiableWithinAt).trans (by
          rw [mfderivWithin_univ]
          exact (h.hasBoxes.framing_subBox c a b c' d _).trans (chartCoords_framing_congr hl₀))
  · obtain ⟨rfl, rfl, h1⟩ := h.eq_of_get_eq hi hi₁
    obtain rfl : i = i₁ := Fin.ext h1
    exact congrArg (F c) (hj p).symm

/-- **A tube around the arc** is a box along it and a box at its free ends. -/
theorem IsNormal.exists_tube (h : Ω.IsNormal F legs) (r : ι) : ∃ T : ℝ × ℝ × ℝ → W.W,
    (∀ t ∈ Ioo (0 : ℝ) 1, IsBoxAlong Ω.framing (fun t => Ω.arc r (1 - t)) T t) ∧
      ∀ e ∈ freeEnds legs r, Ω.IsArcEnd F legs r e T := by
  have hb : ∀ e, Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W → e ∈ freeEnds legs r :=
    fun e he => by
      obtain ⟨e', he', h1⟩ := (h.arc_mem_boundary_iff r (RibbonGraph.level_mem e)).1 he
      obtain rfl : e = e' := by cases e <;> cases e' <;> simp [level] at h1 ⊢
      exact he'
  obtain ⟨T, hT, hl, hTb, hf⟩ := Ω.exists_tube h.isTangentField r fun e he =>
    (h.transversal r e (hb e he)).2
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ within univ :=
    fun t ht z => ⟨fun _ => ht.1, fun _ => ht.2⟩
  have hn : ∀ t ∈ Ioo (0 : ℝ) 1, within univ ∈ 𝓝 ((1 / 2, t, 0) : ℝ × ℝ × ℝ) := fun t ht =>
    mem_interior_iff_mem_nhds.1 (mem_interior_within (hw t (Ioo_subset_Icc_self ht) 0) fun
      | false, _ => ht.1.ne'
      | true, _ => ht.2.ne)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, chartCoords (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T
      (within univ) (1 / 2, t, 0) (0, 0, 1)) = chartCoords (Ω.framing (Ω.arc r (1 - t))) :=
    fun t ht => (congrArg chartCoords (hf t ht).2).trans (chartCoords_framing_congr (hl t ht))
  have hA : ∀ t ∈ Ioo (0 : ℝ) 1, IsBoxAlong Ω.framing (fun t => Ω.arc r (1 - t)) T t := by
    intro t ht
    have ho := (hf t (Ioo_subset_Icc_self ht)).1
    rw [mfderivWithin_of_mem_nhds (hn t ht)] at ho
    have ho' := isPositiveFrame_iff_preservesAt.1 (by
      convert ho using 2 with i
      fin_cases i <;> rfl)
    refine ⟨⟨ho'.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint ?_, ho'⟩, ?_, ?_⟩
    · filter_upwards [eventually_mem_nhds_iff.2 (hn t ht)] with q hq
      exact (hT q (mem_of_mem_nhds hq)).contMDiffAt hq
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hl s (Ioo_subset_Icc_self hs)
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [← hz s (Ioo_subset_Icc_self hs), mfderivWithin_of_mem_nhds (hn s hs)]
  refine ⟨T, hA, fun e he => ⟨?_, fun p hp hpe => ?_, hl _ (RibbonGraph.level_mem e), ?_,
    fun c top i hi => (he c top (hi ▸ List.get_mem _ _)).elim⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using hA t ht
  · obtain rfl : p = (1 / 2, level e, 0) := by
      rcases hp with ⟨h1, -, h3⟩ | hp
      · exact Prod.ext h1 (Prod.ext hpe h3)
      · obtain ⟨e', he', -, h2, -⟩ := mem_iUnion₂.1 hp
        have h3 := hpe.symm.trans h2
        obtain rfl : e = e' := by cases e <;> cases e' <;> simp [level] at h3 ⊢
        exact (he' he).elim
    refine exists_isThickOn_of_isPositiveFrame (hw _ (RibbonGraph.level_mem e) 0) (fun e' he' => ?_)
      hT (fun q hq => (hTb q hq).trans (h.arc_mem_boundary_iff r ⟨hq.1 trivial, hq.2 trivial⟩))
        (hf _ (RibbonGraph.level_mem e)).1
    obtain rfl : e = e' := by cases e <;> cases e' <;> simp [level] at he' ⊢
    exact he
  · exact (chartCoords_mfderiv_line (hw _ (RibbonGraph.level_mem e))
      ((hT _ (hw _ (RibbonGraph.level_mem e) 0)).mdifferentiableWithinAt (by simp))).trans
        (hz _ (RibbonGraph.level_mem e))

/-- **Every arc has a box.** -/
theorem IsThickNormal.exists_isArcBox (h : Ω.IsThickNormal F legs) (r : ι) :
    ∃ T, Ω.IsArcBox F legs r T := by
  obtain ⟨T₀, hT₀, hT₀f⟩ := h.exists_tube r
  have hE : ∀ e, ∃ E, Ω.IsArcEnd F legs r e E := fun e => by
    by_cases he : e ∈ freeEnds legs r
    · exact ⟨T₀, hT₀f e he⟩
    · obtain ⟨c, he⟩ := not_forall.1 he
      obtain ⟨top, he⟩ := not_forall.1 he
      obtain ⟨i, hi⟩ := List.get_of_mem (not_not.1 he)
      exact ⟨_, h.isArcEnd_joint hi⟩
  choose E hE using hE
  obtain ⟨T, ⟨δ, hδ, hTE⟩, hT⟩ := exists_join_ends hT₀ fun e => (hE e).isBoxAlong
  have hlevel : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ ∃ e, t = level e := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · exact .inr ⟨false, h0.symm⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact .inr ⟨true, h1⟩
    · exact .inl ⟨h0, h1⟩
  have hnear : ∀ (e) (p : ℝ × ℝ × ℝ), p.2.1 = level e → T =ᶠ[𝓝 p] E e := fun e p hp => by
    refine eventually_of_height ?_
    filter_upwards [Metric.ball_mem_nhds p.2.1 hδ] with t ht q hq
    exact hTE e q (by rw [hq, ← hp]; exact ht)
  refine ⟨T, fun p hp => ?_, fun t ht => ?_, fun t ht => ?_, fun c top i e hi =>
    ⟨δ, hδ, fun p hp => (hTE e p hp).trans ((hE e).eq_coupon c top i hi p)⟩⟩
  · have hp₁ := (spine_subset_box hp).2.1
    rcases hlevel _ hp₁ with ht | ⟨e, he⟩
    · have h1 : p = (1 / 2, p.2.1, 0) := by
        rcases hp with ⟨h1, -, h3⟩ | hp
        · exact Prod.ext h1 (Prod.ext rfl h3)
        · obtain ⟨e, -, -, h2, -⟩ := mem_iUnion₂.1 hp
          rw [mem_singleton_iff.1 h2] at ht
          cases e
          exacts [(lt_irrefl _ ht.1).elim, (lt_irrefl _ ht.2).elim]
      rw [h1]
      exact (hT _ ht).isRegularAt.exists_nhds ht
    · exact exists_isThickOn_congr ((hE e).exists_isThickOn p hp he) hp₁ (hnear e p he)
        fun _ _ => Iff.rfl
  · rcases hlevel t ht with ht | ⟨e, rfl⟩
    · exact (hT t ht).apply_line.self_of_nhds
    · exact (hnear e (1 / 2, level e, 0) rfl).self_of_nhds.trans (hE e).apply_line
  · rcases hlevel t ht with ht | ⟨e, rfl⟩
    · refine (chartCoords_mfderiv_line (fun _ => mem_univ _) ((hT t
        ht).isRegularAt.1.contMDiffAt.mdifferentiableAt
          (by simp)).mdifferentiableWithinAt).trans ?_
      rw [mfderivWithin_univ]
      exact (hT t ht).framing.self_of_nhds
    · rw [← (hE e).framing, show (fun z : ℝ => T (1 / 2, level e, z)) =
        fun z => E e (1 / 2, level e, z) from funext fun z => hTE e _ (by simpa using hδ)]
      rfl

end FramedGraph

end FurtherTheory.GraphHQFT
