/-
Collars of relative framed links, and narrowed arcs that leave the boundary inwards.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Lemmas.Skein.Relative.EndNormal.Update
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Collars of positive size

The conditions of a relative framed link along its centre lines and its ends hold on collars of
positive size as well, if the parts of the rectangles near the ends lie in the region and meet its
boundary in the ends only.  Bands that are narrowed away from their ends leave the boundary strictly
inwards if the given ones do.

## Main results

* `FurtherNotions.ArcFraming.exists_pos_isRelLinkParamOn`: collars of positive size.
* `FurtherNotions.ArcFraming.leavesInwards_narrowArc`: narrowed arcs.
-/

open Set Filter Topology Skein Skein.KRel FurtherNotions.TransverseEnds
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ArcFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- A parameter of the rectangle on the centre line or in a collar of size `δ` is within `δ` of a
point of the centre line or of an end. -/
theorem exists_mem_rectNear_dist_le {δ : ℝ} (hδ : 0 ≤ δ) {p : ℝ × ℝ} (hp : p ∈ rectNear δ 0) :
    ∃ p₀ ∈ rectNear 0 0, dist p p₀ ≤ δ := by
  obtain ⟨⟨h1, h2⟩, h | h | h⟩ := hp
  · exact ⟨p, ⟨⟨h1, h2⟩, Or.inl h⟩, by rwa [dist_self]⟩
  · refine ⟨(0, p.2), ⟨⟨left_mem_Icc.2 zero_le_one, h2⟩, Or.inr (Or.inl le_rfl)⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg h1.1]
    exact max_le h hδ
  · refine ⟨(1, p.2), ⟨⟨right_mem_Icc.2 zero_le_one, h2⟩, Or.inr (Or.inr (by norm_num))⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1.2)]
    exact max_le (by linarith) hδ

/-- **Collars of positive size.**  If the conditions of a relative framed link hold along the centre
lines and the ends of the bands, and the rectangles lie in the region near their ends and meet its
boundary there in the ends only, then the conditions hold on collars of positive size. -/
theorem exists_pos_isRelLinkParamOn [T2Space W] [IsManifold I ∞ W]
    (h : IsRelLinkParamOn I N ξ 0 0 b a) {η : ℝ} (hη : 0 < η)
    (hN : ∀ j, ∀ p ∈ bandRect, p.1 ∈ Ioo (0 : ℝ) 1 → p.1 < η ∨ 1 - η < p.1 →
      a j p ∈ N ∧ a j p ∉ regionBoundary I N) :
    ∃ δ > 0, IsRelLinkParamOn I N ξ δ 0 b a := by
  have hDu : UniqueDiffOn ℝ bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hDc : Convex ℝ bandRect := (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a j q.2)
      (univ ×ˢ bandRect) := fun j =>
    (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  -- immersion
  have hA1 : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.thickening ε
      (({0} : Set ℝ) ×ˢ rectNear 0 0) ∩ univ ×ˢ bandRect,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect x.2) := fun j =>
    exists_pos_forall_injective_mfderivWithin_slice_prod hDu (ha j)
      (isCompact_singleton.prod (isCompact_rectNear_zero 0)) (fun x hx => ⟨mem_univ _, hx.2.1⟩)
      fun x hx => h.injective_mfderivWithin j x.2 hx.2
  choose ε₁ hε₁ hA1 using hA1
  obtain ⟨ε₁', hε₁', hε₁le⟩ := NormalBand.exists_pos_forall_le ε₁ hε₁
  -- embedding
  have hlevel : ∀ x : ℝ × ℝ × ℝ, ∀ δ : ℝ, 0 ≤ δ → x.2 ∈ rectNear δ 0 →
      min |x.2.2| (min x.2.1 (1 - x.2.1)) ≤ δ := by
    intro x δ hδ hx
    rw [min_le_iff, min_le_iff]
    exact hx.2.imp hδ.trans' (Or.imp_right fun h => by linarith)
  have hlevel0 : ∀ x ∈ ({0} : Set ℝ) ×ˢ bandRect, min |x.2.2| (min x.2.1 (1 - x.2.1)) ≤ 0 →
      x.2 ∈ rectNear 0 0 := by
    intro x hx h
    rw [min_le_iff, min_le_iff] at h
    exact ⟨hx.2, h.imp_right (Or.imp_right fun h => by linarith)⟩
  obtain ⟨ε₂, hε₂, hA2⟩ := exists_pos_forall_eq_slice_prod hDu hDc ha
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)) (fun x hx => ⟨mem_univ _, hx.2⟩)
    (h := fun x : ℝ × ℝ × ℝ => min |x.2.2| (min x.2.1 (1 - x.2.1))) (by fun_prop)
    (fun i j x hx y hy hx0 hy0 hxy heq => by
      obtain ⟨hij, hp⟩ := h.arc_injective i j x.2 (hlevel0 x hx hx0) y.2 (hlevel0 y hy hy0) heq
      exact ⟨hij, Prod.ext hxy hp⟩)
    fun j x hx hx0 => h.injective_mfderivWithin j x.2 (hlevel0 x hx hx0)
  -- the closed bands
  have hA3 : ∀ p : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ ε →
      ∀ q ∈ bandRect, ∀ q₀ ∈ rectNear 0 0, dist q q₀ < ε → b p.1 (s, t) ≠ a p.2 q := fun p =>
    exists_pos_forall_strip_ne_rect (f := fun _ => b p.1) (g := fun _ => a p.2)
      ((h.contMDiff p.1).continuous.comp continuous_snd) (fun _ _ => h.periodic p.1)
      (ha p.2).continuousOn (isCompact_rectNear_zero 0) (rectNear_subset 0 0)
      fun _ _ s q hq => h.band_ne_arc p.1 p.2 s 0 (by simp) q hq
  choose ε₃ hε₃ hA3 using hA3
  obtain ⟨ε₃', hε₃', hε₃le⟩ := NormalBand.exists_pos_forall_le ε₃ hε₃
  -- the common size
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδη⟩ : ∃ δ > 0, δ < ε₁' ∧ δ ≤ ε₂ ∧ δ < ε₃' ∧ δ < η := by
    obtain ⟨δ, hδ, h1⟩ := exists_between (lt_min (lt_min hε₁' hε₂) (lt_min hε₃' hη))
    rw [lt_min_iff, lt_min_iff, lt_min_iff] at h1
    exact ⟨δ, hδ, h1.1.1, h1.1.2.le, h1.2.1, h1.2.2⟩
  refine ⟨δ, hδ, h.contMDiff, h.periodic, h.injective_mfderiv, h.band_injective, h.band_mem,
    h.contMDiffOn, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_, fun i j s t ht p hp => ?_,
    fun j p hp => ?_, h.ends, h.surjective⟩
  · obtain ⟨p₀, hp₀, hd⟩ := exists_mem_rectNear_dist_le hδ.le hp
    refine hA1 j (0, p) ⟨Metric.mem_thickening_iff.2 ⟨(0, p₀), ⟨rfl, hp₀⟩, ?_⟩, mem_univ _, hp.1⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hd.trans_lt (hδ1.trans_le (hε₁le j))
  · obtain ⟨hj, hp⟩ := hA2 j j' (0, p) ⟨rfl, hp.1⟩ (0, p') ⟨rfl, hp'.1⟩
      ((hlevel (0, p) δ hδ.le hp).trans hδ2) ((hlevel (0, p') δ hδ.le hp').trans hδ2) rfl heq
    exact ⟨hj, (Prod.mk.inj hp).2⟩
  · obtain ⟨p₀, hp₀, hd⟩ := exists_mem_rectNear_dist_le hδ.le hp
    exact hA3 (i, j) 0 h0 s t (ht.trans (hε₃ (i, j)).le) p hp.1 p₀ hp₀
      (hd.trans_lt (hδ3.trans_le (hε₃le (i, j))))
  · by_cases hp0 : p ∈ rectNear 0 0
    · exact h.arc_mem j p hp0
    · have h1 : 0 < p.1 := not_le.1 fun h' => hp0 ⟨hp.1, Or.inr (Or.inl h')⟩
      have h2 : p.1 < 1 := not_le.1 fun h' => hp0 ⟨hp.1, Or.inr (Or.inr (by linarith))⟩
      have h3 := hN j p hp.1 ⟨h1, h2⟩ ((hp.2.resolve_left fun h' => hp0 ⟨hp.1, Or.inl h'⟩).imp
        (fun h' => h'.trans_lt hδη) fun h' => by linarith)
      exact ⟨h3.1, iff_of_false h3.2 fun h' => h'.elim h1.ne' h2.ne⟩

/-- **Narrowed arcs.**  Rectangles that leave the boundary of the region strictly inwards do so too
when they are narrowed by a width that is largest at the two ends. -/
theorem leavesInwards_narrowArc (ha : LeavesInwards I N a)
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) bandRect) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1) (h0 : w 0 = 1) (h1 : w 1 = 1) :
    LeavesInwards I N (narrowArc (fun _ => w) a) := by
  intro j e t ht f hf
  -- the width as seen from the end
  obtain ⟨v, hv, hv01, hv0, hva⟩ : ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ s, v s ∈ Icc (0 : ℝ) 1) ∧
      v 0 = 1 ∧ ∀ s, endGerm (narrowArc (fun _ => w) a j) e (s, t) =
        endGerm (a j) e (s, v s * t) := by
    cases e
    · exact ⟨w, hw, hw01, h0, fun s => by
        rw [endGerm_false, endGerm_false, narrowArc_apply, mul_neg]⟩
    · exact ⟨fun s => w (1 - s), hw.comp (contDiff_const.sub contDiff_id), fun s => hw01 (1 - s),
        (congrArg w (sub_zero 1)).trans h1, fun s => rfl⟩
  simp only [hva, hv0, one_mul] at hf ⊢
  refine (ha j e t ht f hf).trans_eq ?_
  have hD : ((0, t) : ℝ × ℝ) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, ht⟩
  obtain ⟨F, hF⟩ : DifferentiableWithinAt ℝ (fun q => f (endGerm (a j) e q)) bandRect (0, t) := by
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (endGerm (a j) e) bandRect := by
      rw [endGerm_eq_comp_endFlip]
      exact (hs j).comp (contDiff_endFlip e).contMDiff.contMDiffOn fun q hq => endFlip_mem hq
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1
      (hf.contMDiffAt.comp_contMDiffWithinAt _ (h2 _ hD))).differentiableWithinAt (by simp)
  have hv' : HasDerivWithinAt (fun s => v s * t) 0 (Icc 0 1) 0 := by
    have h2 : deriv v 0 = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
      rw [hv0]
      exact (hv01 s).2)
    have h3 := ((hv.differentiable (by simp) 0).hasDerivAt.mul_const t).hasDerivWithinAt
      (s := Icc 0 1)
    rwa [h2, zero_mul] at h3
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)
  have h2 := hF.comp_hasDerivWithinAt (f := fun s : ℝ => (s, t)) 0
    ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).prodMk (hasDerivWithinAt_const _ _ t))
    fun s hs => ⟨hs, ht⟩
  have hmaps : MapsTo (fun s : ℝ => (s, v s * t)) (Icc 0 1) bandRect := fun s hs => by
    refine ⟨hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_nonneg (hv01 s).1]
    exact mul_le_one₀ (hv01 s).2 (abs_nonneg t) (abs_le.2 ht)
  have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s, v s * t)) 0
    (by rw [hv0, one_mul]; exact hF) ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).prodMk hv') hmaps
  exact (h2.derivWithin hu).trans (h3.derivWithin hu).symm

end FurtherNotions.ArcFraming
