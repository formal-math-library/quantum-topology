/-
The arcs of a code of a bordered diagram in a surface glued from it.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Carried
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Pieces

/-!
# The arcs of a piece in the glued surface

An arc of a code, pushed out of the disc about the puncture and carried into a surface whose
curves restrict to those of the diagram outside the disc, runs on the curves off the crossings.
From a crossing it starts on the edge of its end, and towards the puncture it reaches the half
point of the ray of its end.

## Main results

* `FloerTheory.BorderedUniqueness.flipDart_eq_of_meets`: ends joined off the crossings form an edge.
* `FloerTheory.BorderedUniqueness.exists_pieceShift`: the shift at each crossing of a piece.
* `FloerTheory.BorderedUniqueness.exists_pieceArc`: the arcs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The point of a ray inside the radius `1/2` is pushed to that radius. -/
theorem radialPush_rayPoint {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (q : Fin (4 * k)) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    radialPush H (rayPoint H q s) = rayPoint H q (1 / 2) := by
  obtain ⟨hsrc, -, hval, -⟩ := rayPoint_spec H q (r := s) ⟨hs.1, by linarith [hs.2]⟩
  rw [radialPush, if_pos hsrc, hval, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hs.1.le, max_eq_right (by
      rw [le_div_iff₀ (by linarith [hs.1])]; linarith [hs.2]), rayPoint]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp [hs.1.ne']

/-- Two different ends whose edges meet one connected set of curves off the crossings are the
ends of one edge. -/
theorem flipDart_eq_of_meets {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {g : ℕ} {P : Cells.CurvePair S g} {A : Set S} (hA : IsPreconnected A)
    (hsub : A ⊆ (P.union false ∪ P.union true) \ P.crossings) {e e' : P.Dart}
    (h : (A ∩ P.edgePath e '' Ioo 0 1).Nonempty) (h' : (A ∩ P.edgePath e' '' Ioo 0 1).Nonempty)
    (hne : e ≠ e') : P.flipDart e = e' := by
  obtain ⟨y, hy, t, ht, rfl⟩ := h
  obtain ⟨u, hu, hue⟩ := CodeCells.subset_edge_of_isPreconnected P hA hsub e' h' hy
  rcases P.eq_or_eq_flipDart_of_edgePath_eq ht hu hue.symm with ⟨h1, -⟩ | ⟨h1, -⟩
  exacts [absurd h1.symm hne, h1.symm]

variable {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPairAt H γ)
  (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s)) {m : ℕ} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge low up P
    pt c w)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {g : ℕ}
  {Q : Cells.CurvePair Y g} (e : OpenPartialHomeomorph H.Surface Y)
  (hsrc : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ e.source)
  (hL : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ Q.union false ↔ x ∈ H.alphaSet))
  (hU : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ Q.union true ↔ x ∈ H.betaSet))
include hγ hZ h hsrc hL hU

omit hsrc hL hU in
/-- A crossing other than the extra point is on both families, off the end chart. -/
theorem crossing_spec {p : Fin m} (hp : p ≠ p₀) :
    pt p ∈ H.alphaSet ∩ H.betaSet ∧ pt p ∉ H.endChart.source := by
  obtain ⟨hinj, hp₀, -, hr⟩ := h.1
  have hm : pt p ∈ H.alphaSet ∩ H.betaSet := by
    rcases (hr (pt p)).1 ⟨p, rfl⟩ with e | e
    · exact absurd (hinj (e.trans hp₀.symm)) hp
    · rwa [(curves_eq hγ hZ h).1, (curves_eq hγ hZ h).2] at e
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm.2
  exact ⟨hm, disjoint_left.1 (H.circle_spec.1 j).2 hj⟩

/-- **The shift at a crossing of a piece**: the half axes of its chart go to the edges, and its
quarters to the quarters, shifted alike. -/
theorem exists_pieceShift (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    (he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) {p : Fin m} (hp : p ≠ p₀)
    (x : Q.Crossing) (hx : (x : Y) = e (pt p)) :
    ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧
      (∀ j : ZMod 4, ∀ᶠ v in 𝓝 (pt p), ∀ r ∈ Ioo (0 : ℝ) 1,
        v = ((c p).symm (r * Complex.I ^ j.val) : H.Surface) →
          e v ∈ Q.edgePath (x, j + t) '' Ioo 0 1) ∧
      ∀ j, ∃ v ∈ cornerSet (c p) j,
        v ∉ H.endChart.symm '' ball 0 (1 / 2) ∧ e v ∈ Q.quarter (x, j + t) := by
  obtain ⟨hA, hB⟩ := curves_eq hγ hZ h
  have hO : IsOpen (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (by
        rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num)))).isClosed.isOpen_compl
  have hout : ∀ v ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ,
      v ∉ H.endChart.symm '' ball 0 (1 / 2) := fun v hv hm =>
    hv (image_mono ball_subset_closedBall hm)
  obtain ⟨t, ht, hev, hq⟩ := exists_carried e he he' hO (fun v hv => hsrc v (hout v hv))
    (fun v hv => hL v (hout v hv)) (fun v hv => hU v (hout v hv))
    (notMem_disc H (crossing_spec hγ hZ h hp).2 (closedBall_subset_ball (by norm_num)))
    (CodeDomain.isCrossingChart h hA hB hp) (localSign_chart_eq_one hγ hZ h p) x hx
  refine ⟨t, ht, hev, fun j => ?_⟩
  obtain ⟨z, hz, hzO, hzq⟩ := hq j
  exact ⟨_, ⟨z, hz, rfl⟩, hout _ hzO, hzq⟩

variable {x : ∀ p, p ≠ p₀ → Q.Crossing} {t : ∀ p, p ≠ p₀ → ZMod 4}
  (hev : ∀ p (hp : p ≠ p₀) (j : ZMod 4), ∀ᶠ v in 𝓝 (pt p), ∀ r ∈ Ioo (0 : ℝ) 1,
    v = ((c p).symm (r * Complex.I ^ j.val) : H.Surface) →
      e v ∈ Q.edgePath (x p hp, j + t p hp) '' Ioo 0 1)
include hev

/-- **An arc of a piece**: it runs on the curves off the crossings from the edge of its end to
that of its other end, or to the half point of a ray if that end is at the puncture. -/
theorem exists_pieceArc {d : Fin m × ZMod 4} (hd : d.1 ≠ p₀) :
    ∃ A : Set Y, IsPreconnected A ∧ A ⊆ (Q.union false ∪ Q.union true) \ Q.crossings ∧
      (A ∩ Q.edgePath (x d.1 hd, d.2 + t d.1 hd) '' Ioo 0 1).Nonempty ∧
      (∀ hd' : (edge d).1 ≠ p₀,
        (A ∩ Q.edgePath (x _ hd', (edge d).2 + t _ hd') '' Ioo 0 1).Nonempty) ∧
      ((edge d).1 = p₀ → e (rayPoint H (endRay (edge d).2) (1 / 2)) ∈ A) := by
  obtain ⟨hA, hB⟩ := curves_eq hγ hZ h
  obtain ⟨-, -, F, hF, hF0, hF1, hin, ⟨ε₀, hε₀, hstart⟩, ⟨ε₁, hε₁, hend⟩, -⟩ := h.2.2.2.2.2.1 d
  obtain ⟨hinj, hp₀, -, hr⟩ := h.1
  have hpu : pt p₀ = H.puncture := hp₀.trans (hγ 0).2.2.1
  set G : ℝ → H.Surface := fun s => F s 0
  have hG : ContinuousOn G (Icc 0 1) :=
    hF.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs =>
      ⟨hs, left_mem_Icc.2 zero_le_one⟩
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, G s ≠ H.puncture := fun s hs e' =>
    (hin s hs).2 ⟨p₀, hpu.trans e'.symm⟩
  have hout : ∀ s ∈ Ioo (0 : ℝ) 1, radialPush H (G s) ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun s hs => radialPush_notMem H _ (hne s hs)
  set K : ℝ → Y := fun s => e (radialPush H (G s))
  have hK : ContinuousOn K (Ioo 0 1) := e.continuousOn.comp
    ((continuousOn_radialPush H).comp (hG.mono Ioo_subset_Icc_self) hne)
    fun s hs => hsrc _ (hout s hs)
  have hsub : K '' Ioo 0 1 ⊆ (Q.union false ∪ Q.union true) \ Q.crossings := by
    rintro _ ⟨s, hs, rfl⟩
    have hcur := (hin s hs).1
    rw [hA, hB] at hcur
    refine ⟨?_, fun hcr => ?_⟩
    · by_cases hS : G s ∈ H.endChart.source
      · set z := H.endChart (G s)
        have hzb : z ∈ ball (0 : ℂ) 1 := H.endChart_spec.2.2.1 ▸ H.endChart.map_source hS
        have hz0 : z ≠ 0 := chart_ne_zero H hS (hne s hs)
        have hb := push_mem_ball H hS (hne s hs)
        have hc0 : (0 : ℝ) < max 1 (1 / (2 * ‖z‖)) := zero_lt_one.trans_le (le_max_left _ _)
        have hp : radialPush H (G s) =
            H.endChart.symm (((max 1 (1 / (2 * ‖z‖)) : ℝ) : ℂ) * z) := if_pos hS
        refine hcur.imp (fun ha => ?_) fun hb' => ?_
        · refine (hL _ (hout s hs)).2 ?_
          rwa [hp, alphaSet_radial H z hzb hz0 _ hc0 hb, H.endChart.left_inv hS]
        · refine (hU _ (hout s hs)).2 ?_
          rwa [hp, betaSet_radial H z hzb hz0 _ hc0 hb, H.endChart.left_inv hS]
      · rw [show K s = e (G s) from congrArg e (if_neg hS)]
        have hd' := notMem_disc H hS (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
        exact hcur.imp (hL _ hd').2 (hU _ hd').2
    · have h1 := (hL _ (hout s hs)).1 hcr.1
      have h2 := (hU _ (hout s hs)).1 hcr.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      have hnS := disjoint_left.1 (H.circle_spec.1 i).2 hi
      by_cases hS : G s ∈ H.endChart.source
      · refine hnS ?_
        rw [radialPush, if_pos hS]
        exact H.endChart.map_target (H.endChart_spec.2.2.1 ▸ push_mem_ball H hS (hne s hs))
      · rw [radialPush, if_neg hS] at h1 h2
        exact (hin s hs).2 ((hr _).2 (.inr (by rw [hA, hB]; exact ⟨h1, h2⟩)))
  have hmeet : ∀ (a : Fin m × ZMod 4) (ha : a.1 ≠ p₀) (t₀ : ℝ) (l : Filter ℝ), l.NeBot →
      l ≤ 𝓝[Icc 0 1] t₀ → Ioo 0 1 ∈ l → t₀ ∈ Icc (0 : ℝ) 1 → G t₀ = pt a.1 →
      (∀ᶠ s in l, ∃ r ∈ Ioo (0 : ℝ) 1, G s = ((c a.1).symm (r * Complex.I ^ a.2.val) : H.Surface)) →
      (K '' Ioo 0 1 ∩ Q.edgePath (x _ ha, a.2 + t _ ha) '' Ioo 0 1).Nonempty := by
    intro a ha t₀ l hl hle hio ht₀ hG0 hgerm
    have hlim : Tendsto G l (𝓝 (pt a.1)) := hG0 ▸ (hG t₀ ht₀).mono_left hle
    have hoff : ∀ᶠ v in 𝓝 (pt a.1), v ∉ H.endChart.symm '' closedBall 0 (1 / 2) :=
      ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (H.endChart.continuousOn_symm.mono (by
          rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num)))).isClosed.isOpen_compl.mem_nhds
        (notMem_disc H (crossing_spec hγ hZ h ha).2 (closedBall_subset_ball (by norm_num)))
    obtain ⟨s, ⟨⟨hmem, hd'⟩, r, hr', hrs⟩, hs⟩ :=
      ((((hlim.eventually ((hev a.1 ha a.2).and hoff))).and hgerm).and hio).exists
    refine ⟨K s, ⟨s, hs, rfl⟩, ?_⟩
    rw [show K s = e (G s) from congrArg e
      (radialPush_of_notMem H fun hm => hd' (image_mono ball_subset_closedBall hm))]
    exact hmem r hr' hrs
  refine ⟨K '' Ioo 0 1, isPreconnected_Ioo.image _ hK, hsub, ?_, fun hd' => ?_, fun hd' => ?_⟩
  · exact hmeet d hd 0 (𝓝[>] 0) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsGT one_pos) (left_mem_Icc.2 zero_le_one) hF0
      (eventually_of_mem (Ioo_mem_nhdsGT hε₀) hstart)
  · exact hmeet (edge d) hd' 1 (𝓝[<] 1) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsLT zero_lt_one) (right_mem_Icc.2 zero_le_one) hF1
      (eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) hend)
  · obtain ⟨ρ, hρ, hρ1, -, hray, -⟩ := exists_rays hγ hZ h
    have hlim : Tendsto G (𝓝[<] 1) (𝓝 H.puncture) := by
      have := (hG 1 (right_mem_Icc.2 zero_le_one)).mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 from
        nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      rwa [show G 1 = H.puncture from hF1.trans (hd' ▸ hpu)] at this
    set D : ℂ → H.Surface := fun z => ((c p₀).symm z : H.Surface)
    obtain ⟨-, hDi, hD0⟩ := CodeDomain.disc_spec h p₀
    have hsmall : D '' ball 0 ρ ∈ 𝓝 H.puncture := by
      have hop : IsOpen (D '' ball 0 ρ) := by
        rw [show D = fun z => Subtype.val ((c p₀).symm z) from rfl,
          ← image_image (g := Subtype.val)]
        exact isOpen_univ.isOpenMap_subtype_val _ ((c p₀).isOpen_image_symm_of_subset_target
          isOpen_ball ((h.2.2.1 p₀).1 ▸ ball_subset_ball hρ1))
      exact hop.mem_nhds ⟨0, mem_ball_self hρ, hD0.trans hpu⟩
    have hhalf : H.endChart.symm '' ball 0 (1 / 2) ∈ 𝓝 H.puncture :=
      (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball (by
        rw [H.endChart_spec.2.2.1]; exact ball_subset_ball (by norm_num))).mem_nhds
        (puncture_mem H (by norm_num))
    obtain ⟨s, ⟨⟨⟨z, hz, hzs⟩, hball⟩, r, hr', hrs⟩, hs⟩ :=
      ((((hlim.eventually (eventually_mem_set.2 (inter_mem hsmall hhalf))).and
        (eventually_of_mem (Ioo_mem_nhdsLT (by linarith : 1 - ε₁ < 1)) hend))).and
          (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    rw [hd'] at hrs
    have hmb : (r : ℂ) * Complex.I ^ (edge d).2.val ∈ ball (0 : ℂ) 1 :=
      CodeGluing.mul_I_pow_mem_ball hr' _
    have hzr : z = (r : ℂ) * Complex.I ^ (edge d).2.val :=
      hDi (ball_subset_ball hρ1 hz) hmb (hzs.trans hrs)
    have hrρ : r < ρ := by
      have := mem_ball_zero_iff.1 (hzr ▸ hz)
      simpa [abs_of_pos hr'.1] using this
    obtain ⟨s', hs', hpt⟩ := hray (edge d).2 r ⟨hr'.1, hrρ⟩
    have hGs : G s = rayPoint H (endRay (edge d).2) s' := hrs.trans hpt
    refine ⟨s, hs, congrArg e ?_⟩
    rw [hGs] at hball ⊢
    obtain ⟨v, hv, hve⟩ := hball
    have hn := congrArg (fun y => ‖H.endChart y‖) hve
    simp only [H.endChart.right_inv (mem_endChart_target H
      ((mem_ball_zero_iff.1 hv).trans (by norm_num : (1 / 2 : ℝ) < 1))),
      (rayPoint_spec H (endRay (edge d).2) hs').2.2.1, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hs'.1.le] at hn
    exact radialPush_rayPoint H _ ⟨hs'.1, hn ▸ (mem_ball_zero_iff.1 hv).le⟩

end FloerTheory.BorderedUniqueness

end
