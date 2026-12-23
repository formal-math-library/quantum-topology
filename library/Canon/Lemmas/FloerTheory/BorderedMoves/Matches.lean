/-
Matches of surfaces: their inverses and composites, and the curves that they carry.
-/
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Matches

On a short piece of each end a match runs along the end with the same number, by a radius that
depends continuously on the radius.  Hence matches compose and have inverses, and they carry the
curves of a diagram to curves of a smaller radius on the other surface, which cross.

## Main results

* `FloerTheory.BorderedMoves.SurfaceMatch.exists_endRadius`: the radii along the ends.
* `FloerTheory.BorderedMoves.SurfaceMatch.trans`, `FloerTheory.BorderedMoves.SurfaceMatch.symm`.
* `FloerTheory.BorderedMoves.SurfaceMatch.exists_alphaCurves`,
  `FloerTheory.BorderedMoves.SurfaceMatch.exists_betaCurves`: the carried curves.
* `FloerTheory.BorderedMoves.SurfaceMatch.exists_carried`: the carried diagram.
* `FloerTheory.BorderedMoves.AlphaCurves.crosses_of_range_eq`: crossing depends on the points only.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' H'' : AnalyticBorderedDiagram Z}

/-- The velocity of the image of a curve under a diffeomorphism, where the curve is smooth, is
the image of its velocity. -/
theorem velocity_diffeomorph_comp (φ : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface)
    {c : Circle → H.Surface} {s : Circle} (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) :
    velocity (φ ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (velocity c s) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 :=
    (ContMDiffAt.comp (g := c) (0 : ℝ) (by simpa using hc)
      (contMDiff_const.mul contMDiff_circleExp).contMDiffAt).mdifferentiableAt (by simp)
  rw [MOV.velocity_eq_mfderiv (c := φ ∘ c) ((φ.mdifferentiable (by simp) _).comp 0 hd),
    MOV.velocity_eq_mfderiv hd]
  have h := mfderiv_comp (f := fun θ : ℝ => c (s * Circle.exp θ)) (g := φ) 0
    (φ.mdifferentiable (by simp) _) hd
  rw [Circle.exp_zero, mul_one] at h
  exact congrArg (fun L => L (1 : ℝ)) h

namespace SurfaceMatch

/-- **The radii along the ends.**  On a short piece of each ray a match runs along the ray with
the same number, at a radius that depends continuously on the radius. -/
theorem exists_endRadius (e : SurfaceMatch H H') :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ g : Fin (4 * k) → ℝ → ℝ, ∀ q, g q 0 = 0 ∧
      ContinuousOn (g q) (Icc 0 δ) ∧ ∀ u ∈ Ioc 0 δ, g q u ∈ Ioo (0 : ℝ) 1 ∧
        e.map (chartPolar H u (H.angle q)) = chartPolar H' (g q u) (H'.angle q) := by
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  obtain ⟨hp', hp0', ht', -, -⟩ := H'.endChart_spec
  have hsymm0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  let g : Fin (4 * k) → ℝ → ℝ := fun q u => ‖H'.endChart (e.map (chartPolar H u (H.angle q)))‖
  obtain ⟨δ₀, hδ₀, hδsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 e.map_end)
  have h0 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
  have hle := min_le_left δ₀ 1
  have hle' := min_le_right δ₀ 1
  have hsame : ∀ q, ∀ u ∈ Ioc 0 (min δ₀ 1 / 2), g q u ∈ Ioo (0 : ℝ) 1 ∧
      e.map (chartPolar H u (H.angle q)) = chartPolar H' (g q u) (H'.angle q) := by
    intro q u hu
    obtain ⟨u', hu', he⟩ := hδsub ⟨hu.1, by linarith [hu.2]⟩ q
    have hg : g q u = u' := by
      show ‖H'.endChart (e.map _)‖ = u'
      rw [show e.map (chartPolar H u (H.angle q)) = _ from he, H'.endChart.right_inv (by
        rw [ht', mem_ball_zero_iff, norm_polar hu'.1.le]; exact hu'.2), norm_polar hu'.1.le]
    exact ⟨hg ▸ hu', hg ▸ he⟩
  refine ⟨min δ₀ 1 / 2, ⟨by linarith, by linarith⟩, g, fun q => ⟨?_, ?_, hsame q⟩⟩
  · simp [g, chartPolar, hsymm0, e.map_puncture, hp0']
  intro u hu
  refine (ContinuousAt.norm (ContinuousAt.comp (g := H'.endChart)
    (f := fun u : ℝ => e.map (chartPolar H u (H.angle q))) ?_ ?_)).continuousWithinAt
  · refine H'.endChart.continuousAt ?_
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa [chartPolar, hsymm0, e.map_puncture] using hp'
    · rw [(hsame q u ⟨hu0, hu.2⟩).2]
      exact H'.endChart.map_target (mem_endChart_target H'
        ((norm_polar (hsame q u ⟨hu0, hu.2⟩).1.1.le).trans_lt (hsame q u ⟨hu0, hu.2⟩).1.2))
  · refine e.map.continuous.continuousAt.comp (ContinuousAt.comp (g := H.endChart.symm)
      (f := fun u : ℝ => (u : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)) ?_ (by fun_prop))
    refine H.endChart.continuousAt_symm ?_
    rw [ht, mem_ball_zero_iff, norm_polar hu.1]
    linarith [hu.2]

/-- Matches compose. -/
def trans (e : SurfaceMatch H H') (f : SurfaceMatch H' H'') : SurfaceMatch H H'' where
  map := e.map.trans f.map
  positive x _ := by
    have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.map.trans f.map) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.map (e.map x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map x) :=
      mfderiv_comp x (f.map.mdifferentiable (by simp) _) (e.map.mdifferentiable (by simp) x)
    rw [hc]
    refine lt_of_lt_of_eq (mul_pos (f.positive (e.map x) trivial) (e.positive x trivial)) ?_
    exact (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm
  map_puncture := (congrArg f.map e.map_puncture).trans f.map_puncture
  map_end q := by
    obtain ⟨δ, hδ, g, hg⟩ := e.exists_endRadius
    obtain ⟨hg0, hgc, hgq⟩ := hg q
    have hg' : Tendsto (g q) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem (Ioo_mem_nhdsGT hδ.1)
        fun u hu => (hgq u (Ioo_subset_Ioc_self hu)).1.1⟩
      have h := (hgc 0 (left_mem_Icc.2 hδ.1.le)).tendsto
      rw [hg0] at h
      exact h.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hδ.1) Ioo_subset_Icc_self))
    filter_upwards [Ioo_mem_nhdsGT hδ.1, hg'.eventually (f.map_end q)] with u hu hu'
    obtain ⟨u'', hu'', he⟩ := hu'
    exact ⟨u'', hu'', (congrArg f.map (hgq u (Ioo_subset_Ioc_self hu)).2).trans he⟩

/-- The inverse of a match. -/
def symm (e : SurfaceMatch H H') : SurfaceMatch H' H where
  map := e.map.symm
  positive := MOV.isOrientationPreservingOn_symm e.positive
  map_puncture := e.map.injective ((e.map.apply_symm_apply _).trans e.map_puncture.symm)
  map_end q := by
    obtain ⟨δ, hδ, g, hg⟩ := e.exists_endRadius
    obtain ⟨hg0, hgc, hgq⟩ := hg q
    filter_upwards [Ioo_mem_nhdsGT (hgq δ (right_mem_Ioc.2 hδ.1)).1.1] with r hr
    obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hδ.1.le hgc
      (show r ∈ Icc (g q 0) (g q δ) from ⟨hg0.symm ▸ hr.1.le, hr.2.le⟩)
    have hu0 : 0 < u := hu.1.lt_of_ne fun h0 => hr.1.ne' (by rw [← hgu, ← h0, hg0])
    refine ⟨u, ⟨hu0, hu.2.trans_lt hδ.2⟩, e.map.injective ((e.map.apply_symm_apply _).trans ?_)⟩
    show chartPolar H' r (H'.angle q) = e.map (chartPolar H u (H.angle q))
    rw [(hgq u ⟨hu0, hu.2⟩).2, hgu]

variable {e : SurfaceMatch H H'} {f : SurfaceMatch H' H''}

/-- Composites of matches of α-circles match them. -/
theorem MatchesAlpha.trans (he : e.MatchesAlpha) (hf : f.MatchesAlpha) :
    (e.trans f).MatchesAlpha := by
  obtain ⟨σ, hσ⟩ := he
  obtain ⟨τ, hτ⟩ := hf
  refine ⟨σ.trans τ, fun i => ?_⟩
  show (f.map ∘ e.map) '' range (H.alpha i) = _
  rw [image_comp, hσ, hτ]
  rfl

/-- Composites of matches of β-circles match them. -/
theorem MatchesBeta.trans (he : e.MatchesBeta) (hf : f.MatchesBeta) :
    (e.trans f).MatchesBeta := by
  obtain ⟨σ, hσ⟩ := he
  obtain ⟨τ, hτ⟩ := hf
  refine ⟨σ.trans τ, fun j => ?_⟩
  show (f.map ∘ e.map) '' range (H.beta j) = _
  rw [image_comp, hσ, hτ]
  rfl

/-- Composites of matches of arcs match them. -/
theorem MatchesArcs.trans (he : e.MatchesArcs) (hf : f.MatchesArcs) :
    (e.trans f).MatchesArcs := fun i => by
  show (f.map ∘ e.map) '' range (H.arc i) = _
  rw [image_comp, he, hf]

/-- Inverses of matches of α-circles match them. -/
theorem MatchesAlpha.symm (he : e.MatchesAlpha) : e.symm.MatchesAlpha := by
  obtain ⟨σ, hσ⟩ := he
  refine ⟨σ.symm, fun i => ?_⟩
  show e.map.symm '' range (H'.alpha i) = _
  rw [← σ.apply_symm_apply i, ← hσ, σ.symm_apply_apply, image_image]
  simp

/-- Inverses of matches of β-circles match them. -/
theorem MatchesBeta.symm (he : e.MatchesBeta) : e.symm.MatchesBeta := by
  obtain ⟨σ, hσ⟩ := he
  refine ⟨σ.symm, fun j => ?_⟩
  show e.map.symm '' range (H'.beta j) = _
  rw [← σ.apply_symm_apply j, ← hσ, σ.symm_apply_apply, image_image]
  simp

/-- Inverses of matches of arcs match them. -/
theorem MatchesArcs.symm (he : e.MatchesArcs) : e.symm.MatchesArcs := fun i => by
  show e.map.symm '' range (H'.arc i) = _
  rw [← he, image_image]
  simp

/-- A match carries the α-curves to α-curves on the second surface. -/
theorem exists_alphaCurves (e : SurfaceMatch H H') (hn : H.alphaCount = H'.alphaCount) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ A : AlphaCurves H' r,
      (∀ i, A.alpha i = e.map ∘ H.alpha (Fin.cast hn.symm i)) ∧ ∀ i, A.arc i = e.map ∘ H.arc i := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H'.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  obtain ⟨hp', hp0', ht', -, -⟩ := H'.endChart_spec
  have hsymm0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  have hsymm0' : H'.endChart.symm 0 = H'.puncture := by rw [← hp0', H'.endChart.left_inv hp']
  let dir' : Fin (4 * k) → ℂ := fun q => Complex.exp ((H'.angle q : ℂ) * Complex.I)
  obtain ⟨δ, hδ, g, hg⟩ := e.exists_endRadius
  -- the circles and the arcs outside a disc stay away from the puncture
  set O := H.endChart.symm '' ball 0 δ
  have hOo : IsOpen O := H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
    (ht ▸ ball_subset_ball hδ.2.le)
  have hpO : H.puncture ∈ O := ⟨0, mem_ball_self hδ.1, hsymm0⟩
  set L : Set H'.Surface := e.map '' ((⋃ i, range (H.alpha i)) ∪ (⋃ i, range (H.arc i)) \ O)
  have hLc : IsClosed L :=
    (((isCompact_iUnion fun i =>
      isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).union
      ((isCompact_iUnion fun i => isCompact_range (H.arc_spec.1 i).1.continuous).diff hOo)).image
        e.map.continuous).isClosed
  have hpL : H'.puncture ∉ L := by
    rintro ⟨x, hx, hxe⟩
    obtain rfl : x = H.puncture := e.map.injective (hxe.trans e.map_puncture.symm)
    rcases hx with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi hp
    · exact h.2 hpO
  have hr₀ : H'.endChart.symm ⁻¹' Lᶜ ∈ 𝓝 (0 : ℂ) :=
    (H'.endChart.continuousAt_symm (by simp [ht'])).preimage_mem_nhds
      (hLc.isOpen_compl.mem_nhds (by rwa [hsymm0']))
  obtain ⟨ε, hε, hεL⟩ := Metric.mem_nhds_iff.1 hr₀
  obtain ⟨r, hr, hrε, hrg⟩ : ∃ r : ℝ, r ∈ Ioc 0 1 ∧ r ≤ ε ∧ ∀ q, r ≤ g q δ := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ r ≤ ε ∧ ∀ q, r ≤ g q δ :=
      (eventually_le_nhds one_pos).and ((eventually_le_nhds hε).and
        (eventually_all.2 fun q => eventually_le_nhds ((hg q).2.2 δ ⟨hδ.1, le_rfl⟩).1.1))
    obtain ⟨r, hr, hr0⟩ :=
      ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, ⟨hr0, hr.1⟩, hr.2⟩
  have hdisc : ∀ x ∈ endDisc H' r, x ∉ L := by
    rintro _ ⟨z, hz, rfl⟩
    exact hεL (ball_subset_ball hrε hz)
  have hsub : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ H'.endChart.target := fun z hz =>
    ht' ▸ AnalyticBorderedDiagram.mul_mem_ball hr hz
  have hrays : ∀ i, ∀ z ∈ ball (0 : ℂ) 1,
      H'.endChart.symm ((r : ℂ) * z) ∈ range (e.map ∘ H.arc i) ↔
        z = 0 ∨ ∃ q, Z.matching q = i ∧ z = (‖z‖ : ℂ) * dir' q := by
    intro i z hz
    have hmem : H'.endChart.symm ((r : ℂ) * z) ∈ endDisc H' r := by
      refine mem_image_of_mem _ ?_
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1]
    constructor
    · rintro ⟨u, hu⟩
      have hyO : H.arc i u ∈ O := by
        by_contra hy
        exact hdisc _ hmem ⟨_, Or.inr ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hy⟩, hu⟩
      obtain ⟨w, hw, hwy⟩ := hyO
      have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hδ.2.le hw
      have hzero : w = 0 → z = 0 := fun hw0 => by
        rw [hw0, hsymm0] at hwy
        have h : H'.endChart.symm ((r : ℂ) * z) = H'.endChart.symm 0 := by
          rw [← hu, comp_apply, ← hwy, e.map_puncture, hsymm0']
        exact (mul_eq_zero.1 (H'.endChart.symm.injOn (hsub z hz)
          (show (0 : ℂ) ∈ H'.endChart.target by simp [ht']) h)).resolve_left
            (Complex.ofReal_ne_zero.2 hr.1.ne')
      rcases eq_or_ne w 0 with hw0 | hw0
      · exact Or.inl (hzero hw0)
      obtain ⟨q, hq, hwq⟩ := ((H.arc_rays i w hw1).1 ⟨u, hwy.symm⟩).resolve_left hw0
      refine Or.inr ⟨q, hq, ?_⟩
      obtain ⟨hgI, hge⟩ := (hg q).2.2 ‖w‖ ⟨norm_pos_iff.2 hw0, (mem_ball_zero_iff.1 hw).le⟩
      rw [show chartPolar H ‖w‖ (H.angle q) = H.arc i u by rw [chartPolar, ← hwq, hwy]] at hge
      have h : (r : ℂ) * z = (g q ‖w‖ : ℂ) * dir' q :=
        H'.endChart.symm.injOn (hsub z hz)
          (mem_endChart_target H' ((norm_polar hgI.1.le).trans_lt hgI.2)) (hu.symm.trans hge)
      refine (ray_iff_scaled hr.1 z _).2 ?_
      rw [h, norm_polar hgI.1.le]
    · intro h
      rcases eq_or_ne z 0 with rfl | hz0
      · exact ⟨1, by
          rw [comp_apply, (H.arc_spec.1 i).2.1, e.map_puncture, mul_zero, hsymm0']⟩
      obtain ⟨q, hq, hzq⟩ := h.resolve_left hz0
      obtain ⟨hg0, hgc, hgq⟩ := hg q
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc hδ.1.le hgc
        (show r * ‖z‖ ∈ Icc (g q 0) (g q δ) from
          ⟨by rw [hg0]; exact mul_nonneg hr.1.le (norm_nonneg z),
            (mul_le_of_le_one_right hr.1.le hz1.le).trans (hrg q)⟩)
      have hu0 : 0 < u := hu.1.lt_of_ne fun h0 => by
        rw [← h0, hg0] at hgu
        exact (mul_pos hr.1 (norm_pos_iff.2 hz0)).ne hgu
      obtain ⟨v, hv⟩ : chartPolar H u (H.angle q) ∈ range (H.arc i) :=
        (H.arc_rays i _ (by rw [mem_ball_zero_iff, norm_polar hu.1]; exact hu.2.trans_lt hδ.2)).2
          (Or.inr ⟨q, hq, by rw [norm_polar hu.1]⟩)
      refine ⟨v, ?_⟩
      rw [comp_apply, hv, (hgq u ⟨hu0, hu.2⟩).2, hgu, chartPolar]
      conv_rhs => rw [hzq]
      push_cast
      rw [mul_assoc]
  refine ⟨r, hr, ⟨fun i => e.map ∘ H.alpha (Fin.cast hn.symm i),
    fun i => e.map ∘ H.arc i, ⟨fun i => ⟨(H.circle_spec.2.1 _).1.diffeomorph_comp e.map,
      disjoint_left.2 fun x ⟨u, hu⟩ hx => hdisc x hx
        ⟨_, Or.inl (mem_iUnion.2 ⟨_, u, rfl⟩), hu⟩⟩, fun i j hij => ?_⟩, ⟨fun i => ?_, ?_⟩,
    hrays, ?_⟩, fun i => rfl, fun i => rfl⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective e.map.injective
      (H.circle_spec.2.2.2 fun h => hij (Fin.cast_injective _ h))
  · obtain ⟨hemb, h1, hsm, hdj⟩ := H.arc_spec.1 i
    refine ⟨e.map.toHomeomorph.isEmbedding.comp hemb,
      (congrArg e.map h1).trans e.map_puncture, fun s hs => ?_, fun i' => ?_⟩
    · obtain ⟨hc, hv⟩ := hsm s hs
      refine ⟨e.map.contMDiff.contMDiffAt.comp s hc, ?_⟩
      rw [velocity_diffeomorph_comp e.map hc]
      exact fun h0 => hv (MOV.injective_mfderiv e.map _ (h0.trans (map_zero _).symm))
    · simp only [range_comp]
      exact disjoint_image_of_injective e.map.injective (hdj _)
  · intro i i' hne
    simp only [range_comp]
    rw [← image_inter (f := ⇑e.map) e.map.injective, H.arc_spec.2 i i' hne,
      image_singleton, e.map_puncture]
  · have hu : ({H'.puncture} ∪ (⋃ i, range (e.map ∘ H.alpha (Fin.cast hn.symm i))) ∪
        ⋃ i, range (e.map ∘ H.arc i)) =
        e.map '' ({H.puncture} ∪ (⋃ i, range (H.alpha i)) ∪ ⋃ i, range (H.arc i)) := by
      simp only [image_union, image_singleton, e.map_puncture, image_iUnion, range_comp]
      congr 2
      exact (Fin.castOrderIso hn.symm).surjective.iUnion_comp
        fun i => e.map '' range (H.alpha i)
    rw [hu, ← image_compl_eq (f := ⇑e.map) e.map.bijective]
    exact H.connected.1.image _ e.map.continuous.continuousOn

/-- A match carries the β-circles to β-circles on the second surface. -/
theorem exists_betaCurves (e : SurfaceMatch H H') (hg : H.genus = H'.genus) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ B : BetaCurves H' r,
      ∀ j, B.beta j = e.map ∘ H.beta (Fin.cast hg.symm j) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H'.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  set b : Fin H'.genus → Circle → H'.Surface := fun j => e.map ∘ H.beta (Fin.cast hg.symm j)
    with hb
  have hpre : e.map ⁻¹' (endDisc H' 1) ∈ 𝓝 H.puncture := by
    refine e.map.continuous.continuousAt.preimage_mem_nhds ?_
    rw [e.map_puncture]
    exact endDisc_mem_nhds ⟨one_pos, le_rfl⟩
  obtain ⟨B₀, hB₀, hB₀K⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hpre (endDisc_mem_nhds (H := H) (r := 1) ⟨one_pos, le_rfl⟩)) |>.imp
      fun _ h => (⟨h.1, h.2.2⟩ : _ ∧ _)
  have himg : e.map '' B₀ ∈ 𝓝 H'.puncture := by
    rw [← e.map_puncture]
    exact e.map.toHomeomorph.isOpenMap.image_mem_nhds hB₀
  obtain ⟨hp', hp0', htgt', -, -⟩ := H'.endChart_spec
  have hr₀ : H'.endChart.symm ⁻¹' (e.map '' B₀) ∈ 𝓝 (0 : ℂ) := by
    refine (H'.endChart.continuousAt_symm (by simp [htgt'])).preimage_mem_nhds ?_
    rwa [← hp0', H'.endChart.left_inv hp']
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hr₀
  set r₀ := min ε 1
  have hr₀' : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  refine ⟨r₀, hr₀', (
    { beta := b
      circle_spec := ⟨fun j => ⟨(H.circle_spec.1 _).1.diffeomorph_comp e.map,
        disjoint_left.2 fun x ⟨u, hx⟩ ⟨z, hz, hxz⟩ => by
          obtain ⟨y, hy, hye⟩ := hεB (ball_subset_ball (min_le_left _ _) hz)
          have : H.beta (Fin.cast hg.symm j) u = y :=
            e.map.injective (hx.trans (hxz.symm.trans hye.symm))
          exact disjoint_left.1 (H.circle_spec.1 _).2 ⟨u, this⟩
            (endDisc_subset_source le_rfl (hB₀K hy).2)⟩, fun i j hij => by
        simp only [hb, range_comp]
        exact disjoint_image_of_injective e.map.injective
          (H.circle_spec.2.2.1 fun h => hij (Fin.cast_injective _ h))⟩
      connected := by
        have hu : ({H'.puncture} ∪ ⋃ j, range (b j)) =
            e.map '' ({H.puncture} ∪ ⋃ j, range (H.beta j)) := by
          rw [image_union, image_singleton, e.map_puncture, image_iUnion]
          congr 1
          simp only [hb, range_comp]
          exact (Fin.castOrderIso hg.symm).surjective.iUnion_comp
            fun j => e.map '' range (H.beta j)
        rw [hu, ← image_compl_eq (f := ⇑e.map) e.map.bijective]
        exact H.connected.2.image _ e.map.continuous.continuousOn } : BetaCurves H' r₀),
    fun _ => rfl⟩

end SurfaceMatch

namespace AlphaCurves

variable {r : ℝ}

/-- **Crossing depends on the points only.** -/
theorem crosses_of_range_eq {A A' : AlphaCurves H r} {B B' : BetaCurves H r} (hr : 0 < r)
    (h : A.Crosses B) (ha : range (range ∘ A'.alpha) = range (range ∘ A.alpha))
    (hc : ∀ i, range (A'.arc i) = range (A.arc i))
    (hb : range (range ∘ B'.beta) = range (range ∘ B.beta)) : A'.Crosses B' := by
  -- the pairs of independent velocities do not depend on the parameters
  have key : ∀ {a a' : Circle → H.Surface} {s s' : Circle}, Topology.IsEmbedding a →
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a s → velocity a s ≠ 0 →
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a' s' → velocity a' s' ≠ 0 → a' s' = a s →
      range a' ⊆ range a → ∃ m : ℝ, m ≠ 0 ∧ velocity a' s' = m * velocity a s := by
    intro a a' s s' he hs hv hs' hv' heq hsub
    obtain ⟨m, hm⟩ := exists_real_mul_velocity he hs hv hs' heq
      (Eventually.of_forall fun u => hsub (mem_range_self u))
    exact ⟨m, fun h0 => hv' (by rw [hm, h0, Complex.ofReal_zero, zero_mul]), hm⟩
  have cross : ∀ {m n : ℝ} {x y : ℂ}, m ≠ 0 → n ≠ 0 → (conj x * y).im ≠ 0 →
      (conj ((m : ℂ) * x) * ((n : ℂ) * y)).im ≠ 0 := by
    intro m n x y hm hn hxy
    rw [map_mul, Complex.conj_ofReal, show (m : ℂ) * conj x * ((n : ℂ) * y) =
      ((m * n : ℝ) : ℂ) * (conj x * y) by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero hm hn) hxy
  have circ : ∀ {c c' : Circle → H.Surface} {s s' : Circle},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' →
      c' s' = c s → range c' ⊆ range c → ∃ m : ℝ, m ≠ 0 ∧ velocity c' s' = m * velocity c s :=
    fun {c c' s s'} h h' => key h.isEmbedding (h.contMDiff s)
      (DomainFiniteness.velocity_ne_zero h s) (h'.contMDiff s')
      (DomainFiniteness.velocity_ne_zero h' s')
  have hbeta : ∀ j t, ∃ j₁ t₁, B.beta j₁ t₁ = B'.beta j t ∧
      ∃ n : ℝ, n ≠ 0 ∧ velocity (B'.beta j) t = n * velocity (B.beta j₁) t₁ := fun j t => by
    obtain ⟨j₁, hj⟩ := hb.le (mem_range_self j)
    obtain ⟨t₁, ht⟩ := hj.ge (mem_range_self t)
    exact ⟨j₁, t₁, ht, circ (B.circle_spec.1 j₁).1 (B'.circle_spec.1 j).1 ht.symm hj.ge⟩
  refine ⟨fun i j u t hut => ?_, fun i j u t hut => ?_⟩
  · obtain ⟨j₁, t₁, ht, n, hn, hvn⟩ := hbeta j t
    obtain ⟨i₁, hi⟩ := ha.le (mem_range_self i)
    obtain ⟨u₁, hu⟩ := hi.ge (mem_range_self u)
    obtain ⟨m, hm, hvm⟩ := circ (A.circle_spec.1 i₁).1 (A'.circle_spec.1 i).1 hu.symm hi.ge
    rw [hvm, hvn]
    exact cross hm hn (h.1 i₁ j₁ u₁ t₁ (hu.trans (hut.trans ht.symm)))
  · obtain ⟨j₁, t₁, ht, n, hn, hvn⟩ := hbeta j t
    obtain ⟨u₁, hu⟩ := (hc i).le (mem_range_self u)
    have hp : A'.arc i u ≠ H.puncture := fun hp => disjoint_left.1 (B'.circle_spec.1 j).2
      ⟨t, hut.symm.trans hp⟩ (puncture_mem_endDisc hr)
    have h1 : u ≠ 1 := fun h1 => hp (by rw [h1, (A'.arc_spec.1 i).2.1])
    have h1' : u₁ ≠ 1 := fun h1 => hp (by rw [← hu, h1, (A.arc_spec.1 i).2.1])
    obtain ⟨hs, hv⟩ := (A.arc_spec.1 i).2.2.1 u₁ h1'
    obtain ⟨hs', hv'⟩ := (A'.arc_spec.1 i).2.2.1 u h1
    obtain ⟨m, hm, hvm⟩ := key (A.arc_spec.1 i).1 hs hv hs' hv' hu.symm (hc i).le
    rw [hvm, hvn]
    exact cross hm hn (h.2 i j₁ u₁ t₁ (hu.trans (hut.trans ht.symm)))

end AlphaCurves

/-- **The carried diagram.**  A match carries all curves of the first diagram to those of a
diagram of some radius on the second surface, matched to the first by the same map. -/
theorem SurfaceMatch.exists_carried (e : SurfaceMatch H H') (hn : H.alphaCount = H'.alphaCount) :
    ∃ (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (A : AlphaCurves H' r) (B : BetaCurves H' r)
      (hx : A.Crosses B) (g : SurfaceMatch H (A.diagram B hr hx)),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧
      (∀ i, A.alpha i = e.map ∘ H.alpha (Fin.cast hn.symm i)) ∧
      (∀ i, A.arc i = e.map ∘ H.arc i) ∧
      ∀ j, B.beta j = e.map ∘ H.beta (Fin.cast (congrArg (k + ·) hn).symm j) := by
  obtain ⟨r₁, hr₁, A₁, hA, hc⟩ := e.exists_alphaCurves hn
  obtain ⟨r₂, hr₂, B₂, hB⟩ := e.exists_betaCurves (congrArg (k + ·) hn)
  have hr : min r₁ r₂ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans hr₁.2⟩
  have cross : ∀ {a b : Circle → H.Surface} {u t : Circle},
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a u → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ b t → a u = b t →
      (conj (velocity a u) * velocity b t).im ≠ 0 →
      (conj (velocity (e.map ∘ a) u) * velocity (e.map ∘ b) t).im ≠ 0 := by
    intro a b u t ha hb hut h
    rw [velocity_diffeomorph_comp e.map ha, velocity_diffeomorph_comp e.map hb, hut]
    exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map (b t) : ℂ →L[ℝ] ℂ) _ _).trans_ne
      (mul_ne_zero (MOV.det_mfderiv_ne_zero e.map _) h)
  have hx : (A₁.shrink hr.1 (min_le_left r₁ r₂)).Crosses (B₂.shrink (min_le_right r₁ r₂)) := by
    refine ⟨fun i j u t hut => ?_, fun i j u t hut => ?_⟩
    · change A₁.alpha i u = B₂.beta j t at hut
      show (conj (velocity (A₁.alpha i) u) * velocity (B₂.beta j) t).im ≠ 0
      rw [hA, hB] at hut ⊢
      exact cross ((H.circle_spec.2.1 _).1.contMDiff u) ((H.circle_spec.1 _).1.contMDiff t)
        (e.map.injective hut) (H.transverse.1 _ _ u t (e.map.injective hut))
    · change A₁.arc i u = B₂.beta j t at hut
      show (conj (velocity (A₁.arc i) u) * velocity (B₂.beta j) t).im ≠ 0
      rw [hc, hB] at hut ⊢
      have hut' : H.arc i u = _ := e.map.injective hut
      have h1 : u ≠ 1 := fun h1 => disjoint_left.1 (H.circle_spec.1 _).2
        ⟨t, hut'.symm.trans (by rw [h1, (H.arc_spec.1 i).2.1])⟩ H.endChart_spec.1
      exact cross ((H.arc_spec.1 i).2.2.1 u h1).1 ((H.circle_spec.1 _).1.contMDiff t) hut'
        (H.transverse.2 _ _ u t hut')
  refine ⟨_, hr, _, _, hx, e.trans (surfaceMatchOfSelf hr hx), ⟨finCongr hn, fun i => ?_⟩,
    ⟨finCongr (congrArg (k + ·) hn), fun j => ?_⟩, fun i => ?_, hA, hc, hB⟩
  · show e.map '' range (H.alpha i) = range (A₁.alpha (finCongr hn i))
    rw [hA, range_comp]
    rfl
  · show e.map '' range (H.beta j) = range (B₂.beta (finCongr (congrArg (k + ·) hn) j))
    rw [hB, range_comp]
    rfl
  · show e.map '' range (H.arc i) = range (A₁.arc i)
    rw [hc, range_comp]

end FloerTheory.BorderedMoves

end
