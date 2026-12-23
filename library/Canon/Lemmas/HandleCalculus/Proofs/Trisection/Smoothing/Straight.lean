/-
Straightening the walls of a wall system near their surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls

/-!
# Straight walls

Near the surface of a wall system the first wall has the same sign as the sum of the other two.
It can be changed there into this sum, keeping the pieces and the wall system.

## Main definitions and results

* `HandleCalculus.Trisect.WallTriple.IsStraight`: the first wall is the sum of the other two near
  the surface.
* `HandleCalculus.Trisect.IsWallSystem.left_eq_zero`: the last two walls meet only in the surface.
* `HandleCalculus.Trisect.IsWallSystem.exists_isStraight`: straight walls with the same pieces.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The first wall is the sum of the other two near the surface. -/
def WallTriple.IsStraight {M : Type*} [TopologicalSpace M] (W : WallTriple M) : Prop :=
  ∀ᶠ y in 𝓝ˢ W.surface, W.left y = W.top y + W.right y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- A function which vanishes with a cut near a point of its level and increases along the field
there has the sign of the cut near the point. -/
theorem eventually_sign_iff (hflow : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    {a p : M → ℝ} (ha : IsFlowCut X a) (hp : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ p) {x : M}
    (hax : a x = 0) (hpx : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) p x (X x))
    (he : ∀ᶠ y in 𝓝 x, a y = 0 → p y = 0) :
    ∀ᶠ y in 𝓝 x, (p y ≤ 0 ↔ a y ≤ 0) ∧ (0 ≤ p y ↔ 0 ≤ a y) := by
  have hnear : ∀ᶠ y in 𝓝 x, (a y = 0 → p y = 0) ∧
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) a y (X y) ∧ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) p y (X y) :=
    he.and ((((continuous_differential_apply hX ha.contMDiff).tendsto x).eventually
      (eventually_gt_nhds (ha.pos x hax))).and
      (((continuous_differential_apply hX hp).tendsto x).eventually (eventually_gt_nhds hpx)))
  obtain ⟨V, hV, R, hR, hVR⟩ := eventually_prod_iff.1 <| (by
    have := (hflow.continuous.tendsto ((0 : ℝ), x))
    rw [hflow.map_zero, nhds_prod_eq] at this
    exact this.eventually hnear)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hV
  set τ := δ / 2
  have hτ : 0 < τ := by positivity
  have hca : ∀ t, Continuous fun y => a (φ t y) := fun t => ha.contMDiff.continuous.comp
    (hflow.continuous.comp (continuous_const.prodMk continuous_id))
  have h1 : 0 < a (φ τ x) := ha.pos_of_lt hflow (s := 0) (by rw [hflow.map_zero, hax]) hτ
  have h2 : a (φ (-τ) x) < 0 := by
    by_contra hcon
    have := ha.pos_of_lt hflow (not_lt.1 hcon) (show -τ < 0 by linarith)
    rw [hflow.map_zero, hax] at this
    exact lt_irrefl _ this
  filter_upwards [hR, ((hca τ).tendsto x).eventually (eventually_gt_nhds h1),
    ((hca (-τ)).tendsto x).eventually (eventually_lt_nhds h2)] with y hy hy1 hy2
  have hmem : ∀ t ∈ Icc (-τ) τ, dist t 0 < δ := fun t ht => by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 ht).trans_lt (half_lt_self hδ)
  have hder : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → ∀ t, HasDerivAt (fun s => u (φ s y))
      (differential (𝓡 4) 𝓘(ℝ, ℝ) u (φ t y) (X (φ t y))) t := fun hu t =>
    hflow.hasDerivAt_comp (hu.mdifferentiable (by simp)) y t
  have hmono : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      (∀ t ∈ Icc (-τ) τ, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) u (φ t y) (X (φ t y))) →
      StrictMonoOn (fun s => u (φ s y)) (Icc (-τ) τ) := fun hu hpos =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder hu t).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hder hu t).deriv]
        exact hpos t (interior_subset ht)
  have ma := hmono ha.contMDiff fun t ht => (hVR (hball (hmem t ht)) hy).2.1
  have mp := hmono hp fun t ht => (hVR (hball (hmem t ht)) hy).2.2
  obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Icc (show -τ ≤ τ by linarith)
    (continuous_iff_continuousAt.2 fun t => (hder ha.contMDiff t).continuousAt).continuousOn
    (show (0 : ℝ) ∈ Icc (a (φ (-τ) y)) (a (φ τ y)) from ⟨hy2.le, hy1.le⟩)
  have hp0 : p (φ t₀ y) = 0 := (hVR (hball (hmem t₀ ht₀)) hy).1 h0
  have hz : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ.le⟩
  have a1 := ma.le_iff_le hz ht₀
  have a2 := ma.le_iff_le ht₀ hz
  have p1 := mp.le_iff_le hz ht₀
  have p2 := mp.le_iff_le ht₀ hz
  simp only [hflow.map_zero, h0, hp0] at a1 a2 p1 p2
  exact ⟨p1.trans a1.symm, p2.trans a2.symm⟩

namespace IsWallSystem

variable {W : WallTriple M} (h : IsWallSystem X φ W)
include h

/-- The last two walls of a wall system meet only in the surface. -/
theorem left_eq_zero {y : M} (hb : W.right y = 0) (hc : W.top y = 0) : W.left y = 0 := by
  rcases lt_trichotomy (W.left y) 0 with ha | ha | ha
  · have hlim : Tendsto (fun t => W.left (φ t y)) (𝓝 0) (𝓝 (W.left y)) :=
      (h.cut_left.contMDiff.continuous.comp (h.isFlow.continuous.comp
        (continuous_id.prodMk continuous_const))).tendsto' 0 _
          (congrArg W.left (h.isFlow.map_zero y))
    obtain ⟨t, ht, ht0⟩ := (((hlim.eventually (eventually_lt_nhds ha)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    have hb' := h.cut_right.pos_of_lt h.isFlow (s := 0) (x := y)
      (by rw [h.isFlow.map_zero, hb]) ht0
    have hc' := h.cut_top.pos_of_lt h.isFlow (s := 0) (x := y)
      (by rw [h.isFlow.map_zero, hc]) ht0
    exact absurd (h.top_nonpos (le_of_lt ht) hb'.le) hc'.not_ge
  · exact ha
  · exact absurd hc (h.top_pos ha hb.le).ne'

/-- Straight walls with the same pieces. -/
theorem exists_isStraight [CompactSpace M] [T2Space M] :
    ∃ W' : WallTriple M, IsWallSystem X φ W' ∧ W'.IsStraight ∧ W'.piece = W.piece ∧
      W'.right = W.right ∧ W'.top = W.top ∧
        ∀ y, (W'.left y ≤ 0 ↔ W.left y ≤ 0) ∧ (0 ≤ W'.left y ↔ 0 ≤ W.left y) := by
  set p := fun y => W.top y + W.right y with hpdef
  have hps : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ p := h.cut_top.contMDiff.add h.cut_right.contMDiff
  have hdp : ∀ y, differential (𝓡 4) 𝓘(ℝ, ℝ) p y =
      differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y + differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y := fun y =>
    (((h.cut_top.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt.add
      ((h.cut_right.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hreg := h.isRegular
  have hgood : ∀ x ∈ W.surface, ∀ᶠ y in 𝓝 x, ((p y ≤ 0 ↔ W.left y ≤ 0) ∧
      (0 ≤ p y ↔ 0 ≤ W.left y)) ∧ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) p y (X y) := by
    rintro x ⟨ha, hb⟩
    have hc : W.top x = 0 := (hreg.top_eq_zero_iff ha).2 hb
    have hpx : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) p x (X x) := by
      rw [hdp, add_apply]
      exact add_pos (h.cut_top.pos x hc) (h.cut_right.pos x hb)
    refine (eventually_sign_iff h.isFlow h.contMDiff_field h.cut_left hps ha hpx ?_).and
      (((continuous_differential_apply h.contMDiff_field hps).tendsto x).eventually
        (eventually_gt_nhds hpx))
    filter_upwards [h.top_eq_near x ha hb] with y hy hy0
    rw [hpdef]
    simp [hy hy0]
  obtain ⟨N, hN, hSN, hgoodN⟩ := eventually_nhdsSet_iff_exists.1
    (eventually_nhdsSet_iff_forall.2 hgood)
  have hSc : IsClosed W.surface :=
    (isClosed_eq h.cut_left.contMDiff.continuous continuous_const).inter
      (isClosed_eq h.cut_right.contMDiff.continuous continuous_const)
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4) (n := ⊤)
    hSc (hN.interior_eq.symm ▸ hSN : W.surface ⊆ interior N)
  set u := fun y => (1 - χ y) * W.left y + χ y * p y with hudef
  have hus : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u :=
    ((contMDiff_const.sub χ.contMDiff).mul h.cut_left.contMDiff).add (χ.contMDiff.mul hps)
  have hsign : ∀ y, (u y ≤ 0 ↔ W.left y ≤ 0) ∧ (0 ≤ u y ↔ 0 ≤ W.left y) := fun y => by
    by_cases hy : y ∈ N
    · obtain ⟨⟨e1, e2⟩, -⟩ := hgoodN y hy
      have h0 := (hχI y).1
      have h1 := (hχI y).2
      rcases lt_trichotomy (W.left y) 0 with ha | ha | ha
      · have hp : p y < 0 := lt_of_not_ge fun hc => ha.not_ge (e2.1 hc)
        have : u y < 0 := by
          show (1 - χ y) * W.left y + χ y * p y < 0
          rcases h0.eq_or_lt with e | e
          · rw [← e]; linarith
          · nlinarith
        exact ⟨iff_of_true this.le ha.le, iff_of_false this.not_ge ha.not_ge⟩
      · have hp : p y = 0 := le_antisymm (e1.2 ha.le) (e2.2 ha.ge)
        simp [hudef, ha, hp]
      · have hp : 0 < p y := lt_of_not_ge fun hc => ha.not_ge (e1.1 hc)
        have : 0 < u y := by
          show 0 < (1 - χ y) * W.left y + χ y * p y
          rcases h0.eq_or_lt with e | e
          · rw [← e]; linarith
          · nlinarith
        exact ⟨iff_of_false this.not_ge ha.not_ge, iff_of_true this.le ha.le⟩
    · simp [hudef, hχ0 y hy]
  have hzero : ∀ y, u y = 0 ↔ W.left y = 0 := fun y => by
    rw [le_antisymm_iff, le_antisymm_iff, (hsign y).1, (hsign y).2]
  have hneg : ∀ y, u y < 0 ↔ W.left y < 0 := fun y => by
    rw [← not_le, ← not_le, (hsign y).2]
  have hev : ∀ y ∈ W.surface, u =ᶠ[𝓝 y] p := fun y hy => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y hy] with z hz
    simp [hudef, hz]
  have hcut : IsFlowCut X u := ⟨hus, fun y hy => by
    have ha := (hzero y).1 hy
    have hd : HasDerivAt (fun t => u (φ t y))
        ((1 - χ y) * differential (𝓡 4) 𝓘(ℝ, ℝ) W.left y (X y) +
          χ y * differential (𝓡 4) 𝓘(ℝ, ℝ) p y (X y) +
          differential (𝓡 4) 𝓘(ℝ, ℝ) χ y (X y) * (p y - W.left y)) 0 := by
      have d : ∀ {w : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w → HasDerivAt (fun t => w (φ t y))
          (differential (𝓡 4) 𝓘(ℝ, ℝ) w y (X y)) 0 := fun hw => by
        simpa [h.isFlow.map_zero] using
          h.isFlow.hasDerivAt_comp (hw.mdifferentiable (by simp)) y 0
      refine ((((d χ.contMDiff).const_sub 1).mul (d h.cut_left.contMDiff)).add
        ((d χ.contMDiff).mul (d hps))).congr_deriv ?_
      simp only [h.isFlow.map_zero]
      ring
    rw [h.isFlow.differential_eq_of_hasDerivAt hus hd]
    by_cases hyN : y ∈ N
    · obtain ⟨⟨e1, e2⟩, hpp⟩ := hgoodN y hyN
      rw [le_antisymm (e1.2 ha.le) (e2.2 ha.ge), ha, sub_self, mul_zero, add_zero]
      rcases (hχI y).1.eq_or_lt with e | e
      · rw [← e]; simpa using h.cut_left.pos y ha
      · nlinarith [h.cut_left.pos y ha, (hχI y).2]
    · have hmin : IsLocalMin χ y := Eventually.of_forall fun z => by
        rw [hχ0 y hyN]; exact (hχI z).1
      have h0 : differential (𝓡 4) 𝓘(ℝ, ℝ) χ y (X y) = 0 := by
        have d := h.isFlow.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) y 0
        rw [h.isFlow.map_zero] at d
        refine (IsLocalMin.hasDerivAt_eq_zero ?_ d)
        refine Eventually.of_forall fun t => ?_
        simp only [h.isFlow.map_zero, hχ0 y hyN]
        exact (hχI _).1
      rw [hχ0 y hyN, h0]
      simpa using h.cut_left.pos y ha⟩
  refine ⟨⟨u, W.right, W.top⟩, { h with
    cut_left := hcut
    left_neg_iff := fun q i hq => (hneg q).trans (h.left_neg_iff q i hq)
    top_pos_of_neg := fun y hy => h.top_pos_of_neg y ((hzero y).1 hy)
    top_neg_of_pos := fun y hy => h.top_neg_of_pos y ((hzero y).1 hy)
    top_eq_near := fun y hy hy' =>
      (h.top_eq_near y ((hzero y).1 hy) hy').mono fun z hz hz' => hz ((hzero z).1 hz')
    indep_left_right := fun y hy hy' => ?_ }, ?_, ?_, rfl, rfl, hsign⟩
  · have hS : y ∈ W.surface := ⟨(hzero y).1 hy, hy'⟩
    show LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) u y, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y]
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) u y = differential (𝓡 4) 𝓘(ℝ, ℝ) p y from
      (hev y hS).mfderiv_eq, hdp, LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hreg.indep_right_top y hS.1 hy') (s + t) s
      (by rw [← hst]; module)
    exact ⟨h2, by linarith⟩
  · rw [WallTriple.IsStraight, eventually_nhdsSet_iff_forall]
    rintro y ⟨hy, hy'⟩
    exact (hev y ⟨(hzero y).1 hy, hy'⟩).mono fun z hz => hz
  · funext c
    fin_cases c <;> ext y <;> simp [WallTriple.piece, (hsign y).1, (hsign y).2]

end IsWallSystem

end HandleCalculus.Trisect

end
