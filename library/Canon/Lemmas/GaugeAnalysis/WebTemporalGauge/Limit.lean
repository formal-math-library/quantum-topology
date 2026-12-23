/-
The limits of a temporal frame at the ends of a product cylinder.
-/
import Canon.Lemmas.Analysis.DecayingLinearEnds
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Regular
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Basic
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Decay

/-!
# Limits of temporal frames

If a connection on the product cylinder tends exponentially to a connection of space at an end, a
temporal frame tends to an isomorphism of bundles over space there, with all derivatives, and the
path of the connection tends to the limit in the frames of this isomorphism.

## Main definitions

* `GaugeAnalysis.WebTemporalGauge.HasEndLimit`: the limit of a frame.

## Main results

* `GaugeAnalysis.WebTemporalGauge.exists_endLimit`: the limits of the frame and of the path.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel SmoothDecay
open FarTopology.Excision (EndOperators.pderiv_zero EndOperators.pderiv_succ)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

/-! ### Products of decaying maps -/

section Decay

variable {O T : Set ℝ} {R : Set (Coord 3)} {δ δ' : ℝ} {f h : ℝ × Coord 3 → End3}

/-- A smooth map that decays. -/
def SmoothDecays (O T : Set ℝ) (R : Set (Coord 3)) (δ : ℝ) (f : ℝ × Coord 3 → End3) : Prop :=
  IsOpen O ∧ T ⊆ O ∧ IsOpen R ∧ ContDiffOn ℝ ∞ f (O ×ˢ R) ∧ DecaysOver R T δ f

namespace SmoothDecays

/-- Products: the rates add. -/
theorem mul (hf : SmoothDecays O T R δ f) (hh : SmoothDecays O T R δ' h) :
    SmoothDecays O T R (δ + δ') fun p => f p * h p :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.clm_comp hh.2.2.2.1,
    hf.2.2.2.2.bilinear hf.1 hf.2.1 hf.2.2.1 (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) hh.2.2.2.2
      hf.2.2.2.1 hh.2.2.2.1⟩

/-- Adjoints. -/
theorem star (hf : SmoothDecays O T R δ f) : SmoothDecays O T R δ fun p => star (f p) :=
  ⟨hf.1, hf.2.1, hf.2.2.1, (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hf.2.2.2.1,
    hf.2.2.2.2.clm_comp hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1
      ((starL' ℝ : End3 ≃L[ℝ] End3) : End3 →L[ℝ] End3)⟩

/-- Sums. -/
theorem add (hf : SmoothDecays O T R δ f) (hh : SmoothDecays O T R δ h) :
    SmoothDecays O T R δ fun p => f p + h p :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.add hh.2.2.2.1,
    hf.2.2.2.2.add hf.1 hf.2.1 hf.2.2.1 hh.2.2.2.2 hf.2.2.2.1 hh.2.2.2.1⟩

/-- Differences. -/
theorem sub (hf : SmoothDecays O T R δ f) (hh : SmoothDecays O T R δ h) :
    SmoothDecays O T R δ fun p => f p - h p := by
  have hn : SmoothDecays O T R δ fun p => -h p :=
    ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1.neg, hh.2.2.2.2.clm_comp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
      (-ContinuousLinearMap.id ℝ End3)⟩
  simpa only [sub_eq_add_neg] using hf.add hn

/-- Derivatives along a direction. -/
theorem fderiv_apply (hf : SmoothDecays O T R δ f) (v : ℝ × Coord 3) :
    SmoothDecays O T R δ fun p => fderiv ℝ f p v :=
  ⟨hf.1, hf.2.1, hf.2.2.1,
    (hf.2.2.2.1.fderiv_of_isOpen (hf.1.prod hf.2.2.1) le_rfl).clm_apply contDiffOn_const,
    hf.2.2.2.2.fderiv_apply hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 v⟩

end SmoothDecays

/-- The derivative along a coordinate of space at a fixed time. -/
theorem pderiv_slice {t : ℝ} {x : Coord 3} (hf : DifferentiableAt ℝ f (t, x)) (μ : Fin 3) :
    pderiv μ (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, EuclideanSpace.single μ 1) := by
  have h1 : HasFDerivAt (fun y : Coord 3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Coord 3)) x :=
    hasFDerivAt_prodMk_right t x
  have h2 : fderiv ℝ (fun y => f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Coord 3)) :=
    (hf.hasFDerivAt.comp x h1).fderiv
  rw [pderiv, h2]
  rfl

/-- A rotation has norm one at most. -/
theorem norm_le_one_of_isRotation {h : End3} (hh : IsRotation h) : ‖h‖ ≤ 1 := by
  have := CStarRing.norm_star_mul_self (x := h)
  rw [hh.1] at this
  nlinarith [norm_nonneg h, ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)),
    show ‖(1 : End3)‖ ≤ 1 from ContinuousLinearMap.norm_id_le]

/-- Rotations that solve a linear equation with a decaying skew coefficient along time have a
smooth limit, which they approach at the same rate. -/
theorem exists_limit_farTimes (e : Bool) (hR : IsOpen R) {k b : ℝ × Coord 3 → End3}
    (hk : ContDiffOn ℝ ∞ k (window (some e) ×ˢ R)) (hb : ContDiffOn ℝ ∞ b (window (some e) ×ˢ R))
    (hrot : ∀ p ∈ window (some e) ×ˢ R, IsRotation (k p)) (hskew : ∀ p, star (b p) = -b p)
    (hd : ∀ t ∈ window (some e), ∀ x ∈ R,
      HasDerivAt (fun s => k (s, x)) (-(b (t, x) * k (t, x))) t)
    (hδ : 0 < δ) (h : DecaysOver R (farTimes e) δ b) :
    ∃ ε : Coord 3 → End3, ContDiffOn ℝ ∞ ε R ∧
      DecaysOver R (farTimes e) δ fun p => k p - ε p.2 := by
  have hl : ContDiffOn ℝ ∞ (fun p => star (k p)) (window (some e) ×ˢ R) :=
    (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hk
  have hl0 : ∀ p ∈ window (some e) ×ˢ R, ‖star (k p)‖ ≤ 1 := fun p hp =>
    (norm_star (k p)).trans_le (norm_le_one_of_isRotation (hrot p hp))
  have hld : ∀ t ∈ window (some e), ∀ x ∈ R,
      HasDerivAt (fun s => star (k (s, x))) (star (k (t, x)) * b (t, x)) t := fun t ht x hx => by
    refine ((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt t (hd t ht x hx)).congr_deriv ?_
    show star (-(b (t, x) * k (t, x))) = _
    rw [star_neg_end, star_mul, hskew, mul_neg_end, neg_neg]
  cases e
  · exact exists_limit_Iic hR hk hl hb (fun p hp => mul_star_of_isRotation (hrot p hp))
      (fun p hp => (hrot p hp).1) (fun p hp => norm_le_one_of_isRotation (hrot p hp)) hl0 hd hld hδ h
  · exact exists_limit_Ici hR hk hl hb (fun p hp => mul_star_of_isRotation (hrot p hp))
      (fun p hp => (hrot p hp).1) (fun p hp => norm_le_one_of_isRotation (hrot p hp)) hl0 hd hld hδ h

end Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P P' : BifoldBundle A} {Q : BifoldBundle (atlas A)}
  {C : FrameOneForm (atlas A)} {K : FrameZeroForm (atlas A)} {ε : FrameZeroForm A} {e : Bool}

/-- The frame `K` tends to `ε` at the end `e`, exponentially with all derivatives. -/
def HasEndLimit (e : Bool) (K : FrameZeroForm (atlas A)) (ε : FrameZeroForm A) : Prop :=
  ∃ δ > 0, ∀ i, DecaysOver (A.domain i) (farTimes e) δ
    fun p : ℝ × Coord 3 => K (some e, i) (joinTime p.1 p.2) - ε i p.2

/-- The end of the line of times. -/
def endFilter : Bool → Filter ℝ
  | false => atBot
  | true => atTop

/-- Exponentially small terms tend to zero at an end. -/
theorem tendsto_exp_endFilter {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (e : Bool) :
    Tendsto (fun t : ℝ => c * Real.exp (-δ * |t|)) (endFilter e) (𝓝 0) := by
  have habs : Tendsto (fun t : ℝ => |t|) (endFilter e) atTop := by
    cases e
    exacts [tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop]
  have h1 : Tendsto (fun t : ℝ => -δ * |t|) (endFilter e) atBot :=
    habs.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul c

/-- The times of an end are far. -/
theorem eventually_mem_farTimes : ∀ e, ∀ᶠ t in endFilter e, t ∈ farTimes e
  | false => eventually_le_atBot _
  | true => eventually_ge_atTop _

/-- The frame tends to its limit at each point. -/
theorem HasEndLimit.tendsto (h : HasEndLimit e K ε) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    Tendsto (fun t => K (some e, i) (joinTime t x)) (endFilter e) (𝓝 (ε i x)) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨c, hc⟩ := h i {x} (singleton_subset_iff.2 hx) isCompact_singleton 0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
    norm_nonneg _) ((eventually_mem_farTimes e).mono fun t ht => ?_) (tendsto_exp_endFilter hδ c e))
  simpa using hc t ht x rfl

/-- A limit of rotations is a rotation. -/
theorem isRotation_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → End3} {a : End3}
    (h : Tendsto f l (𝓝 a)) (hf : ∀ᶠ t in l, IsRotation (f t)) : IsRotation a := by
  refine ⟨tendsto_nhds_unique (((starL' ℝ : End3 ≃L[ℝ] End3).continuous.tendsto a |>.comp h).mul h)
      (tendsto_const_nhds.congr' (hf.mono fun t ht => ht.1.symm)),
    tendsto_nhds_unique ((ContinuousLinearMap.continuous_det.tendsto a).comp h)
      (tendsto_const_nhds.congr' (hf.mono fun t ht => ht.2.symm))⟩

instance : (endFilter e).NeBot := by
  cases e
  exacts [atBot_neBot, atTop_neBot]

/-- Time and place in a chart of an end. -/
theorem mapsTo_end (e : Bool) (i : A.Index) :
    MapsTo (fun p : ℝ × Coord 3 => joinTime p.1 p.2) (window (some e) ×ˢ A.domain i)
      ((atlas A).domain (some e, i)) := fun p hp =>
  ⟨hp.1, (spaceProj_joinTime p.1 p.2).symm ▸ hp.2⟩

/-- **The limits of a temporal frame:** where the connection tends exponentially to one of space,
the frame tends to an isomorphism of bundles and the path to the limit in its frames. -/
theorem exists_endLimit (e : Bool) (g : BifoldMetric A) (hK : IsTemporalFrame P Q C K)
    (hC : Q.IsConnection C)
    (hP : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      ∀ t ∈ window (some e), Q.transition (some e, i) (some e, j) (joinTime t x) (joinTime t y) =
        P'.transition i j x y) {B' : FrameOneForm A} (hB' : P'.IsConnection B')
    (h : IsExpSmall (farTimes e) fun t =>
      (productEnd g (some e)).oneFormPath C t - ((0 : FrameZeroForm A), B')) :
    ∃ ε : FrameZeroForm A, P.IsBundleIso P' ε ∧ HasEndLimit e K ε ∧
      IsExpSmall (farTimes e) fun t => ((0 : FrameZeroForm A),
        gaugePath K C t - Marking.carriedForm (fun i x => star (ε i x)) B') := by
  obtain ⟨δ, hδ, hexp⟩ := isExpSmall_iff.1 h
  have hO := isOpen_window (some e)
  have hT := farTimes_subset e
  have hk : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => K (some e, i) (joinTime p.1 p.2))
      (window (some e) ×ˢ A.domain i) := fun i =>
    (hK.isBundleIso.1 (some e, i)).comp contDiff_joinTime.contDiffOn (mapsTo_end e i)
  have hc : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => C (some e, i) (joinTime p.1 p.2) μ)
      (window (some e) ×ˢ A.domain i) := fun i μ =>
    (hC.1 (some e, i) μ).comp contDiff_joinTime.contDiffOn (mapsTo_end e i)
  have hrot : ∀ i, ∀ p ∈ window (some e) ×ˢ A.domain i,
      IsRotation (K (some e, i) (joinTime p.1 p.2)) := fun i p hp =>
    hK.isBundleIso.2.1 _ _ (mapsTo_end e i hp)
  have hb0 : ∀ i, DecaysOver (A.domain i) (farTimes e) δ
      fun p : ℝ × Coord 3 => C (some e, i) (joinTime p.1 p.2) 0 := fun i => by
    have e1 : (fun p : ℝ × Coord 3 => C (some e, i) (joinTime p.1 p.2) 0) = fun p =>
        ((productEnd g (some e)).oneFormPath C p.1 - ((0 : FrameZeroForm A), B')).1 i p.2 :=
      funext fun p => (sub_zero _).symm
    rw [e1]
    exact (hexp i).1
  have hd : ∀ i, ∀ t ∈ window (some e), ∀ x ∈ A.domain i,
      HasDerivAt (fun s => K (some e, i) (joinTime s x))
        (-(C (some e, i) (joinTime t x) 0 * K (some e, i) (joinTime t x))) t := fun i t ht x hx => by
    have hz : joinTime t x ∈ (atlas A).domain (some e, i) :=
      mapsTo_end e i (show (t, x) ∈ window (some e) ×ˢ A.domain i from ⟨ht, hx⟩)
    have hdK : DifferentiableAt ℝ (K (some e, i)) (joinTime t x) :=
      ((hK.isBundleIso.1 _).contDiffAt (((atlas A).isOpen_domain _).mem_nhds hz)).differentiableAt
        (by simp)
    exact (hdK.comp (x := t) (f := fun s => joinTime s x)
      ((contDiff_joinTime.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        t)).hasDerivAt.congr_deriv
          ((EndOperators.pderiv_zero (t := t) (x := x) hdK).symm.trans (hK.pderiv_time _ _ hz))
  choose ε hε hlim using fun i => exists_limit_farTimes e (A.isOpen_domain i) (hk i) (hc i 0)
    (hrot i) (fun p => hC.2.2.1 _ _ 0) (hd i) hδ (hb0 i)
  have hL : HasEndLimit e K ε := ⟨δ, hδ, hlim⟩
  have hiso : P.IsBundleIso P' ε := by
    refine ⟨hε, fun i x hx => isRotation_of_tendsto (hL.tendsto hx)
      ((eventually_mem_farTimes e).mono fun t ht => hrot i (t, x) ⟨hT ht, hx⟩),
      fun i j x y hx hy hxy => ?_⟩
    refine tendsto_nhds_unique ((hL.tendsto hx.1).const_mul (P'.transition i j x y))
      (((hL.tendsto hy.1).mul_const (P.transition i j x y)).congr'
        ((eventually_mem_farTimes e).mono fun t ht => ?_))
    have := hK.isBundleIso.2.2 (some e, i) (some e, j) (joinTime t x) (joinTime t y)
      (isRegularPoint_join (hT ht) hx) (isRegularPoint_join (hT ht) hy)
      (Prod.ext rfl (by
        change A.chart i (spaceProj (joinTime t x)) = A.chart j (spaceProj (joinTime t y))
        rw [spaceProj_joinTime, spaceProj_joinTime, hxy]))
    rw [hP i j x y hx hy hxy t (hT ht)] at this
    refine Eq.trans ?_ this.symm
    change _ = _ * P.transition i j (spaceProj (joinTime t x)) (spaceProj (joinTime t y))
    rw [spaceProj_joinTime, spaceProj_joinTime]
  refine ⟨ε, hiso, hL, isExpSmall_iff.2 ⟨δ, hδ, fun i => ⟨?_, fun μ => ?_⟩⟩⟩
  · exact DecaysOver.zero
  -- the space components
  have hR := A.isOpen_domain i
  have hspace : ∀ {f : Coord 3 → End3}, ContDiffOn ℝ ∞ f (A.domain i) →
      SmoothDecays (window (some e)) (farTimes e) (A.domain i) 0 fun p => f p.2 := fun {f} hf =>
    ⟨hO, hT, hR, hf.comp contDiff_snd.contDiffOn fun p hp => hp.2, DecaysOver.of_space hR hf⟩
  set v : ℝ × Coord 3 := (0, EuclideanSpace.single μ 1) with hv
  let k : ℝ × Coord 3 → End3 := fun p => K (some e, i) (joinTime p.1 p.2)
  have sε := hspace (hε i)
  have sm := sε.star
  have sB := hspace (hB'.1 i μ)
  have sκ : SmoothDecays (window (some e)) (farTimes e) (A.domain i) δ fun p => k p - ε i p.2 :=
    ⟨hO, hT, hR, (hk i).sub sε.2.2.2.1, hlim i⟩
  have sk : SmoothDecays (window (some e)) (farTimes e) (A.domain i) 0 k := by
    have := SmoothDecays.add ⟨hO, hT, hR, sκ.2.2.2.1, sκ.2.2.2.2.mono hδ.le subset_rfl⟩ sε
    simpa using this
  have sγ : SmoothDecays (window (some e)) (farTimes e) (A.domain i) δ
      fun p => C (some e, i) (joinTime p.1 p.2) μ.succ - B' i p.2 μ :=
    ⟨hO, hT, hR, (hc i μ.succ).sub sB.2.2.2.1, (hexp i).2 μ⟩
  have h1 := (sk.star.mul sγ).mul sk
  have h2 := (sk.star.mul sB).mul sκ
  have h3 := (sκ.star.mul sB).mul sε
  have h4 := (sκ.star.fderiv_apply v).mul sk
  have h5 := (sm.fderiv_apply v).mul sκ
  simp only [zero_add, add_zero] at h1 h2 h3 h4 h5
  refine DecaysOver.congr hO hT hR (((h1.add h2).add h3).sub (h4.add h5)).2.2.2.2 ?_
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hz : joinTime t x ∈ (atlas A).domain (some e, i) :=
    mapsTo_end e i (show (t, x) ∈ window (some e) ×ˢ A.domain i from ⟨ht, hx⟩)
  have hn : window (some e) ×ˢ A.domain i ∈ 𝓝 (t, x) := (hO.prod hR).mem_nhds ⟨ht, hx⟩
  have dk : DifferentiableAt ℝ (fun p => star (k p)) (t, x) :=
    (sk.star.2.2.2.1.contDiffAt hn).differentiableAt (by simp)
  have dm : DifferentiableAt ℝ (fun p : ℝ × Coord 3 => star (ε i p.2)) (t, x) :=
    (sm.2.2.2.1.contDiffAt hn).differentiableAt (by simp)
  have e1 : fderiv ℝ (fun p : ℝ × Coord 3 => star (k p - ε i p.2)) (t, x) v =
      fderiv ℝ (fun p => star (k p)) (t, x) v -
        fderiv ℝ (fun p : ℝ × Coord 3 => star (ε i p.2)) (t, x) v := by
    rw [show (fun p : ℝ × Coord 3 => star (k p - ε i p.2)) =
      fun p => star (k p) - star (ε i p.2) from funext fun p => map_sub (starL' ℝ : End3 ≃L[ℝ] End3)
        _ _, fderiv_fun_sub dk dm]
    rfl
  have e2 : pderiv μ.succ (fun z => star (K (some e, i) z)) (joinTime t x) =
      fderiv ℝ (fun p => star (k p)) (t, x) v := by
    have hd : DifferentiableAt ℝ (fun z => star (K (some e, i) z)) (joinTime t x) :=
      (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hK.isBundleIso.1 _)).contDiffAt
        (((atlas A).isOpen_domain _).mem_nhds hz)).differentiableAt (by simp)
    exact (EndOperators.pderiv_succ (t := t) (x := x) hd μ).trans (pderiv_slice dk μ)
  have e3 : gaugePath K C t i x μ = (star (k (t, x)) * C (some e, i) (joinTime t x) μ.succ -
      fderiv ℝ (fun p => star (k p)) (t, x) v) * k (t, x) := by
    have h := hK.gaugeForm_succ hC hz μ
    rw [spaceProj_joinTime] at h
    rw [← e2]
    exact h.symm.trans (gaugeForm_apply hz μ.succ)
  have e4 : Marking.carriedForm (fun i x => star (ε i x)) B' i x μ =
      (star (ε i x) * B' i x μ - fderiv ℝ (fun p : ℝ × Coord 3 => star (ε i p.2)) (t, x) v) *
        ε i x := by
    rw [Marking.carriedForm, if_pos hx, star_star, ← pderiv_slice dm]
  change gaugePath K C t i x μ - Marking.carriedForm (fun i x => star (ε i x)) B' i x μ = _
  rw [e3, e4]
  beta_reduce
  rw [e1, show star (k (t, x) - ε i x) = star (k (t, x)) - star (ε i x) from
    map_sub (starL' ℝ : End3 ≃L[ℝ] End3) _ _]
  simp only [mul_sub, sub_mul]
  abel

end GaugeAnalysis.WebTemporalGauge

end
