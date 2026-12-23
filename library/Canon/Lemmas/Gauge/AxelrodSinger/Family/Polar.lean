/-
Polar coordinates at the diagonal seen through a collar.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChartPairDomain
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Segment
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold.Propagator.DirectionMap
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The collar in polar coordinates

In the polar coordinates of a chart the coordinates of the collar are the depth times a smooth
vector that does not vanish and at depth zero is the direction in the framing; conversely the
segments of the collar are lines of polar coordinates, smooth in the length up to length zero.

A form given at positive depth extends smoothly to the open set of all depths as soon as it does
so near every point, and two forms that agree on the vectors of the face have derivatives that do.

## Main results

* `Gauge.AxelrodSinger.exists_smooth_extension`: extensions from local ones.
* `Gauge.AxelrodSinger.extDeriv_compContinuousLinearMap_congr`: derivatives on a face.
* `Gauge.AxelrodSinger.Collar.exists_quotients`: the two quotients.
* `Gauge.AxelrodSinger.Collar.exists_polarParameters`: the segments in polar coordinates.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

section Extension

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Extension across a face.**  A function given where `ℓ > 0` extends smoothly to the open set
`S` if it does so near every point of `S` where `ℓ ≥ 0`. -/
theorem exists_smooth_extension [FiniteDimensional ℝ P] {S : Set P} (hS : IsOpen S)
    (ℓ : P →L[ℝ] ℝ) (f : P → V)
    (h : ∀ q ∈ S, 0 ≤ ℓ q → ∃ U, IsOpen U ∧ q ∈ U ∧ ∃ G : P → V, ContDiffOn ℝ ∞ G U ∧
      ∀ x ∈ U, 0 < ℓ x → G x = f x) :
    ∃ F : P → V, ContDiffOn ℝ ∞ F S ∧ ∀ x ∈ S, 0 < ℓ x → F x = f x := by
  classical
  let S' : TopologicalSpace.Opens P := ⟨S, hS⟩
  have : ProperSpace P := FiniteDimensional.proper_real P
  have : LocallyCompactSpace S' := hS.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, P) (M := S')
    (F := V) (n := (⊤ : ℕ∞)) (t := fun x => {v | 0 < ℓ x.1 → v = f x.1})
    (fun x => by
      by_cases hx : 0 < ℓ x.1
      · simp only [hx, forall_const, Set.ofPred_eq_eq_singleton]
        exact convex_singleton _
      · simp only [hx, IsEmpty.forall_iff, Set.ofPred_true]
        exact convex_univ)
    (fun x => by
      by_cases hx : 0 ≤ ℓ x.1
      · obtain ⟨U, hU, hxU, G, hG, hGf⟩ := h x.1 x.2 hx
        refine ⟨Subtype.val ⁻¹' U, (hU.preimage continuous_subtype_val).mem_nhds hxU,
          fun y => G y.1, ?_, fun y hy hpos => hGf y.1 hy hpos⟩
        exact (contMDiffOn_iff_contDiffOn.2 hG).comp contMDiff_subtype_val.contMDiffOn
          fun y hy => hy
      · refine ⟨{y | ℓ y.1 < 0}, (isOpen_Iio.preimage (ℓ.continuous.comp
          continuous_subtype_val)).mem_nhds (not_le.1 hx), fun _ => 0, contMDiffOn_const,
          fun y hy hpos => absurd hpos (not_lt.2 (le_of_lt hy))⟩)
  refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0, fun x hx => ?_, fun x hx hpos => ?_⟩
  · refine (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := S') (x := ⟨x, hx⟩)).1
      ((g.contMDiff ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)))
      ).contDiffWithinAt
    exact dif_pos y.2
  · exact (dif_pos hx).trans (hg ⟨x, hx⟩ hpos)

omit [NormedSpace ℝ V] in
/-- Two functions continuous at a point of depth zero that agree at positive depth nearby agree
there. -/
theorem eq_of_eventually_pos {S : Set P} (hS : IsOpen S) {ℓ : P →L[ℝ] ℝ} {e : P} (he : 0 < ℓ e)
    {F G : P → V} {q : P} (hq : q ∈ S) (h0 : ℓ q = 0) (hF : ContinuousAt F q)
    (hG : ContinuousAt G q) (h : ∀ x ∈ S, 0 < ℓ x → F x = G x) : F q = G q := by
  have hc : Tendsto (fun t : ℝ => q + t • e) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun t : ℝ => q + t • e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hF.tendsto.comp hc).congr' ?_) (hG.tendsto.comp hc)
  filter_upwards [hc.eventually (hS.mem_nhds hq), self_mem_nhdsWithin] with t ht ht0
  refine h _ ht ?_
  rw [map_add, map_smul, h0, zero_add, smul_eq_mul]
  exact mul_pos ht0 he

/-- **Derivatives on a face.**  Two forms that pulled back by a linear map `π` agree near a point
fixed by `π` have derivatives that do so there. -/
theorem extDeriv_compContinuousLinearMap_congr {n : ℕ} {F G : P → P [⋀^Fin n]→L[ℝ] V}
    (π : P →L[ℝ] P) {q : P} (hq : π q = q) (hF : DifferentiableAt ℝ F q)
    (hG : DifferentiableAt ℝ G q)
    (h : ∀ᶠ y in 𝓝 q,
      (F (π y)).compContinuousLinearMap π = (G (π y)).compContinuousLinearMap π) :
    (extDeriv F q).compContinuousLinearMap π = (extDeriv G q).compContinuousLinearMap π := by
  have key : ∀ {K : P → P [⋀^Fin n]→L[ℝ] V}, DifferentiableAt ℝ K q →
      (extDeriv K q).compContinuousLinearMap π =
        extDeriv (fun y => (K (π y)).compContinuousLinearMap π) q := fun {K} hK => by
    have hK' : DifferentiableAt ℝ K (π q) := by rwa [hq]
    have h1 := _root_.extDeriv_pullback (f := π) (r := ∞) hK'
      π.contDiff.contDiffAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    simp only [π.fderiv, hq] at h1
    exact h1.symm
  rw [key hF, key hG]
  exact Filter.EventuallyEq.extDeriv_eq h

end Extension

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The polar coordinates of one pair of depth zero are those of a diagonal pair. -/
theorem chartPair_of_depth_zero (x₀ : M) {q : PolarSpace} (h : q.2.1 = 0) :
    (chartPair x₀ q).2 = (chartPair x₀ q).1 := by
  simp [chartPair, polarMap, h]

/-- The pairs of polar coordinates of nonzero depth are distinct. -/
theorem chartPair_ne {x₀ : M} {U : Set M} {q : PolarSpace} (hq : q ∈ chartPairDomain x₀ U)
    (h : q.2.1 ≠ 0) : (chartPair x₀ q).1 ≠ (chartPair x₀ q).2 := fun he => by
  have h1 : q.1 = q.1 + q.2.1 • q.2.2 := (extChartAt (𝓡 3) x₀).symm.injOn hq.1 hq.2.1 he
  exact smul_ne_zero h hq.2.2.2.2 (left_eq_add.1 h1)

variable [IsManifold (𝓡 3) ∞ M]

/-- The pairs of polar coordinates depend smoothly on them. -/
theorem contMDiffAt_chartPair {x₀ : M} {q : PolarSpace} (h1 : q.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h2 : (polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) ∞ (chartPair x₀) q := by
  have hp : ContDiff ℝ ∞ fun q : PolarSpace => q.1 + q.2.1 • q.2.2 := by fun_prop
  exact (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds h1)).comp q contDiffAt_fst.contMDiffAt).prodMk
    (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds h2)).comp q hp.contMDiff.contMDiffAt)

namespace Collar

variable (C : Collar τ)

/-- **The two quotients.**  Near a point `a` of the image of the chart at `x₀` the coordinates of
the second point seen from the first are the step times a smooth `A`, and the tips of the
multiples of a vector move by the step times a smooth `Q`. -/
theorem exists_quotients [T2Space M] (x₀ : M) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ (A Q : PolarSpace → EuclideanSpace ℝ (Fin 3))
      (W : Set (EuclideanSpace ℝ (Fin 3))) (ε : ℝ),
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ Q ∧ IsOpen W ∧ a ∈ W ∧ 0 < ε ∧ ε ≤ C.radius ∧
      W ⊆ (extChartAt (𝓡 3) x₀).target ∧
      (∀ z t u, z ∈ W → z + t • u ∈ W →
        C.coord ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm (z + t • u)) =
          t • A (z, t, u)) ∧
      (∀ z ∈ W, ∀ u, A (z, 0, u) = framedDirection x₀ τ (z, u)) ∧
      (∀ z ∈ W, ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)), ‖r • v‖ < ε →
        C.tip ((extChartAt (𝓡 3) x₀).symm z, r • v) ∈ (extChartAt (𝓡 3) x₀).source ∧
        extChartAt (𝓡 3) x₀ (C.tip ((extChartAt (𝓡 3) x₀).symm z, r • v)) =
          z + r • Q (z, r, v)) ∧
      ∀ z ∈ W, ∀ v, A (z, 0, Q (z, 0, v)) = v := by
  set φ := extChartAt (𝓡 3) x₀
  have hψ : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ φ.symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hta : C.tip (φ.symm a, 0) = φ.symm a := C.tip_zero _
  -- the two functions of two points
  set g : E₃ × E₃ → E₃ := fun q => C.coord (φ.symm q.1, φ.symm q.2)
  set f : E₃ × E₃ → E₃ := fun q => φ (C.tip (φ.symm q.1, q.2 - q.1))
  have hg : ∀ᶠ x in 𝓝 (a, a), ContDiffAt ℝ ∞ g x := by
    filter_upwards [((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target x₀)).mem_nhds
      (show (a, a) ∈ φ.target ×ˢ φ.target from ⟨ha, ha⟩)] with x hx
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := C.coord) x
      (C.contMDiff_coord _) (((hψ _ hx.1).comp x contDiffAt_fst.contMDiffAt).prodMk
        ((hψ _ hx.2).comp x contDiffAt_snd.contMDiffAt)))
  have hin : ∀ᶠ x in 𝓝 (a, (0 : E₃)), x.1 ∈ φ.target ∧ ‖x.2‖ < C.radius ∧
      C.tip (φ.symm x.1, x.2) ∈ φ.source := by
    have hc : ContinuousAt (fun x : E₃ × E₃ => C.tip (φ.symm x.1, x.2)) (a, 0) := by
      refine ContinuousAt.comp (g := C.tip) ?_ ((ContinuousAt.comp (g := φ.symm) (f := Prod.fst)
        (x := (a, (0 : E₃))) (hψ a ha).continuousAt continuousAt_fst).prodMk continuousAt_snd)
      exact (C.contMDiffAt_tip _ _ (by simpa using C.radius_pos)).continuousAt
    filter_upwards [(continuous_fst.tendsto _).eventually
        ((isOpen_extChartAt_target x₀).mem_nhds ha),
      (continuous_snd.norm.tendsto (a, (0 : E₃))).eventually (gt_mem_nhds (show ‖(0 : E₃)‖ <
        C.radius by simpa using C.radius_pos)),
      hc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds (by
        show C.tip (φ.symm a, 0) ∈ φ.source
        rw [hta]
        exact φ.map_target ha))] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hf : ∀ᶠ x in 𝓝 (a, a), ContDiffAt ℝ ∞ f x := by
    have hc : Tendsto (fun x : E₃ × E₃ => (x.1, x.2 - x.1)) (𝓝 (a, a)) (𝓝 (a, 0)) := by
      have hc : Continuous fun x : E₃ × E₃ => (x.1, x.2 - x.1) := by fun_prop
      simpa using hc.tendsto (a, a)
    filter_upwards [hc.eventually hin] with x hx
    refine contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_extChartAt'
      (by rw [← extChartAt_source (𝓡 3)]; exact hx.2.2)).comp x (ContMDiffAt.comp (g := C.tip) x
        (C.contMDiffAt_tip _ _ hx.2.1)
        (((hψ _ hx.1).comp x contDiffAt_fst.contMDiffAt).prodMk
          (contDiffAt_snd.sub contDiffAt_fst).contMDiffAt))))
  obtain ⟨A, W₁, hA, hW₁o, haW₁, hA1, hA0⟩ := Hadamard.exists_twoPointQuotient hg
  obtain ⟨Q, W₂, hQ, hW₂o, haW₂, hQ1, -⟩ := Hadamard.exists_twoPointQuotient hf
  obtain ⟨N, hN, hNo, haN⟩ := eventually_nhds_iff.1 hin
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
    (((hW₁o.preimage (continuous_id.prodMk continuous_id)).inter
      (hW₂o.preimage (continuous_id.prodMk continuous_id))).inter
        (isOpen_extChartAt_target x₀)) a ⟨⟨haW₁, haW₂⟩, ha⟩
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.1 ((hW₁o.inter hW₂o)) (a, a) ⟨haW₁, haW₂⟩
  obtain ⟨δN, hδN, hsubN⟩ := Metric.isOpen_iff.1 hNo (a, 0) haN
  set η := min δ (min (δ' / 2) δN)
  have hη : 0 < η := lt_min hδ (lt_min (half_pos hδ') hδN)
  set ε := min C.radius (min δN (δ' / 2))
  have hpair : ∀ z w, dist z a < η → dist w a < δ' → (z, w) ∈ W₁ ∩ W₂ := fun z w hz hw => hsub' (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hz.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
      (half_le_self hδ'.le)))) hw)
  have hmain1 : ∀ z t u, dist z a < η → dist (z + t • u) a < η →
      C.coord (φ.symm z, φ.symm (z + t • u)) = t • A (z, t, u) := fun z t u hz hz' => by
    rw [hA1 z t u (hδsub (hz.trans_le (min_le_left _ _))).1.1 (hpair z _ hz (hz'.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hδ'.le))))).1]
    simp [g, C.coord_self]
  have hmain2 : ∀ z, dist z a < η → ∀ (r : ℝ) (v : E₃), ‖r • v‖ < ε →
      C.tip (φ.symm z, r • v) ∈ φ.source ∧ φ (C.tip (φ.symm z, r • v)) = z + r • Q (z, r, v) := by
    intro z hz r v hrv
    have hzN : (z, r • v) ∈ N := hsubN (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (hrv.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    refine ⟨(hN _ hzN).2.2, ?_⟩
    have hzw : dist (z + r • v) a < δ' := by
      calc dist (z + r • v) a ≤ dist (z + r • v) z + dist z a := dist_triangle _ _ _
        _ < δ' / 2 + δ' / 2 := by
          refine add_lt_add ?_ (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hrv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        _ = δ' := add_halves δ'
    rw [hQ1 z r v (hδsub (hz.trans_le (min_le_left _ _))).1.2 (hpair z _ hz hzw).2]
    simp [f, C.tip_zero, φ.right_inv (hδsub (hz.trans_le (min_le_left _ _))).2]
  refine ⟨A, Q, Metric.ball a η, ε, hA, hQ, Metric.isOpen_ball, Metric.mem_ball_self hη,
    lt_min C.radius_pos (lt_min hδN (half_pos hδ')), min_le_left _ _,
    fun z hz => (hδsub (Metric.ball_subset_ball (min_le_left _ _) hz)).2,
    fun z t u hz hz' => hmain1 z t u hz hz', fun z hz u => ?_,
    fun z hz r v hrv => hmain2 z hz r v hrv, fun z hz v => ?_⟩
  · have hzt : z ∈ φ.target := (hδsub (Metric.ball_subset_ball (min_le_left _ _) hz)).2
    rw [hA0 z u (hδsub (Metric.ball_subset_ball (min_le_left _ _) hz)).1.1]
    show fderiv ℝ (fun w => C.coord (φ.symm z, φ.symm w)) z u = _
    rw [Manifold.fderiv_comp_eq_symm_mfderiv (C.contMDiff_coord _) (C.mfderiv_coord _) (hψ z hzt),
      framedDirection]
    have hs : φ.symm z ∈ (chartAt E₃ x₀).source := by
      rw [← extChartAt_source (𝓡 3)]
      exact φ.map_target hzt
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hs
    rw [show extChartAt (𝓡 3) x₀ (φ.symm z) = z from φ.right_inv hzt,
      ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    rw [h]
    rfl
  · -- the limit of `A (z, r, Q (z, r, v)) = v`
    have hc : Continuous fun r : ℝ => A (z, r, Q (z, r, v)) :=
      hA.continuous.comp (continuous_const.prodMk (continuous_id.prodMk
        (hQ.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))))
    have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    refine tendsto_nhds_unique hl (tendsto_nhds_of_eventually_eq ?_)
    have hsmall : ∀ᶠ r : ℝ in 𝓝[≠] 0, ‖r • v‖ < ε ∧ dist (z + r • Q (z, r, v)) a < η := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
      · have hc : Continuous fun r : ℝ => ‖r • v‖ := (continuous_id.smul continuous_const).norm
        exact (hc.tendsto 0).eventually (gt_mem_nhds (by
          simpa using show 0 < ε from lt_min C.radius_pos (lt_min hδN (half_pos hδ'))))
      · have hc : Continuous fun r : ℝ => dist (z + r • Q (z, r, v)) a :=
          (continuous_const.add (continuous_id.smul (hQ.continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))))).dist
              continuous_const
        exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hz))
    filter_upwards [hsmall, self_mem_nhdsWithin] with r ⟨hr, hr'⟩ hr0
    obtain ⟨hsrc, hval⟩ := hmain2 z hz r v hr
    have h1 := hmain1 z r (Q (z, r, v)) hz hr'
    rw [← hval, φ.left_inv hsrc, C.coord_tip _ _ (hr.trans_le (min_le_left _ _))] at h1
    exact smul_right_injective _ (show r ≠ 0 from hr0) h1.symm

/-- **The segments in polar coordinates.**  Near polar coordinates of depth zero the coordinates
of the collar are the depth times a nonvanishing smooth `A`, and the points of the segments have
smooth polar coordinates `R (q, t)` of depth `t` times the depth. -/
theorem exists_polarParameters [T2Space M] (x₀ : M) {U : Set M} (hU : IsOpen U) {q₀ : PolarSpace}
    (hq : q₀ ∈ chartPairDomain x₀ U) (h0 : q₀.2.1 = 0) :
    ∃ (A : PolarSpace → EuclideanSpace ℝ (Fin 3)) (R : PolarSpace × ℝ → PolarSpace)
      (W : Set PolarSpace),
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ R ∧ IsOpen W ∧ q₀ ∈ W ∧ W ⊆ chartPairDomain x₀ U ∧
      (∀ q t, (R (q, t)).1 = q.1 ∧ (R (q, t)).2.1 = t * q.2.1) ∧
      ∀ q ∈ W, chartPair x₀ q ∈ C.segmentSet U ∧ C.coord (chartPair x₀ q) = q.2.1 • A q ∧
        A q ≠ 0 ∧ (q.2.1 = 0 → A q = framedDirection x₀ τ (q.1, q.2.2)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, R (q, t) ∈ chartPairDomain x₀ U ∧
          chartPair x₀ (R (q, t)) =
            ((chartPair x₀ q).1, C.tip ((chartPair x₀ q).1, t • C.coord (chartPair x₀ q))) := by
  obtain ⟨A, Q, W₀, ε, hA, hQ, hW₀o, haW₀, hε, hεr, hW₀t, hA1, hA0, hQ1, hQ0⟩ :=
    C.exists_quotients x₀ hq.1
  set φ := extChartAt (𝓡 3) x₀
  set R : PolarSpace × ℝ → PolarSpace := fun p =>
    (p.1.1, p.2 * p.1.2.1, Q (p.1.1, p.2 * p.1.2.1, A p.1)) with hR
  have hRs : ContDiff ℝ ∞ R := contDiff_fst.fst.prodMk ((contDiff_snd.mul
    contDiff_fst.snd.fst).prodMk (hQ.comp (contDiff_fst.fst.prodMk ((contDiff_snd.mul
      contDiff_fst.snd.fst).prodMk (hA.comp contDiff_fst)))))
  have hz0 : q₀.1 + q₀.2.1 • q₀.2.2 = q₀.1 := by rw [h0, zero_smul, add_zero]
  have hpair0 : chartPair x₀ q₀ = (φ.symm q₀.1, φ.symm q₀.1) :=
    Prod.ext rfl (congrArg φ.symm hz0)
  have hA00 : A q₀ = framedDirection x₀ τ (q₀.1, q₀.2.2) := by
    rw [← hA0 q₀.1 haW₀ q₀.2.2, ← h0]
  have hAne : A q₀ ≠ 0 := by
    rw [hA00]
    intro h'
    have h1 : tangentCoordChange (𝓡 3) x₀ (φ.symm q₀.1) (φ.symm q₀.1) q₀.2.2 = 0 :=
      (LinearEquiv.map_eq_zero_iff (τ (φ.symm q₀.1)).symm).1 h'
    have hx := φ.map_target hq.1
    have := tangentCoordChange_comp (I := 𝓡 3) (w := x₀) (x := φ.symm q₀.1) (y := x₀)
      (z := φ.symm q₀.1) (v := q₀.2.2) ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩
    rw [h1, map_zero, tangentCoordChange_self hx] at this
    exact hq.2.2.2.2 this.symm
  have hR00 : ∀ t, R (q₀, t) ∈ chartPairDomain x₀ U := fun t => by
    have e : (R (q₀, t)).1 + (R (q₀, t)).2.1 • (R (q₀, t)).2.2 = q₀.1 := by simp [R, h0]
    refine ⟨hq.1, ?_, hq.2.2.1, ?_, fun hv => hAne ?_⟩
    · show (R (q₀, t)).1 + _ ∈ φ.target
      rw [e]
      exact hq.1
    · show φ.symm ((R (q₀, t)).1 + _) ∈ U
      rw [e]
      exact hq.2.2.1
    · have hv' : Q (q₀.1, t * q₀.2.1, A q₀) = 0 := hv
      rw [h0, mul_zero] at hv'
      have h1 := hQ0 q₀.1 haW₀ (A q₀)
      rw [hv', hA0 q₀.1 haW₀ 0] at h1
      rw [← h1]
      simp only [framedDirection, map_zero]
      exact map_zero _
  have hc : ContinuousAt (fun q : PolarSpace => chartPair x₀ q) q₀ :=
    (contMDiffAt_chartPair hq.1 hq.2.1).continuousAt
  have hsmall : ∀ᶠ q : PolarSpace in 𝓝 q₀, ∀ t ∈ Icc (0 : ℝ) 1, ‖(t * q.2.1) • A q‖ < ε ∧
      R (q, t) ∈ chartPairDomain x₀ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      Filter.Eventually.and ?_ ?_
    · have hc : Continuous fun p : PolarSpace × ℝ => ‖(p.2 * p.1.2.1) • A p.1‖ :=
        ((continuous_snd.mul continuous_fst.snd.fst).smul (hA.continuous.comp continuous_fst)).norm
      exact (hc.tendsto (q₀, t)).eventually (gt_mem_nhds (by simpa [h0] using hε))
    · exact hRs.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_chartPairDomain x₀ hU).mem_nhds (hR00 t))
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ chartPairDomain x₀ U ∧ chartPair x₀ q ∈ C.segmentSet U ∧
      q.1 ∈ W₀ ∧ q.1 + q.2.1 • q.2.2 ∈ W₀ ∧ A q ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(t * q.2.1) • A q‖ < ε ∧ R (q, t) ∈ chartPairDomain x₀ U := by
    have hp : Continuous fun q : PolarSpace => q.1 + q.2.1 • q.2.2 := by fun_prop
    filter_upwards [(isOpen_chartPairDomain x₀ hU).mem_nhds hq,
      hc.preimage_mem_nhds ((isOpen_segmentSet hU).mem_nhds
        (show chartPair x₀ q₀ ∈ C.segmentSet U by
          rw [hpair0]; exact mem_segmentSet_self hq.2.2.1)),
      continuousAt_fst.preimage_mem_nhds (hW₀o.mem_nhds haW₀),
      hp.continuousAt.preimage_mem_nhds (hW₀o.mem_nhds (show q₀.1 + q₀.2.1 • q₀.2.2 ∈ W₀ by
        rwa [hz0])),
      hA.continuous.continuousAt.eventually_ne hAne, hsmall] with q h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 hev
  refine ⟨A, R, W, hA, hRs, hWo, hqW, fun q hq => (hW q hq).1, fun q t => ⟨rfl, rfl⟩,
    fun q hqW => ?_⟩
  obtain ⟨-, hseg, hz, hz', hne, ht⟩ := hW q hqW
  have hco : C.coord (chartPair x₀ q) = q.2.1 • A q := hA1 q.1 q.2.1 q.2.2 hz hz'
  refine ⟨hseg, hco, hne, fun h => ?_, fun t htI => ⟨(ht t htI).2, ?_⟩⟩
  · rw [← hA0 q.1 hz q.2.2, ← h]
  · obtain ⟨hsrc, hval⟩ := hQ1 q.1 hz (t * q.2.1) (A q) (ht t htI).1
    refine Prod.ext rfl ?_
    show φ.symm (q.1 + (t * q.2.1) • Q (q.1, t * q.2.1, A q)) =
      C.tip (φ.symm q.1, t • C.coord (chartPair x₀ q))
    rw [← hval, φ.left_inv hsrc, hco, smul_smul]

end Collar

end Gauge.AxelrodSinger

end
