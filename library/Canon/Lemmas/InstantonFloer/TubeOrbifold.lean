/-
Orbifold charts of cone angle π from the tube charts of a surface in a four-space.
-/
import Canon.Lemmas.ComplementaryLemmas.ConeOrbifold.Basic
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Transition
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The orbifold of a tube

Around a point of a surface in a Euclidean four-space a tube chart, shrunk to `ℂ × ℂ` and composed
with the square in the normal coordinate, is an orbifold chart.  The cone form of the tube pulls
back to a smooth metric on each chart and the changes of coordinates lift over the square.

## Main definitions and results

* `InstantonFloer.TubeOrbifold.orbifold`: the charts of cone angle `π` around such a surface.
* `InstantonFloer.TubeOrbifold.metric_eq_pullback`: its forms pull back the cone form.
* `InstantonFloer.TubeOrbifold.exists_dist_chart_le`: its charts stay in the tube.
-/

open Metric Filter Set Function Module Topology Manifold Manifold.ConeTube
open scoped ContDiff

noncomputable section

namespace InstantonFloer

namespace TubeOrbifold

/-! ### The shrinking of `ℂ × ℂ` -/

/-- The coordinates on the first factor. -/
def planeCoords : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The diffeomorphism of `ℂ × ℂ` onto the ball of radius `ρ`, factor by factor. -/
def shrink (ρ : ℝ) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 2) × ℂ :=
  (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ (planeCoords q.1),
    OpenPartialHomeomorph.univBall (0 : ℂ) ρ q.2)

/-- Its inverse. -/
def unshrink (ρ : ℝ) (r : EuclideanSpace ℝ (Fin 2) × ℂ) : ℂ × ℂ :=
  (planeCoords.symm ((OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ).symm r.1),
    (OpenPartialHomeomorph.univBall (0 : ℂ) ρ).symm r.2)

variable {ρ : ℝ}

/-- The shrinking is smooth. -/
theorem contDiff_shrink (ρ : ℝ) : ContDiff ℝ ∞ (shrink ρ) :=
  (OpenPartialHomeomorph.contDiff_univBall.comp
    (planeCoords.toContinuousLinearEquiv.contDiff.comp contDiff_fst)).prodMk
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)

/-- The shrinking lands in the ball. -/
theorem shrink_mem (hρ : 0 < ρ) (q : ℂ × ℂ) : shrink ρ q ∈ ball 0 ρ := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same]
  constructor
  · simpa [shrink, OpenPartialHomeomorph.univBall_target _ hρ] using
      (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ).map_source
        (x := planeCoords q.1) (by simp)
  · simpa [shrink, OpenPartialHomeomorph.univBall_target _ hρ] using
      (OpenPartialHomeomorph.univBall (0 : ℂ) ρ).map_source (x := q.2) (by simp)

/-- The inverse undoes the shrinking. -/
theorem unshrink_shrink (ρ : ℝ) (q : ℂ × ℂ) : unshrink ρ (shrink ρ q) = q := by
  simp [unshrink, shrink]

/-- The shrinking undoes the inverse on the ball. -/
theorem shrink_unshrink (hρ : 0 < ρ) {r : EuclideanSpace ℝ (Fin 2) × ℂ} (hr : r ∈ ball 0 ρ) :
    shrink ρ (unshrink ρ r) = r := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hr
  unfold shrink unshrink
  rw [planeCoords.apply_symm_apply, OpenPartialHomeomorph.right_inv,
    OpenPartialHomeomorph.right_inv] <;> rw [OpenPartialHomeomorph.univBall_target _ hρ]
  exacts [hr.2, hr.1]

/-- The inverse is smooth on the ball. -/
theorem contDiffOn_unshrink (ρ : ℝ) : ContDiffOn ℝ ∞ (unshrink ρ) (ball 0 ρ) := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same]
  exact (planeCoords.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_fst.contDiffOn
      fun r hr => hr.1)).prodMk
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_snd.contDiffOn fun r hr => hr.2)

/-- The shrinking fixes the origin. -/
theorem shrink_zero (ρ : ℝ) : shrink ρ 0 = 0 := by simp [shrink]

/-- The shrinking is odd in the second coordinate. -/
theorem shrink_neg (hρ : 0 < ρ) (q : ℂ × ℂ) :
    shrink ρ (q.1, -q.2) = ((shrink ρ q).1, -(shrink ρ q).2) := by
  have e : ∀ x : ℂ, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x = ρ • (√(1 + ‖x‖ ^ 2))⁻¹ • x :=
    fun x => by
      rw [OpenPartialHomeomorph.univBall, dif_pos hρ]
      exact add_zero _
  simp [shrink, e]

/-- The shrinking is an open map. -/
theorem isOpenMap_shrink (ρ : ℝ) : IsOpenMap (shrink ρ) := by
  have h1 : IsOpenMap (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ) :=
    fun U hU => OpenPartialHomeomorph.isOpen_image_of_subset_source _ hU (by simp)
  have h2 : IsOpenMap (OpenPartialHomeomorph.univBall (0 : ℂ) ρ) :=
    fun U hU => OpenPartialHomeomorph.isOpen_image_of_subset_source _ hU (by simp)
  exact (h1.comp planeCoords.toHomeomorph.isOpenMap).prodMap h2

/-- The differential of the shrinking is injective. -/
theorem injective_fderiv_shrink (hρ : 0 < ρ) (q : ℂ × ℂ) :
    Injective (fderiv ℝ (shrink ρ) q) := by
  have h1 := (((contDiffOn_unshrink ρ).contDiffAt
    (isOpen_ball.mem_nhds (shrink_mem hρ q))).differentiableAt (by simp)).hasFDerivAt.comp q
    ((contDiff_shrink ρ).differentiable (by simp) q).hasFDerivAt
  have h2 : HasFDerivAt (unshrink ρ ∘ shrink ρ) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
    (hasFDerivAt_id q).congr_of_eventuallyEq (.of_forall fun p => unshrink_shrink ρ p)
  exact HasLeftInverse.injective ⟨fderiv ℝ (unshrink ρ) (shrink ρ q),
    fun v => congrArg (fun A : ℂ × ℂ →L[ℝ] ℂ × ℂ => A v) (h1.unique h2)⟩

/-! ### The charts -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p : E} {ε : ℝ}

/-- A radius at which a chart shows the cone term with the weight `1`. -/
def chartRadius (c : TubeChart 2 S p) (ε : ℝ) : ℝ := min (min c.radius (ε / 2)) 1 / 2

omit [FiniteDimensional ℝ E] in
/-- The radius is positive. -/
theorem chartRadius_pos (c : TubeChart 2 S p) (hε : 0 < ε) : 0 < chartRadius c ε :=
  half_pos (lt_min (lt_min c.radius_pos (half_pos hε)) one_pos)

omit [FiniteDimensional ℝ E] in
/-- Points of the small ball square into the domain, with the weight `1`. -/
theorem branchedSquare_mem (c : TubeChart 2 S p) (hε : 0 < ε)
    {r : EuclideanSpace ℝ (Fin 2) × ℂ} (hr : r ∈ ball 0 (chartRadius c ε)) :
    branchedSquare 2 r ∈ ball 0 c.radius ∧ ‖r.2‖ ^ 2 ≤ ε / 2 := by
  have hpos := chartRadius_pos c hε
  rw [mem_ball_zero_iff] at hr ⊢
  have h1 : chartRadius c ε ≤ c.radius ∧ chartRadius c ε ≤ ε / 2 ∧ chartRadius c ε ≤ 1 := by
    have := min_le_left (min c.radius (ε / 2)) 1
    have := min_le_right (min c.radius (ε / 2)) 1
    have := min_le_left c.radius (ε / 2)
    have := min_le_right c.radius (ε / 2)
    have hm : (0 : ℝ) < min (min c.radius (ε / 2)) 1 :=
      lt_min (lt_min c.radius_pos (half_pos hε)) one_pos
    refine ⟨?_, ?_, ?_⟩ <;> rw [chartRadius] <;> linarith
  have h2 : ‖r.2‖ < chartRadius c ε := (norm_snd_le r).trans_lt hr
  have h3 : ‖r.2‖ ^ 2 ≤ ‖r.2‖ := by nlinarith [norm_nonneg r.2]
  refine ⟨?_, by linarith⟩
  have h4 : ‖r.1‖ < chartRadius c ε := (norm_fst_le r).trans_lt hr
  rw [branchedSquare, Prod.norm_mk, norm_pow]
  exact max_lt (by linarith) (by linarith)

/-- The orbifold chart of a tube chart. -/
def chartMap (c : TubeChart 2 S p) (ε : ℝ) (q : ℂ × ℂ) : E :=
  c.map (branchedSquare 2 (shrink (chartRadius c ε) q))

/-- The form of a chart. -/
def chartForm (c : TubeChart 2 S p) (ε : ℝ) (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  (c.branchedForm (shrink (chartRadius c ε) q)).bilinearComp
    (fderiv ℝ (shrink (chartRadius c ε)) q) (fderiv ℝ (shrink (chartRadius c ε)) q)

/-- The charts are smooth. -/
theorem contDiff_chartMap (c : TubeChart 2 S p) (hε : 0 < ε) : ContDiff ℝ ∞ (chartMap c ε) :=
  contDiffOn_univ.1 ((c.contDiffOn_map.comp contDiff_branchedSquare.contDiffOn
    (mapsTo_preimage _ _)).comp (contDiff_shrink _).contDiffOn fun q _ =>
      (branchedSquare_mem c hε (shrink_mem (chartRadius_pos c hε) q)).1)

/-- The forms are smooth. -/
theorem contDiff_chartForm (c : TubeChart 2 S p) (hε : 0 < ε) : ContDiff ℝ ∞ (chartForm c ε) := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
  have hD : ∀ u, ContDiff ℝ ∞ fun q => fderiv ℝ (shrink (chartRadius c ε)) q u := fun u =>
    ((contDiff_shrink _).fderiv_right (by simp)).clm_apply contDiff_const
  exact ((contDiffOn_univ.1 (c.contDiffOn_branchedForm.comp (contDiff_shrink _).contDiffOn
    fun q _ => (branchedSquare_mem c hε (shrink_mem (chartRadius_pos c hε) q)).1)).clm_apply
      (hD v)).clm_apply (hD w)

omit [FiniteDimensional ℝ E] in
/-- A chart does not see the sign of the second coordinate. -/
theorem chartMap_neg (c : TubeChart 2 S p) (hε : 0 < ε) (q : ℂ × ℂ) :
    chartMap c ε (q.1, -q.2) = chartMap c ε q := by
  rw [chartMap, chartMap, shrink_neg (chartRadius_pos c hε)]
  simp [branchedSquare]

/-- A chart meets the surface in its first axis. -/
theorem chartMap_mem_iff (c : TubeChart 2 S p) (hc : IsClosed S) (hε : 0 < ε) (q : ℂ × ℂ) :
    chartMap c ε q ∈ S ↔ q.2 = 0 := by
  rw [chartMap, c.map_mem_iff hc (branchedSquare_mem c hε (shrink_mem (chartRadius_pos c hε) q)).1]
  show (shrink (chartRadius c ε) q).2 ^ 2 = 0 ↔ _
  rw [pow_eq_zero_iff two_ne_zero]
  refine ⟨fun h => ?_, fun h => by simp [shrink, h]⟩
  simpa [shrink] using
    congrArg (OpenPartialHomeomorph.univBall (0 : ℂ) (chartRadius c ε)).symm h

/-- Off the surface the form of a chart is the pullback of the cone form. -/
theorem chartForm_eq_pullback (c : TubeChart 2 S p) (hc : IsClosed S) (hε : 0 < ε) {q : ℂ × ℂ}
    (hq : q.2 ≠ 0) (v w : ℂ × ℂ) : chartForm c ε q v w =
      coneForm S ε (chartMap c ε q) (fderiv ℝ (chartMap c ε) q v)
        (fderiv ℝ (chartMap c ε) q w) := by
  have hm := branchedSquare_mem c hε (shrink_mem (chartRadius_pos c hε) q)
  have hne : (shrink (chartRadius c ε) q).2 ≠ 0 := fun h => by
    have h' : chartMap c ε q ∈ S := (c.map_mem_iff hc hm.1).2
      (show (shrink (chartRadius c ε) q).2 ^ 2 = 0 by rw [h]; simp)
    exact hq ((chartMap_mem_iff c hc hε q).1 h')
  have hd : fderiv ℝ (chartMap c ε) q =
      (fderiv ℝ (c.map ∘ branchedSquare 2) (shrink (chartRadius c ε) q)).comp
        (fderiv ℝ (shrink (chartRadius c ε)) q) :=
    fderiv_comp q (((c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hm.1)).differentiableAt
      (by simp)).comp _ (contDiff_branchedSquare.differentiable (by simp) _))
      ((contDiff_shrink _).differentiable (by simp) q)
  rw [chartForm, ContinuousLinearMap.bilinearComp_apply,
    c.branchedForm_eq_pullback hc hε hm.1 hm.2 hne, hd]
  rfl

/-- Reversing the second coordinate keeps the forms. -/
theorem chartForm_neg (c : TubeChart 2 S p) (hc : IsClosed S) (hε : 0 < ε) (q v w : ℂ × ℂ) :
    chartForm c ε (q.1, -q.2) (v.1, -v.2) (w.1, -w.2) = chartForm c ε q v w := by
  set σ : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (-ContinuousLinearMap.snd ℝ ℂ ℂ) with hσdef
  have hσ : ∀ u : ℂ × ℂ, σ u = (u.1, -u.2) := fun u => rfl
  have key : (fun q => chartForm c ε (σ q) (σ v) (σ w)) = fun q => chartForm c ε q v w := by
    refine Continuous.ext_on (dense_univ.prod (dense_compl_singleton (0 : ℂ)))
      ((((contDiff_chartForm c hε).continuous.comp σ.continuous).clm_apply
        continuous_const).clm_apply continuous_const)
      (((contDiff_chartForm c hε).continuous.clm_apply continuous_const).clm_apply
        continuous_const) ?_
    rintro q ⟨-, hq⟩
    have hd : ∀ u, fderiv ℝ (chartMap c ε) (σ q) (σ u) = fderiv ℝ (chartMap c ε) q u := by
      have h := ((contDiff_chartMap c hε).differentiable (by simp) (σ q)).hasFDerivAt.comp q
        σ.hasFDerivAt
      rw [show chartMap c ε ∘ σ = chartMap c ε from funext fun p => chartMap_neg c hε p] at h
      exact fun u => by rw [h.fderiv]; rfl
    show chartForm c ε (σ q) (σ v) (σ w) = chartForm c ε q v w
    rw [chartForm_eq_pullback c hc hε (q := σ q) (by simpa [hσ] using hq),
      chartForm_eq_pullback c hc hε (q := q) hq, hd, hd, hσ q, chartMap_neg c hε]
  exact congrFun key q

/-- The change of coordinates between two orbifold charts. -/
theorem exists_transition {p' : E} (c : TubeChart 2 S p) (c' : TubeChart 2 S p')
    (hc : IsClosed S) (hε : 0 < ε) {q q' : ℂ × ℂ} (e : chartMap c ε q = chartMap c' ε q') :
    ∃ U ∈ nhds q, ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧
      ∀ r ∈ U, chartMap c' ε (φ r) = chartMap c ε r ∧ HasFDerivAt φ (φ' r) r ∧
        ∀ v w, chartForm c' ε (φ r) (φ' r v) (φ' r w) = chartForm c ε r v w := by
  set ρ := chartRadius c ε
  set ρ' := chartRadius c' ε
  have hρ := chartRadius_pos c hε
  have hρ' := chartRadius_pos c' hε
  obtain ⟨W, ψ, hW, hqW, hψq, hψ, hspec⟩ := c.exists_branched_transition c' hc
    (branchedSquare_mem c hε (shrink_mem hρ q)).1 (branchedSquare_mem c' hε (shrink_mem hρ' q')).1 e
  set U := shrink ρ ⁻¹' (W ∩ ψ ⁻¹' ball 0 ρ') with hUdef
  have hU : IsOpen U := (hψ.continuousOn.isOpen_inter_preimage hW isOpen_ball).preimage
    (contDiff_shrink ρ).continuous
  let φ : ℂ × ℂ → ℂ × ℂ := fun r => unshrink ρ' (ψ (shrink ρ r))
  have hφ : ContDiffOn ℝ ∞ φ U :=
    (contDiffOn_unshrink ρ').comp (hψ.comp (contDiff_shrink ρ).contDiffOn fun r hr => hr.1)
      fun r hr => hr.2
  have heq : ∀ r ∈ U, chartMap c' ε (φ r) = chartMap c ε r := fun r hr => by
    show c'.map (branchedSquare 2 (shrink ρ' (unshrink ρ' (ψ (shrink ρ r))))) = _
    rw [shrink_unshrink hρ' hr.2]
    exact (hspec _ hr.1).2.2.1
  have hder : ∀ r ∈ U, HasFDerivAt φ (fderiv ℝ φ r) r := fun r hr =>
    ((hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨U, hU.mem_nhds ⟨hqW, ?_⟩, φ, fderiv ℝ φ, ?_, hφ, fun r hr =>
    ⟨heq r hr, hder r hr, fun v w => ?_⟩⟩
  · rw [mem_preimage, hψq]
    exact shrink_mem hρ' q'
  · show unshrink ρ' (ψ (shrink ρ q)) = q'
    rw [hψq, unshrink_shrink]
  · -- equal off the branch locus, hence everywhere
    have hL : ContinuousOn (fun r => chartForm c' ε (φ r) (fderiv ℝ φ r v) (fderiv ℝ φ r w)) U := by
      have hD := hφ.continuousOn_fderiv_of_isOpen hU (by simp)
      exact (((contDiff_chartForm c' hε).continuous.comp_continuousOn hφ.continuousOn).clm_apply
        (hD.clm_apply continuousOn_const)).clm_apply (hD.clm_apply continuousOn_const)
    have hR : Continuous fun r => chartForm c ε r v w :=
      ((contDiff_chartForm c hε).continuous.clm_apply continuous_const).clm_apply continuous_const
    refine EqOn.of_subset_closure (s := U ∩ univ ×ˢ {(0 : ℂ)}ᶜ) ?_ hL hR.continuousOn
      inter_subset_left ((dense_univ.prod (dense_compl_singleton 0)).open_subset_closure_inter hU)
      hr
    rintro x ⟨hx, -, hx2⟩
    have hne : (φ x).2 ≠ 0 := fun h => hx2 <| (chartMap_mem_iff c hc hε x).1 <| by
      rw [← heq x hx]; exact (chartMap_mem_iff c' hc hε _).2 h
    have hd : fderiv ℝ (chartMap c ε) x =
        (fderiv ℝ (chartMap c' ε) (φ x)).comp (fderiv ℝ φ x) := by
      have h : (fun r => chartMap c' ε (φ r)) =ᶠ[𝓝 x] chartMap c ε :=
        eventually_of_mem (hU.mem_nhds hx) heq
      rw [← h.fderiv_eq]
      exact fderiv_comp x ((contDiff_chartMap c' hε).differentiable (by simp) _)
        (hder x hx).differentiableAt
    show chartForm c' ε (φ x) _ _ = chartForm c ε x v w
    rw [chartForm_eq_pullback c' hc hε hne, chartForm_eq_pullback c hc hε hx2, heq x hx, hd]
    rfl

variable (hk : finrank ℝ E = 4) (hS : IsRegularZeroSet S) (hc : IsClosed S)

/-- A tube chart around a point of the surface. -/
def chartAtPoint (x : S) : TubeChart 2 S x.1 := (nonempty_tubeChart hS hk x.2).some

/-- **The orbifold charts of the cone form of a tube.** -/
def orbifold (hε : 0 < ε) : ComplementaryLemmas.ConeCharts E S where
  chart x := chartMap (chartAtPoint hk hS x) ε
  continuous_chart x := (contDiff_chartMap _ hε).continuous
  isOpenMap_chart x := fun O hO => by
    have hmap : chartMap (chartAtPoint hk hS x) ε = (chartAtPoint hk hS x).map ∘
        branchedSquare 2 ∘ shrink (chartRadius (chartAtPoint hk hS x) ε) := rfl
    rw [hmap, image_comp, image_comp]
    have hsq : IsOpenMap (branchedSquare 2) :=
      IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap
    refine (chartAtPoint hk hS x).isOpen_image (hsq _ (isOpenMap_shrink _ _ hO)) ?_
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    exact (branchedSquare_mem _ hε (shrink_mem (chartRadius_pos _ hε) q)).1
  chart_zero x := by
    simp [chartMap, shrink_zero, branchedSquare, TubeChart.map, TubeChart.base_zero]
  chart_eq_iff x q q' := by
    set c := chartAtPoint hk hS x
    have hρ := chartRadius_pos c hε
    have hm := fun q => (branchedSquare_mem c hε (shrink_mem hρ q)).1
    constructor
    · intro h
      have e := c.injOn (hm q) (hm q') h
      simp only [branchedSquare, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hz : shrink (chartRadius c ε) q = shrink (chartRadius c ε) q' ∨
          shrink (chartRadius c ε) q = shrink (chartRadius c ε) (q'.1, -q'.2) := by
        rw [shrink_neg hρ]
        exact (sq_eq_sq_iff_eq_or_eq_neg.1 e2).imp (Prod.ext e1) (Prod.ext e1)
      rcases hz with hz | hz <;> have hq := congrArg (unshrink (chartRadius c ε)) hz <;>
        rw [unshrink_shrink, unshrink_shrink] at hq <;> simp [hq]
    · rintro ⟨h1, h2⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
      · rw [Prod.ext (x := q) (y := q') h1 h]
      · rw [Prod.ext (x := q) (y := (q'.1, -q'.2)) h1 h, chartMap_neg c hε]
  chart_mem_iff x := chartMap_mem_iff _ hc hε
  metric x := chartForm (chartAtPoint hk hS x) ε
  contDiff_metric x := contDiff_chartForm _ hε
  metric_symm x q v w := (chartAtPoint hk hS x).branchedForm_symm _ _ _
  metric_pos x q v hv := (chartAtPoint hk hS x).branchedForm_pos
    (branchedSquare_mem _ hε (shrink_mem (chartRadius_pos _ hε) q)).1
    fun h => hv (injective_fderiv_shrink (chartRadius_pos _ hε) q (h.trans (map_zero _).symm))
  metric_invariant x := chartForm_neg _ hc hε
  exists_transition _ _ _ _ e := exists_transition _ _ hc hε e

/-- The charts are smooth. -/
theorem contDiff_orbifold_chart (hε : 0 < ε) (x : S) :
    ContDiff ℝ ∞ ((orbifold hk hS hc hε).chart x) := contDiff_chartMap _ hε

/-- The charts stay in the tube: each of their points is close to a point of the surface. -/
theorem exists_dist_chart_le (hε : 0 < ε) (x : S) (q : ℂ × ℂ) :
    ∃ y ∈ S, dist ((orbifold hk hS hc hε).chart x q) y ≤ ε / 2 := by
  set c := chartAtPoint hk hS x
  have hm := branchedSquare_mem c hε (shrink_mem (chartRadius_pos c hε) q)
  obtain ⟨y, hy, hd⟩ := hc.exists_infDist_eq_dist ⟨x.1, x.2⟩ ((orbifold hk hS hc hε).chart x q)
  refine ⟨y, hy, hd.symm.le.trans ((c.nearest_map hc hm.1).1.le.trans ?_)⟩
  rw [branchedSquare, norm_pow]
  exact hm.2

/-- The forms pull back the cone form. -/
theorem metric_eq_pullback (hε : 0 < ε) (x : S) {q : ℂ × ℂ} (hq : q.2 ≠ 0) (v w : ℂ × ℂ) :
    (orbifold hk hS hc hε).metric x q v w = coneForm S ε ((orbifold hk hS hc hε).chart x q)
      (fderiv ℝ ((orbifold hk hS hc hε).chart x) q v)
      (fderiv ℝ ((orbifold hk hS hc hε).chart x) q w) :=
  chartForm_eq_pullback _ hc hε hq v w

end TubeOrbifold

end InstantonFloer
