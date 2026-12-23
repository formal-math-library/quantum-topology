/-
The image of moving curves under a local diffeomorphism of surfaces.
-/
import Canon.Published3.Knot.MovingCurves
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The image of moving curves under a local diffeomorphism

The singular moments of moving curves on a surface are defined by derivatives in the preferred
charts of the surface.  They do not depend on these charts: an injective local diffeomorphism of
surfaces, be it the identity of a surface with another system of preferred charts, carries each of
these moments to a moment of the same kind.

## Main definitions and results

* `Published3.MovingCurves.map`: the image of moving curves under a local diffeomorphism.
* `Published3.MovingCurves.isGenericAt_map_iff`, `Published3.MovingCurves.isCuspAt_map_iff`,
  `Published3.MovingCurves.isTangencyAt_map_iff`, `Published3.MovingCurves.isTripleAt_map_iff`,
  `Published3.MovingCurves.isInGeneralPosition_map_iff`: an injective local diffeomorphism preserves
  and reflects the singular moments and general position.
-/

open scoped Manifold ContDiff Topology

namespace Published3.MovingCurves

section Calculus

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {Ψ : E → E'} {f : ℝ → E} {s : ℝ}

/-- A smooth map is differentiable near the point. -/
theorem eventually_differentiableAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {x : V} (h : ContDiffAt ℝ ∞ g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

/-- The derivative of a smooth curve is smooth. -/
theorem contDiffAt_deriv (hf : ContDiffAt ℝ ∞ f s) : ContDiffAt ℝ ∞ (deriv f) s :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The first derivative of the image of a curve. -/
theorem deriv_comp_eventuallyEq (hΨ : ContDiffAt ℝ ∞ Ψ (f s)) (hf : ContDiffAt ℝ ∞ f s) :
    deriv (fun u => Ψ (f u)) =ᶠ[𝓝 s] fun u => fderiv ℝ Ψ (f u) (deriv f u) := by
  filter_upwards [hf.continuousAt.eventually (eventually_differentiableAt hΨ),
    eventually_differentiableAt hf] with u h1 h2
  exact (h1.hasFDerivAt.comp_hasDerivAt u h2.hasDerivAt).deriv

/-- The second derivative of the image of a curve. -/
theorem deriv_deriv_comp_eventuallyEq (hΨ : ContDiffAt ℝ ∞ Ψ (f s)) (hf : ContDiffAt ℝ ∞ f s) :
    deriv (deriv fun u => Ψ (f u)) =ᶠ[𝓝 s] fun u =>
      fderiv ℝ (fderiv ℝ Ψ) (f u) (deriv f u) (deriv f u) +
        fderiv ℝ Ψ (f u) (deriv (deriv f) u) := by
  refine (deriv_comp_eventuallyEq hΨ hf).deriv.trans ?_
  filter_upwards [hf.continuousAt.eventually (eventually_differentiableAt
    (hΨ.fderiv_right (m := ∞) (by simp))), eventually_differentiableAt hf,
    eventually_differentiableAt (contDiffAt_deriv hf)] with u h1 h2 h3
  exact ((h1.hasFDerivAt.comp_hasDerivAt u h2.hasDerivAt).clm_apply h3.hasDerivAt).deriv

/-- The third derivative of the image of a curve at a point where the first derivative vanishes. -/
theorem deriv_three_comp (hΨ : ContDiffAt ℝ ∞ Ψ (f s)) (hf : ContDiffAt ℝ ∞ f s)
    (h0 : deriv f s = 0) :
    deriv (deriv (deriv fun u => Ψ (f u))) s = fderiv ℝ Ψ (f s) (deriv (deriv (deriv f)) s) := by
  rw [(deriv_deriv_comp_eventuallyEq hΨ hf).deriv_eq]
  have hΨ1 := hΨ.fderiv_right (m := ∞) (by simp)
  have hΨ2 := hΨ1.fderiv_right (m := ∞) (by simp)
  have hf1 := contDiffAt_deriv hf
  have hf2 := contDiffAt_deriv hf1
  have d0 := (hf.differentiableAt (by simp)).hasDerivAt
  have d1 := (hf1.differentiableAt (by simp)).hasDerivAt
  have d2 := (hf2.differentiableAt (by simp)).hasDerivAt
  have e1 := (hΨ1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s d0
  have e2 := (hΨ2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s d0
  refine ((((e2.clm_apply d1).clm_apply d1).add (e1.clm_apply d2)).deriv).trans ?_
  simp [h0]

end Calculus

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'} {F F' : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [TopologicalSpace F'] [ChartedSpace H' F'] {ι : Type*}

/-- The image of moving curves under a local diffeomorphism of surfaces. -/
abbrev map [IsManifold J' ∞ F'] [T2Space F'] (h2 : Module.finrank ℝ E' = 2) (c : MovingCurves J F ι)
    {f : F → F'} (hf : IsLocalDiffeomorph J J' ∞ f) : MovingCurves J' F' ι where
  finrank_eq_two' := h2
  toFun t i s := f (c.toFun t i s)
  domain := c.domain
  ordConnected' := c.ordConnected'
  nontrivial' := c.nontrivial'
  contMDiff' i := hf.contMDiff.comp (c.contMDiff' i)
  interior' t ht i s hs := by
    have := c.isManifold
    exact ((hf _).isInteriorPoint_iff (by simp)).1 (c.interior' t ht i s hs)

section Coordinates

variable {c : MovingCurves J F ι} {f : F → F'} {t : ℝ}

/-- The moving curve through a point, in the preferred chart at its position. -/
noncomputable def coord (c : MovingCurves J F ι) (t : ℝ) (x : c.Point) (q : ℝ × ℝ) : E :=
  extChartAt J (c.pos t x) (c.toFun q.1 x.1 q.2)

/-- In the chart the motion is smooth in the time and the parameter together. -/
theorem contDiffAt_coord (x : c.Point) : ContDiffAt ℝ ∞ (coord c t x) (t, x.2) := by
  have := c.isManifold
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (coord c t x) (t, x.2) :=
    contMDiffAt_extChartAt.comp (t, (x.2 : ℝ)) (c.contMDiff' x.1 (t, x.2))
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at h1

/-- In the chart the motion is smooth in the parameter. -/
theorem contDiffAt_coord_param (x : c.Point) :
    ContDiffAt ℝ ∞ (fun s => coord c t x (t, s)) x.2 :=
  ContDiffAt.comp (x.2 : ℝ) (f := fun s => (t, s)) (contDiffAt_coord x)
    (contDiffAt_const.prodMk contDiffAt_id)

/-- In the chart the motion is smooth in the time. -/
theorem contDiffAt_coord_time (x : c.Point) :
    ContDiffAt ℝ ∞ (fun t' => coord c t x (t', x.2)) t :=
  ContDiffAt.comp t (f := fun t' => (t', (x.2 : ℝ))) (contDiffAt_coord x)
    (contDiffAt_id.prodMk contDiffAt_const)

/-- A local diffeomorphism in the preferred charts at an interior point. -/
theorem contDiffAt_written (hf : IsLocalDiffeomorph J J' ∞ f) {p : F} (hp : J.IsInteriorPoint p) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt J J' p f) (extChartAt J p p) :=
  ((contMDiffAt_iff.1 (hf.contMDiff p)).2).contDiffAt (range_mem_nhds_isInteriorPoint hp)

/-- The derivative of a local diffeomorphism at an interior point is invertible. -/
theorem bijective_fderiv_written [IsManifold J ∞ F] (hf : IsLocalDiffeomorph J J' ∞ f) {p : F}
    (hp : J.IsInteriorPoint p) :
    Function.Bijective (fderiv ℝ (writtenInExtChartAt J J' p f) (extChartAt J p p)) := by
  have h1 : fderiv ℝ (writtenInExtChartAt J J' p f) (extChartAt J p p) = mfderiv J J' f p := by
    rw [((hf p).mdifferentiableAt (by simp)).mfderiv,
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hp)]
  rw [h1]
  exact ((hf p).mfderivToContinuousLinearEquiv (by simp)).bijective

end Coordinates

section Map

variable [IsManifold J' ∞ F'] [T2Space F'] {h2 : Module.finrank ℝ E' = 2} {c : MovingCurves J F ι}
  {f : F → F'} {hf : IsLocalDiffeomorph J J' ∞ f} {t : ℝ}

/-- The image of the curves in the charts. -/
theorem coord_map (x : c.Point) : coord (map h2 c hf) t x =ᶠ[𝓝 (t, (x.2 : ℝ))]
    fun q => writtenInExtChartAt J J' (c.pos t x) f (coord c t x q) := by
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, (x.2 : ℝ)),
      c.toFun q.1 x.1 q.2 ∈ (extChartAt J (c.pos t x)).source :=
    (c.contMDiff' x.1).continuous.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := J) (c.pos t x))
  filter_upwards [h1] with q hq
  simp only [writtenInExtChartAt, coord, Function.comp_apply,
    (extChartAt J (c.pos t x)).left_inv hq]
  rfl

/-- The tangent vectors of the image. -/
theorem partialDeriv_zero_one (x : c.Point) (hx : J.IsInteriorPoint (c.pos t x)) :
    (map h2 c hf).partialDeriv 0 1 t x =
      fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f) (extChartAt J (c.pos t x) (c.pos t x))
        (c.partialDeriv 0 1 t x) := by
  have h1 := (coord_map (h2 := h2) (hf := hf) (t := t) x).comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
  simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_one]
  refine (Filter.EventuallyEq.deriv_eq h1).trans ?_
  exact (deriv_comp_eventuallyEq (contDiffAt_written hf hx) (contDiffAt_coord_param x)).self_of_nhds

/-- The velocities of the image. -/
theorem partialDeriv_one_zero (x : c.Point) (hx : J.IsInteriorPoint (c.pos t x)) :
    (map h2 c hf).partialDeriv 1 0 t x =
      fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f) (extChartAt J (c.pos t x) (c.pos t x))
        (c.partialDeriv 1 0 t x) := by
  have h1 := (coord_map (h2 := h2) (hf := hf) (t := t) x).comp_tendsto
    (g := fun t' => (t', (x.2 : ℝ))) (continuous_id.prodMk continuous_const).continuousAt
  simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_one]
  refine (Filter.EventuallyEq.deriv_eq h1).trans ?_
  exact (deriv_comp_eventuallyEq (contDiffAt_written hf hx) (contDiffAt_coord_time x)).self_of_nhds

/-- The second derivatives of the image. -/
theorem partialDeriv_zero_two (x : c.Point) (hx : J.IsInteriorPoint (c.pos t x)) :
    (map h2 c hf).partialDeriv 0 2 t x =
      fderiv ℝ (fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f))
        (extChartAt J (c.pos t x) (c.pos t x)) (c.partialDeriv 0 1 t x) (c.partialDeriv 0 1 t x) +
      fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f) (extChartAt J (c.pos t x) (c.pos t x))
        (c.partialDeriv 0 2 t x) := by
  have h1 := (coord_map (h2 := h2) (hf := hf) (t := t) x).comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
  simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ]
  refine (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.deriv h1)).trans ?_
  exact (deriv_deriv_comp_eventuallyEq (contDiffAt_written hf hx)
    (contDiffAt_coord_param x)).self_of_nhds

/-- The third derivative of the image at a point where the tangent vector vanishes. -/
theorem partialDeriv_zero_three (x : c.Point) (hx : J.IsInteriorPoint (c.pos t x))
    (h0 : c.partialDeriv 0 1 t x = 0) :
    (map h2 c hf).partialDeriv 0 3 t x =
      fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f) (extChartAt J (c.pos t x) (c.pos t x))
        (c.partialDeriv 0 3 t x) := by
  have h1 := (coord_map (h2 := h2) (hf := hf) (t := t) x).comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
  simp only [partialDeriv, iteratedDeriv_zero, iteratedDeriv_succ] at h0 ⊢
  refine (Filter.EventuallyEq.deriv_eq
    (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv h1))).trans ?_
  exact deriv_three_comp (contDiffAt_written hf hx) (contDiffAt_coord_param x) h0

/-- The mixed derivative of the image at a point where the tangent vector vanishes. -/
theorem partialDeriv_one_one (x : c.Point) (hx : J.IsInteriorPoint (c.pos t x))
    (h0 : c.partialDeriv 0 1 t x = 0) :
    (map h2 c hf).partialDeriv 1 1 t x =
      fderiv ℝ (writtenInExtChartAt J J' (c.pos t x) f) (extChartAt J (c.pos t x) (c.pos t x))
        (c.partialDeriv 1 1 t x) := by
  set Ψ := writtenInExtChartAt J J' (c.pos t x) f
  have hΨ := contDiffAt_written hf hx
  have hc := contDiffAt_coord (c := c) (t := t) x
  have h1 : ∀ᶠ t' in 𝓝 t, deriv (fun s => coord (map h2 c hf) t x (t', s)) x.2 =
      fderiv ℝ Ψ (coord c t x (t', x.2)) (deriv (fun s => coord c t x (t', s)) x.2) := by
    have h3 : Filter.Tendsto (fun t' => (t', (x.2 : ℝ))) (𝓝 t) (𝓝 (t, (x.2 : ℝ))) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [(coord_map (h2 := h2) (hf := hf) (t := t) x).curry_nhds,
      h3.eventually (eventually_differentiableAt hc),
      (contDiffAt_coord_time x).continuousAt.eventually (eventually_differentiableAt hΨ)]
      with t' h4 h5 h6
    rw [Filter.EventuallyEq.deriv_eq h4]
    have h7 : DifferentiableAt ℝ (fun s => coord c t x (t', s)) x.2 :=
      DifferentiableAt.comp (x.2 : ℝ) (f := fun s => (t', s)) h5
        ((differentiableAt_const _).prodMk differentiableAt_id)
    exact (h6.hasFDerivAt.comp_hasDerivAt (x.2 : ℝ) h7.hasDerivAt).deriv
  simp only [partialDeriv, iteratedDeriv_one] at h0 ⊢
  refine (Filter.EventuallyEq.deriv_eq h1).trans ?_
  have h2' : DifferentiableAt ℝ (fun t' => deriv (fun s => coord c t x (t', s)) x.2) t := by
    have h3 : (fun t' => deriv (fun s => coord c t x (t', s)) x.2) =ᶠ[𝓝 t]
        fun t' => fderiv ℝ (coord c t x) (t', x.2) (0, 1) := by
      have h3 : Filter.Tendsto (fun t' => (t', (x.2 : ℝ))) (𝓝 t) (𝓝 (t, (x.2 : ℝ))) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [h3.eventually (eventually_differentiableAt hc)] with t' h5
      exact (h5.hasFDerivAt.comp_hasDerivAt (x.2 : ℝ)
        ((hasDerivAt_const _ t').prodMk (hasDerivAt_id _))).deriv
    rw [h3.differentiableAt_iff]
    have h4 : DifferentiableAt ℝ (fderiv ℝ (coord c t x)) (t, (x.2 : ℝ)) :=
      (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    exact (DifferentiableAt.comp t (f := fun t' => (t', (x.2 : ℝ))) h4
      (differentiableAt_id.prodMk (differentiableAt_const _))).clm_apply (differentiableAt_const _)
  have h5 : DifferentiableAt ℝ (fderiv ℝ Ψ) (coord c t x (t, x.2)) :=
    (hΨ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h6 : DifferentiableAt ℝ (fun t' => coord c t x (t', x.2)) t :=
    (contDiffAt_coord_time x).differentiableAt (by simp)
  have h7 : deriv (fun s => coord c t x (t, s)) x.2 = 0 := h0
  have h8 := (HasFDerivAt.comp_hasDerivAt (f := fun t' => coord c t x (t', x.2)) t h5.hasFDerivAt
    h6.hasDerivAt).clm_apply h2'.hasDerivAt
  rw [h7, map_zero, zero_add] at h8
  exact h8.deriv

/-- An injective linear map preserves and reflects the independence of two vectors. -/
theorem linearIndependent_map_iff {L : E →L[ℝ] E'} (hL : Function.Injective L) (u v : E) :
    LinearIndependent ℝ ![L u, L v] ↔ LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun a b => ?_
  rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L hL]

variable (hinj : Function.Injective f) (ht : t ∈ Set.Icc (0 : ℝ) 1)

/-- The points of the curves lie in the interior of the surface. -/
theorem isInteriorPoint_pos (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : c.Point) :
    J.IsInteriorPoint (c.pos t x) :=
  c.interior' t ht x.1 x.2 x.2.2

include hinj in
/-- The image has the same double points. -/
theorem pos_map_iff (x y : c.Point) :
    (map h2 c hf).pos t x = (map h2 c hf).pos t y ↔ c.pos t x = c.pos t y :=
  hinj.eq_iff

include hinj in
/-- The image has the same triple points. -/
theorem hasNoTriplePoint_map_iff : (map h2 c hf).HasNoTriplePoint t ↔ c.HasNoTriplePoint t :=
  forall₃_congr fun x y z => by
    exact imp_congr (pos_map_iff hinj x y) (imp_congr (pos_map_iff hinj y z) Iff.rfl)

include ht in
/-- The tangent vectors of the image vanish at the same points. -/
theorem tangent_map_eq_zero_iff (x : c.Point) :
    (map h2 c hf).partialDeriv 0 1 t x = 0 ↔ c.partialDeriv 0 1 t x = 0 := by
  have := c.isManifold
  rw [partialDeriv_zero_one x (isInteriorPoint_pos ht x),
    map_eq_zero_iff _ (bijective_fderiv_written hf (isInteriorPoint_pos ht x)).1]

include hinj ht in
/-- The image has the same transversal double points. -/
theorem transversal_map_iff (P : c.Point → c.Point → Prop) :
    (∀ x y : c.Point, x ≠ y → (map h2 c hf).pos t x = (map h2 c hf).pos t y → P x y →
      LinearIndependent ℝ
        ![(map h2 c hf).partialDeriv 0 1 t x, (map h2 c hf).partialDeriv 0 1 t y]) ↔
    ∀ x y, x ≠ y → c.pos t x = c.pos t y → P x y →
      LinearIndependent ℝ ![c.partialDeriv 0 1 t x, c.partialDeriv 0 1 t y] := by
  have := c.isManifold
  refine forall₃_congr fun x y _ => ?_
  rw [pos_map_iff hinj]
  refine forall₂_congr fun h _ => ?_
  rw [partialDeriv_zero_one x (isInteriorPoint_pos ht x),
    partialDeriv_zero_one y (isInteriorPoint_pos ht y), ← h,
    linearIndependent_map_iff (bijective_fderiv_written hf (isInteriorPoint_pos ht x)).1]

include hinj ht in
/-- The image is generic at the same times. -/
theorem isGenericAt_map_iff : (map h2 c hf).IsGenericAt t ↔ c.IsGenericAt t := by
  have h1 := transversal_map_iff (h2 := h2) (c := c) (hf := hf) hinj ht fun _ _ => True
  simp only [true_imp_iff] at h1
  have h3 := fun x : c.Point => tangent_map_eq_zero_iff (h2 := h2) (hf := hf) ht x
  exact ⟨fun h => ⟨fun x => (h3 x).not.1 (h.tangent_ne_zero x), h1.1 h.transversal,
      (hasNoTriplePoint_map_iff hinj).1 h.hasNoTriplePoint⟩,
    fun h => ⟨fun x => (h3 x).not.2 (h.tangent_ne_zero x), h1.2 h.transversal,
      (hasNoTriplePoint_map_iff hinj).2 h.hasNoTriplePoint⟩⟩

include hinj ht in
/-- The image has the same cusps. -/
theorem isCuspAt_map_iff (x : c.Point) : (map h2 c hf).IsCuspAt t x ↔ c.IsCuspAt t x := by
  have := c.isManifold
  have hx := isInteriorPoint_pos ht x
  have hA := (bijective_fderiv_written hf hx).1
  have h1 := transversal_map_iff (h2 := h2) (c := c) (hf := hf) hinj ht fun _ _ => True
  simp only [true_imp_iff] at h1
  have h3 := fun y : c.Point => tangent_map_eq_zero_iff (h2 := h2) (hf := hf) ht y
  have h4 : c.partialDeriv 0 1 t x = 0 → (LinearIndependent ℝ
        ![(map h2 c hf).partialDeriv 0 2 t x, (map h2 c hf).partialDeriv 0 3 t x] ↔
      LinearIndependent ℝ ![c.partialDeriv 0 2 t x, c.partialDeriv 0 3 t x]) := fun h0 => by
    rw [partialDeriv_zero_two x hx, partialDeriv_zero_three x hx h0, h0, map_zero, zero_add,
      linearIndependent_map_iff hA]
  have h5 : c.partialDeriv 0 1 t x = 0 → (LinearIndependent ℝ
        ![(map h2 c hf).partialDeriv 0 2 t x, (map h2 c hf).partialDeriv 1 1 t x] ↔
      LinearIndependent ℝ ![c.partialDeriv 0 2 t x, c.partialDeriv 1 1 t x]) := fun h0 => by
    rw [partialDeriv_zero_two x hx, partialDeriv_one_one x hx h0, h0, map_zero, zero_add,
      linearIndependent_map_iff hA]
  constructor
  · intro h
    have h0 := (h3 x).1 ((h.tangent_eq_zero_iff x).2 rfl)
    exact ⟨fun y => (h3 y).symm.trans (h.tangent_eq_zero_iff y), (h4 h0).1 h.semicubical,
      (h5 h0).1 h.unfolds, h1.1 h.transversal, (hasNoTriplePoint_map_iff hinj).1 h.hasNoTriplePoint⟩
  · intro h
    have h0 := (h.tangent_eq_zero_iff x).2 rfl
    exact ⟨fun y => (h3 y).trans (h.tangent_eq_zero_iff y), (h4 h0).2 h.semicubical,
      (h5 h0).2 h.unfolds, h1.2 h.transversal, (hasNoTriplePoint_map_iff hinj).2 h.hasNoTriplePoint⟩

include hinj ht in
/-- The image has the same tangencies. -/
theorem isTangencyAt_map_iff (x y : c.Point) :
    (map h2 c hf).IsTangencyAt t x y ↔ c.IsTangencyAt t x y := by
  have := c.isManifold
  have hx := isInteriorPoint_pos ht x
  have hy := isInteriorPoint_pos ht y
  have hA := (bijective_fderiv_written hf hx).1
  have h1 := transversal_map_iff (h2 := h2) (c := c) (hf := hf) hinj ht fun z w => s(z, w) ≠ s(x, y)
  have h3 := fun z : c.Point => tangent_map_eq_zero_iff (h2 := h2) (hf := hf) ht z
  have h4 : c.pos t x = c.pos t y → ((∃ r : ℝ, (map h2 c hf).partialDeriv 0 1 t y =
        r • (map h2 c hf).partialDeriv 0 1 t x ∧ LinearIndependent ℝ
          ![(map h2 c hf).partialDeriv 0 1 t x, r ^ 2 • (map h2 c hf).partialDeriv 0 2 t x -
            (map h2 c hf).partialDeriv 0 2 t y]) ↔
      ∃ r : ℝ, c.partialDeriv 0 1 t y = r • c.partialDeriv 0 1 t x ∧ LinearIndependent ℝ
        ![c.partialDeriv 0 1 t x, r ^ 2 • c.partialDeriv 0 2 t x - c.partialDeriv 0 2 t y]) := by
    intro h
    refine exists_congr fun r => ?_
    rw [partialDeriv_zero_one x hx, partialDeriv_zero_one y hy, partialDeriv_zero_two x hx,
      partialDeriv_zero_two y hy, ← h, ← map_smul, hA.eq_iff]
    refine and_congr_right fun h4 => ?_
    rw [h4, ← linearIndependent_map_iff hA]
    refine Eq.to_iff (congrArg (fun w => LinearIndependent ℝ ![_, w]) ?_)
    simp only [map_smul, map_sub, smul_apply]
    module
  have h5 : c.pos t x = c.pos t y → (LinearIndependent ℝ ![(map h2 c hf).partialDeriv 0 1 t x,
        (map h2 c hf).partialDeriv 1 0 t x - (map h2 c hf).partialDeriv 1 0 t y] ↔
      LinearIndependent ℝ
        ![c.partialDeriv 0 1 t x, c.partialDeriv 1 0 t x - c.partialDeriv 1 0 t y]) := by
    intro h
    rw [partialDeriv_zero_one x hx, partialDeriv_one_zero x hx, partialDeriv_one_zero y hy, ← h,
      ← map_sub, linearIndependent_map_iff hA]
  constructor
  · intro h
    have h0 := (pos_map_iff hinj x y).1 h.pos_eq
    exact ⟨h.ne, h0, (h4 h0).1 h.simple, (h5 h0).1 h.passes,
      fun z => (h3 z).not.1 (h.tangent_ne_zero z), h1.1 h.transversal,
      (hasNoTriplePoint_map_iff hinj).1 h.hasNoTriplePoint⟩
  · intro h
    exact ⟨h.ne, (pos_map_iff hinj x y).2 h.pos_eq, (h4 h.pos_eq).2 h.simple,
      (h5 h.pos_eq).2 h.passes, fun z => (h3 z).not.2 (h.tangent_ne_zero z), h1.2 h.transversal,
      (hasNoTriplePoint_map_iff hinj).2 h.hasNoTriplePoint⟩

include hinj ht in
/-- The image passes through the same triple points. -/
theorem isTripleAt_map_iff (x y z : c.Point) :
    (map h2 c hf).IsTripleAt t x y z ↔ c.IsTripleAt t x y z := by
  have := c.isManifold
  have hA := bijective_fderiv_written hf (isInteriorPoint_pos ht x)
  have h1 := transversal_map_iff (h2 := h2) (c := c) (hf := hf) hinj ht fun _ _ => True
  simp only [true_imp_iff] at h1
  have h3 := fun z : c.Point => tangent_map_eq_zero_iff (h2 := h2) (hf := hf) ht z
  have h4 : c.pos t x = c.pos t y ∧ c.pos t y = c.pos t z →
      ((∀ u : E', ∃ w ∈ ({x, y, z} : Set c.Point), LinearIndependent ℝ
        ![(map h2 c hf).partialDeriv 0 1 t w, (map h2 c hf).partialDeriv 1 0 t w - u]) ↔
      ∀ u : E, ∃ w ∈ ({x, y, z} : Set c.Point),
        LinearIndependent ℝ ![c.partialDeriv 0 1 t w, c.partialDeriv 1 0 t w - u]) := by
    rintro ⟨hxy, hyz⟩
    have h5 : ∀ w ∈ ({x, y, z} : Set c.Point), c.pos t w = c.pos t x := by
      rintro w (rfl | rfl | rfl)
      exacts [rfl, hxy.symm, (hxy.trans hyz).symm]
    rw [hA.2.forall]
    refine forall_congr' fun u => exists_congr fun w => and_congr_right fun hw => ?_
    rw [partialDeriv_zero_one w (isInteriorPoint_pos ht w),
      partialDeriv_one_zero w (isInteriorPoint_pos ht w), h5 w hw, ← map_sub,
      linearIndependent_map_iff hA.1]
  have h5 := and_congr (pos_map_iff (h2 := h2) (hf := hf) (t := t) hinj x y)
    (pos_map_iff (h2 := h2) (hf := hf) (t := t) hinj y z)
  have h6 : (∀ x' y' z' : c.Point, x' ≠ y' → y' ≠ z' → x' ≠ z' →
        (map h2 c hf).pos t x' = (map h2 c hf).pos t y' →
        (map h2 c hf).pos t y' = (map h2 c hf).pos t z' →
        ({x', y', z'} : Set c.Point) = {x, y, z}) ↔
      ∀ x' y' z', x' ≠ y' → y' ≠ z' → x' ≠ z' → c.pos t x' = c.pos t y' →
        c.pos t y' = c.pos t z' → ({x', y', z'} : Set c.Point) = {x, y, z} := by
    simp only [pos_map_iff hinj]
  exact ⟨fun h => ⟨h.ne, h5.1 h.pos_eq, (h4 (h5.1 h.pos_eq)).1 h.passes,
      fun z => (h3 z).not.1 (h.tangent_ne_zero z), h1.1 h.transversal, h6.1 h.unique⟩,
    fun h => ⟨h.ne, h5.2 h.pos_eq, (h4 h.pos_eq).2 h.passes,
      fun z => (h3 z).not.2 (h.tangent_ne_zero z), h1.2 h.transversal, h6.2 h.unique⟩⟩

include hinj in
/-- Injective local diffeomorphisms preserve and reflect general position. -/
theorem isInGeneralPosition_map_iff :
    (map h2 c hf).IsInGeneralPosition ↔ c.IsInGeneralPosition := by
  refine forall₂_congr fun t ht => ?_
  exact or_congr (isGenericAt_map_iff hinj ht) (and_congr_right fun _ =>
    or_congr (exists_congr (isCuspAt_map_iff hinj ht)) (or_congr
      (exists₂_congr (isTangencyAt_map_iff hinj ht))
      (exists₂_congr fun x y => exists_congr (isTripleAt_map_iff hinj ht x y))))

end Map

end Published3.MovingCurves
