/-
The parametrisations of the model of a Dehn filling of a cusped hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.FermiHomeomorph
import Canon.Lemmas.Hyperbolic.PinchedFilling.MetricTransitions
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling
import Canon.Lemmas.Hyperbolic.PinchedFilling.SeamCollar
import Canon.Lemmas.Hyperbolic.TubeCoordinates

/-!
# Parametrisations of the model of a filled manifold

Let `D` be filling data for a complete hyperbolic structure on `X`: cusp charts `D.chart i` with
disjoint images, each adapted to a slope `w` of length `|w|`. The model `D.Model` is the core at
height `2` with a solid torus `D² × S¹` attached along each torus of height `2`. This file
parametrises the model by open subsets of three-space, in three ways.

For a cusp chart `C`, with `ê = w / |w|` (`CuspChart.dir`), `c = 2π / |w|` (`CuspChart.scale`),
second translation vector `(τ + i h) ê` (`CuspChart.shear`, `CuspChart.width`),
`R₀ = log (|w| / π)` (`CuspChart.outerRadius`) and `R₁ = R₀ - log 2` (`CuspChart.seamRadius`):

* `FillingData.paramThick`: the thick part, by horospherical coordinates of hyperbolic space:
  `y ↦ [horo⁻¹ y]`, on `FillingData.domThick`, the points over the part of the core below the
  tori of height `2`;
* `FillingData.paramTube i`: the tube of the `i`-th filled cusp, by tube coordinates `(r, x, y)`
  with `0 < r < R₀` (`FillingData.domTube i`): for `r ≤ R₁` the polar parametrisation
  `Tube.polar R₁ c τ h` of the solid torus (`paramTube_of_le`), for `r ≥ R₁` the point
  `[g • (ê (x + i y), e^{R₀ - r})]` of the cusp (`paramTube_eq_inl_proj`), the seam `r = R₁`
  being the torus of height `2`;
* `FillingData.paramCore i`: the core of the `i`-th solid torus, by horospherical coordinates
  through Fermi coordinates about the vertical axis, on `PinchedFilling.domCore ρ`, the tube of
  radius `ρ ≤ R₁` about the axis.

The main results: the three domains are open, each parametrisation is a local homeomorphism on
its domain (`isLocalHomeomorphOn_paramThick`, `isLocalHomeomorphOn_paramTube`,
`isLocalHomeomorphOn_paramCore`), and together they cover the model (`exists_param_eq`).

The tube is treated through the chart `FillingData.seamChart` of the model around the seam, the
two-sided collar built from the collars `FillingData.coreCollar` of the tori of height `2` in
the core and `FillingData.torusCollar` of the boundary tori in the solid tori; it is an open
embedding of the product of the line and the tori, and the parametrisation of the tube is this
chart in the coordinate across the seam and the two angles (`paramTube_eq_seamChart`).
-/

open Metric Set Topology Riemannian
open scoped NNReal

noncomputable section

namespace Hyperbolic

namespace PinchedFilling

/-- A map that agrees on an open set with a local homeomorphism on that set is a local
homeomorphism on it. -/
theorem isLocalHomeomorphOn_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} {s : Set X} (hs : IsOpen s) (hg : IsLocalHomeomorphOn g s) (h : EqOn f g s) :
    IsLocalHomeomorphOn f s := by
  refine IsLocalHomeomorphOn.mk f s fun x hx => ?_
  obtain ⟨e, hxe, rfl⟩ := hg x hx
  refine ⟨e.restrOpen s hs, ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hxe, hx⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hz
    exact h hz.2

/-- For a discrete space `ι`, the inclusion of a space as the slice over a point of `ι` is an
open embedding. -/
theorem isOpenEmbedding_prodMk {ι Y : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace Y] (i : ι) : IsOpenEmbedding fun y : Y => (i, y) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
    (fun y y' h => (Prod.mk.inj h).2) fun U hU => ?_
  have : (fun y : Y => (i, y)) '' U = ({i} : Set ι) ×ˢ U := by
    ext ⟨j, y⟩
    simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨y', hy', rfl, rfl⟩
      exact ⟨rfl, hy'⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, rfl, rfl⟩
  rw [this]
  exact (isOpen_discrete _).prod hU

/-- The change of coordinates from tube coordinates `(r, x, y)` to the radius and the two
angles `c (x - τ y / h)` and `2π y / h`. -/
def tubeCoordHomeomorph {c h : ℝ} (τ : ℝ) (hc : c ≠ 0) (hh : h ≠ 0) : E3 ≃ₜ ℝ × (ℝ × ℝ) where
  toFun y := (y 0, (c * (y 1 - τ * y 2 / h), 2 * Real.pi * y 2 / h))
  invFun p := !₂[p.1, p.2.1 / c + τ * (p.2.2 / (2 * Real.pi)), h * p.2.2 / (2 * Real.pi)]
  left_inv y := by
    have hpi := Real.pi_ne_zero
    ext i
    fin_cases i
    · simp
    · simp
      field_simp
      ring
    · simp
      field_simp
  right_inv p := by
    have hpi := Real.pi_ne_zero
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
      field_simp
      ring
    · simp
      field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The domain of the parametrisations of the cores of the solid tori: the horospherical
coordinates of the points at distance less than `ρ` from the vertical axis. -/
def domCore (ρ : ℝ) : Set E3 :=
  {y | ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ < ρ}

/-- The domain of the parametrisations of the cores is open. -/
theorem isOpen_domCore (ρ : ℝ) : IsOpen (domCore ρ) :=
  isOpen_lt (continuous_fst.comp (Tube.fermiHomeomorph.symm.continuous.comp
    UpperHalfSpace.horo.symm.continuous)).norm continuous_const

end PinchedFilling

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace CuspChart

variable (C : S.CuspChart)

/-- The unit vector `ê = w / |w|` in the direction of the slope of a cusp chart. -/
def dir : ℂ := C.w / ‖C.w‖

/-- The angular scale `c = 2π / |w|` of a cusp chart: the slope has length `|w|`, and the
meridian disc of the filling has cone angle `2π`. -/
def scale : ℝ := 2 * Real.pi / ‖C.w‖

/-- The shear `τ` of a cusp chart: the second translation vector is `(τ + i h) ê`. -/
def shear : ℝ := (C.v / C.dir).re

/-- The width `h` of a cusp chart: the second translation vector is `(τ + i h) ê`. -/
def width : ℝ := (C.v / C.dir).im

/-- The radius `R₀ = log (|w| / π)` of the tube of a cusp chart at which the height is one. -/
def outerRadius : ℝ := Real.log (‖C.w‖ / Real.pi)

/-- The radius `R₁ = R₀ - log 2` of the tube of a cusp chart at the seam, of height two. -/
def seamRadius : ℝ := C.outerRadius - Real.log 2

/-- The point of the torus under the point with tube coordinates `(r, x, y)`: its angles are
`c (x - τ y / h)` along the slope and `2π y / h` across. -/
def angles (y : E3) : Circle × Circle :=
  (Circle.exp (C.scale * (y 1 - C.shear * y 2 / C.width)),
    Circle.exp (2 * Real.pi * y 2 / C.width))

/-- The slope of a cusp chart has positive length. -/
theorem norm_w_pos : 0 < ‖C.w‖ :=
  norm_pos_iff.2 (C.linearIndependent.ne_zero 0)

/-- The direction of the slope is a unit vector. -/
theorem norm_dir : ‖C.dir‖ = 1 := by
  rw [dir, norm_div, Complex.norm_real, norm_norm, div_self C.norm_w_pos.ne']

/-- The direction of the slope is not zero. -/
theorem dir_ne_zero : C.dir ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [C.norm_dir]; exact one_ne_zero)

/-- The angular scale is positive. -/
theorem scale_pos : 0 < C.scale :=
  div_pos (by positivity) C.norm_w_pos

/-- The slope is `|w| ê`. -/
theorem w_eq : C.w = (‖C.w‖ : ℂ) * C.dir := by
  rw [dir, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 C.norm_w_pos.ne')]

/-- The second translation vector is `(τ + i h) ê`. -/
theorem v_eq : C.v = ((C.shear : ℂ) + C.width * Complex.I) * C.dir := by
  rw [shear, width, Complex.re_add_im, div_mul_cancel₀ _ C.dir_ne_zero]

/-- The width of a cusp chart is not zero: the two translation vectors are independent. -/
theorem width_ne_zero : C.width ≠ 0 := by
  intro h
  have hv := C.v_eq
  rw [h, Complex.ofReal_zero, zero_mul, add_zero] at hv
  have hw := C.w_eq
  have hL := C.norm_w_pos
  generalize ‖C.w‖ = L at hw hL
  have hli := LinearIndependent.pair_iff.1 C.linearIndependent (C.shear / L) (-1) (by
    rw [Complex.real_smul, Complex.real_smul, hv, hw, Complex.ofReal_div]
    have := Complex.ofReal_ne_zero.2 hL.ne'
    field_simp
    push_cast
    ring)
  linarith [hli.2]

/-- The angular scale in terms of the outer radius: `c = 2 e^{-R₀}`. -/
theorem scale_eq : C.scale = 2 * Real.exp (-C.outerRadius) := by
  rw [scale, outerRadius, Real.exp_neg, Real.exp_log (div_pos C.norm_w_pos Real.pi_pos)]
  field_simp

/-- The seam is at height two: `e^{R₀ - R₁} = 2`. -/
theorem exp_outerRadius_sub_seamRadius : Real.exp (C.outerRadius - C.seamRadius) = 2 := by
  rw [seamRadius, sub_sub_cancel, Real.exp_log two_pos]

/-- The outer radius is the seam radius plus `log 2`. -/
theorem outerRadius_eq : C.outerRadius = C.seamRadius + Real.log 2 := by
  rw [seamRadius, sub_add_cancel]

/-- The parametrisation of the cusp in tube coordinates: the point of height `t` over the
point of the torus with the angles of `(r, x, y)` is the class of `(ê (x + i y), t)`. -/
theorem apply_angles (y : E3) (t : Ici (1 : ℝ)) :
    C.E ((C.angles y).1, (C.angles y).2, t) =
      S.proj (C.g • UpperHalfSpace.mk (C.dir * ⟨y 1, y 2⟩) t (lt_of_lt_of_le one_pos t.2)) := by
  have h1 : C.scale * (y 1 - C.shear * y 2 / C.width) =
      2 * Real.pi * ((y 1 - C.shear * y 2 / C.width) / ‖C.w‖) := by
    rw [scale]
    ring
  have h2 : 2 * Real.pi * y 2 / C.width = 2 * Real.pi * (y 2 / C.width) := by ring
  rw [angles, h1, h2, C.apply_exp]
  congr 2
  refine UpperHalfSpace.ext ?_ rfl
  rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_z]
  have hh := Complex.ofReal_ne_zero.2 C.width_ne_zero
  have hy : (⟨y 1, y 2⟩ : ℂ) = (y 1 : ℂ) + (y 2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hw := C.w_eq
  have hL := C.norm_w_pos
  generalize ‖C.w‖ = L at hw hL ⊢
  have hL' := Complex.ofReal_ne_zero.2 hL.ne'
  rw [hy, hw, C.v_eq]
  push_cast
  field_simp
  ring

end CuspChart

namespace FillingData

variable {ι : Type} (D : S.FillingData ι)

/-- The collar of the seam in the core: the point of height `1 + e^{-s}` over the point `u` of
the torus of the `i`-th cusp. -/
def coreCollar (p : ℝ≥0 × (ι × (Circle × Circle))) : D.core 2 :=
  ⟨(D.chart p.2.1).E (p.2.2.1, p.2.2.2, PinchedFilling.rayCollar p.1),
    D.apply_mem_core_iff.2 (PinchedFilling.rayCollar_mem p.1).2⟩

/-- The collar of the seam in the solid tori: the point `(e^{-s} u₁, u₂)` of the `i`-th solid
torus. -/
def torusCollar (p : ℝ≥0 × (ι × (Circle × Circle))) : ι × (closedBall (0 : ℂ) 1 × Circle) :=
  (p.2.1, (PinchedFilling.discCollar (p.1, p.2.2.1), p.2.2.2))

/-- The collar in the core starts at the seam. -/
theorem coreCollar_zero (p : ι × (Circle × Circle)) : D.coreCollar (0, p) = D.seamCore p := by
  apply Subtype.ext
  show (D.chart p.1).E (p.2.1, p.2.2, PinchedFilling.rayCollar 0) = _
  rw [PinchedFilling.rayCollar_zero]
  rfl

omit [TopologicalSpace X] in
/-- The collar in the solid tori starts at the seam. -/
theorem torusCollar_zero (p : ι × (Circle × Circle)) : torusCollar (0, p) = seamTorus p := by
  simp only [torusCollar, seamTorus, Manifold3.torusToSolidTorus, PinchedFilling.discCollar_zero]

section Collars

omit [TopologicalSpace X] in
/-- The collar of the seam in the solid tori is an open embedding. -/
theorem isOpenEmbedding_torusCollar [TopologicalSpace ι] :
    IsOpenEmbedding (torusCollar (ι := ι)) := by
  let e : ℝ≥0 × (ι × (Circle × Circle)) ≃ₜ ι × ((ℝ≥0 × Circle) × Circle) :=
    { toFun := fun p => (p.2.1, ((p.1, p.2.2.1), p.2.2.2))
      invFun := fun q => (q.2.1.1, (q.1, (q.2.1.2, q.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpenEmbedding (Prod.map (id : ι → ι)
      (Prod.map PinchedFilling.discCollar (id : Circle → Circle))) :=
    IsOpenEmbedding.id.prodMap
      (PinchedFilling.isOpenEmbedding_discCollar.prodMap IsOpenEmbedding.id)
  exact h.comp e.isOpenEmbedding

/-- The part of the collar of the seam in the core over one cusp is an open embedding. -/
theorem isOpenEmbedding_coreCollar_slice (i : ι) :
    IsOpenEmbedding fun q : ℝ≥0 × (Circle × Circle) => D.coreCollar (q.1, (i, q.2)) := by
  have hκ : IsEmbedding fun q : ℝ≥0 × (Circle × Circle) =>
      ((q.2.1, q.2.2, PinchedFilling.rayCollar q.1) : Circle × Circle × Ici (1 : ℝ)) := by
    have h1 : IsEmbedding (Prod.map (id : Circle × Circle → Circle × Circle)
        PinchedFilling.rayCollar) :=
      IsEmbedding.id.prodMap PinchedFilling.isEmbedding_rayCollar
    exact ((Homeomorph.prodAssoc Circle Circle (Ici (1 : ℝ))).isEmbedding.comp h1).comp
      (Homeomorph.prodComm ℝ≥0 (Circle × Circle)).isEmbedding
  have hemb : IsEmbedding fun q : ℝ≥0 × (Circle × Circle) => D.coreCollar (q.1, (i, q.2)) :=
    ((D.chart i).isClosedEmbedding.isEmbedding.comp hκ).codRestrict _ _
  refine ⟨hemb, ?_⟩
  have hr : range (fun q : ℝ≥0 × (Circle × Circle) => D.coreCollar (q.1, (i, q.2))) =
      Subtype.val ⁻¹' ((D.chart i).E '' {q | 1 < (q.2.2 : ℝ)}) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, (PinchedFilling.rayCollar_mem q.1).1, rfl⟩
    · rintro ⟨q, hq, hqx⟩
      have h2 : (q.2.2 : ℝ) ≤ 2 := D.apply_mem_core_iff.1 (hqx ▸ x.2)
      obtain ⟨s, hs⟩ := PinchedFilling.exists_rayCollar_eq hq h2
      exact ⟨(s, (q.1, q.2.1)), Subtype.ext (by rw [← hqx]; show (D.chart i).E _ = _; rw [hs])⟩
  rw [hr]
  exact ((D.chart i).isOpen_image_setOf_lt le_rfl).preimage continuous_subtype_val

/-- The collar of the seam in the core is an open embedding. -/
theorem isOpenEmbedding_coreCollar [TopologicalSpace ι] [DiscreteTopology ι] :
    IsOpenEmbedding D.coreCollar := by
  let e : ℝ≥0 × (ι × (Circle × Circle)) ≃ₜ ι × (ℝ≥0 × (Circle × Circle)) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun q => (q.2.1, (q.1, q.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpenEmbedding fun q : ι × (ℝ≥0 × (Circle × Circle)) =>
      D.coreCollar (q.2.1, (q.1, q.2.2)) := by
    refine PinchedFilling.isOpenEmbedding_of_discrete
      (fun i => D.isOpenEmbedding_coreCollar_slice i)
      fun i j hij => Set.disjoint_left.2 ?_
    rintro x ⟨q, rfl⟩ ⟨q', hq'⟩
    exact hij (D.eq_of_apply_eq (congrArg Subtype.val hq')).1.symm
  exact h.comp e.isOpenEmbedding

end Collars

/-- The chart of the model around the seam: the two-sided collar of the tori of height `2`,
running into the core for negative times and into the solid tori for positive times. -/
def seamChart (p : ℝ × (ι × (Circle × Circle))) : D.Model :=
  GluedSpace.bicollar D.seamCore seamTorus D.coreCollar torusCollar p

/-- The chart around the seam is an open embedding. -/
theorem isOpenEmbedding_seamChart [TopologicalSpace ι] [DiscreteTopology ι] :
    IsOpenEmbedding D.seamChart :=
  GluedSpace.isOpenEmbedding_bicollar D.seamCore_injective seamTorus_injective
    D.isOpenEmbedding_coreCollar isOpenEmbedding_torusCollar D.coreCollar_zero torusCollar_zero

/-- For non-positive times the chart around the seam runs along the collar in the core. -/
theorem seamChart_of_nonpos {s : ℝ} (hs : s ≤ 0) (p : ι × (Circle × Circle)) :
    D.seamChart (s, p) =
      GluedSpace.inl D.seamCore seamTorus (D.coreCollar ((-s).toNNReal, p)) :=
  GluedSpace.bicollar_of_nonpos hs p

/-- For non-negative times the chart around the seam runs along the collar in the solid
tori. -/
theorem seamChart_of_nonneg {s : ℝ} (hs : 0 ≤ s) (p : ι × (Circle × Circle)) :
    D.seamChart (s, p) = GluedSpace.inr D.seamCore seamTorus (torusCollar (s.toNNReal, p)) :=
  GluedSpace.bicollar_of_nonneg D.coreCollar_zero torusCollar_zero hs p

/-- At time zero the chart around the seam is the seam. -/
theorem seamChart_zero (p : ι × (Circle × Circle)) :
    D.seamChart (0, p) = GluedSpace.inl D.seamCore seamTorus (D.seamCore p) :=
  GluedSpace.bicollar_zero D.coreCollar_zero p

/-- The point of height `t`, clamped to `[1, 2]`, over the point `u` of the torus of the `i`-th
cusp, as a point of the core at height `2`. -/
def cuspPoint (i : ι) (u : Circle × Circle) (t : ℝ) : D.core 2 :=
  ⟨(D.chart i).E (u.1, u.2, ⟨max 1 (min t 2), mem_Ici.2 (le_max_left _ _)⟩),
    D.apply_mem_core_iff.2 (max_le one_le_two (min_le_right _ _))⟩

/-- The parametrisation of the tube of the `i`-th filled cusp by tube coordinates `(r, x, y)`,
`r` being the distance from the core circle: inside the seam, `r ≤ R₁`, it is the polar
parametrisation of the solid torus, and outside the seam the point of height `e^{R₀ - r}` of the
cusp over the point of the torus with angles `c (x - τ y / h)` and `2π y / h`. -/
def paramTube (i : ι) (y : E3) : D.Model :=
  if y 0 ≤ (D.chart i).seamRadius then
    GluedSpace.inr D.seamCore seamTorus (i, Tube.polar (D.chart i).seamRadius (D.chart i).scale
      (D.chart i).shear (D.chart i).width y)
  else GluedSpace.inl D.seamCore seamTorus
    (D.cuspPoint i ((D.chart i).angles y) (Real.exp ((D.chart i).outerRadius - y 0)))

/-- The domain of the parametrisation of the tube of the `i`-th cusp: radii between `0` and
`R₀`. -/
def domTube (i : ι) : Set E3 :=
  {y | 0 < y 0 ∧ y 0 < (D.chart i).outerRadius}

/-- Inside the seam the parametrisation of the tube is the polar parametrisation of the solid
torus. -/
theorem paramTube_of_le {i : ι} {y : E3} (h : y 0 ≤ (D.chart i).seamRadius) :
    D.paramTube i y = GluedSpace.inr D.seamCore seamTorus (i, Tube.polar (D.chart i).seamRadius
      (D.chart i).scale (D.chart i).shear (D.chart i).width y) :=
  if_pos h

/-- Outside the seam the parametrisation of the tube is the parametrisation of the cusp. -/
theorem paramTube_of_gt {i : ι} {y : E3} (h : (D.chart i).seamRadius < y 0) :
    D.paramTube i y = GluedSpace.inl D.seamCore seamTorus
      (D.cuspPoint i ((D.chart i).angles y) (Real.exp ((D.chart i).outerRadius - y 0))) :=
  if_neg (not_le.2 h)

/-- The parametrisation of the tube is the chart around the seam in the coordinate across the
seam and the angles. -/
theorem paramTube_eq_seamChart {i : ι} (hR : 0 < (D.chart i).seamRadius) {y : E3}
    (hy : y ∈ D.domTube i) :
    D.paramTube i y = D.seamChart
      (PinchedFilling.seamCoord (D.chart i).seamRadius (y 0), (i, (D.chart i).angles y)) := by
  obtain ⟨h0, h1⟩ := hy
  have hR₀ := (D.chart i).outerRadius_eq
  rw [hR₀] at h1
  rcases le_or_gt (y 0) (D.chart i).seamRadius with h | h
  · have hs := PinchedFilling.seamCoord_nonneg h0 h
    rw [D.paramTube_of_le h, D.seamChart_of_nonneg hs]
    congr 1
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    show ((Set.projIcc (0 : ℝ) 1 zero_le_one (y 0 / (D.chart i).seamRadius) : ℝ) : ℂ) * _ =
      ((Real.exp (-((PinchedFilling.seamCoord (D.chart i).seamRadius (y 0)).toNNReal : ℝ)) : ℝ) : ℂ)
        * _
    rw [Real.coe_toNNReal _ hs, PinchedFilling.seamCoord_of_le h0 h, Real.exp_neg,
      Real.exp_log (div_pos hR h0), inv_div,
      Set.projIcc_of_mem zero_le_one ⟨(div_pos h0 hR).le, (div_le_one hR).2 h⟩]
    rfl
  · have hs := PinchedFilling.seamCoord_nonpos hR h.le h1
    have h2 : Real.exp (-Real.log 2) < Real.exp ((D.chart i).seamRadius - y 0) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log two_pos] at h2
    have h3 : Real.exp ((D.chart i).seamRadius - y 0) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    have h4 : Real.exp ((D.chart i).outerRadius - y 0) =
        2 * Real.exp ((D.chart i).seamRadius - y 0) := by
      rw [hR₀, add_sub_right_comm, Real.exp_add, Real.exp_log two_pos, mul_comm]
    rw [D.paramTube_of_gt h, D.seamChart_of_nonpos hs]
    congr 1
    refine Subtype.ext ?_
    show (D.chart i).E (_, _, _) = (D.chart i).E (_, _, _)
    congr 3
    refine Subtype.ext ?_
    show max 1 (min (Real.exp ((D.chart i).outerRadius - y 0)) 2) =
      1 + Real.exp (-((-PinchedFilling.seamCoord (D.chart i).seamRadius (y 0)).toNNReal : ℝ))
    rw [Real.coe_toNNReal _ (neg_nonneg.2 hs), neg_neg, PinchedFilling.seamCoord_of_ge hR h.le,
      Real.exp_log (by linarith), h4, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-! ### The tube -/

section Tube

/-- The domain of the parametrisation of a tube is open. -/
theorem isOpen_domTube (i : ι) : IsOpen (D.domTube i) :=
  (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- The coordinate across the seam and the angles form a local homeomorphism from the domain
of tube coordinates to the product of the line and the tori. -/
theorem isLocalHomeomorphOn_seamCoord_angles (i : ι) (hR : 0 < (D.chart i).seamRadius) :
    IsLocalHomeomorphOn (fun y : E3 =>
      (PinchedFilling.seamCoord (D.chart i).seamRadius (y 0), (i, (D.chart i).angles y)))
      (D.domTube i) := by
  have h1 : IsLocalHomeomorphOn
      (fun p : ℝ × (ℝ × ℝ) => (PinchedFilling.seamCoord (D.chart i).seamRadius p.1, p.2))
      (Ioo 0 ((D.chart i).seamRadius + Real.log 2) ×ˢ univ) :=
    fun _ hp => ⟨(PinchedFilling.seamPartialHomeomorph hR).prod
      (OpenPartialHomeomorph.refl (ℝ × ℝ)), hp, rfl⟩
  have h2 : IsLocalHomeomorph fun p : ℝ × (ℝ × ℝ) =>
      (p.1, ((i, (Circle.exp p.2.1, Circle.exp p.2.2)) : ι × (Circle × Circle))) :=
    PinchedFilling.isLocalHomeomorph_prodMap (Homeomorph.refl ℝ).isLocalHomeomorph
      ((PinchedFilling.isOpenEmbedding_prodMk i).isLocalHomeomorph.comp
        (PinchedFilling.isLocalHomeomorph_prodMap isLocalHomeomorph_circleExp
          isLocalHomeomorph_circleExp))
  have h3 := (PinchedFilling.tubeCoordHomeomorph (D.chart i).shear (D.chart i).scale_pos.ne'
    (D.chart i).width_ne_zero).isLocalHomeomorph.isLocalHomeomorphOn (s := D.domTube i)
  refine (h2.isLocalHomeomorphOn (s := univ)).comp (h1.comp h3 fun y hy => ?_) (mapsTo_univ _ _)
  rw [domTube, (D.chart i).outerRadius_eq] at hy
  exact ⟨hy, mem_univ _⟩

/-- The parametrisation of a tube is a local homeomorphism on its domain. -/
theorem isLocalHomeomorphOn_paramTube (i : ι) (hR : 0 < (D.chart i).seamRadius) :
    IsLocalHomeomorphOn (D.paramTube i) (D.domTube i) :=
  PinchedFilling.isLocalHomeomorphOn_congr (D.isOpen_domTube i)
    ((D.isOpenEmbedding_seamChart.isLocalHomeomorph.isLocalHomeomorphOn).comp
      (D.isLocalHomeomorphOn_seamCoord_angles i hR) (mapsTo_univ _ _))
    fun _ hy => D.paramTube_eq_seamChart hR hy

end Tube

/-! ### The thick part -/

section Thick

open Classical in
/-- The class in the model of a point of the core at height `2`. For the points of `X` outside
the core the value is a point of the core circle of a solid torus; it is not used. -/
def ofCore (x : X) : D.Model :=
  if h : x ∈ D.core 2 then GluedSpace.inl D.seamCore seamTorus ⟨x, h⟩
  else GluedSpace.inr D.seamCore seamTorus
    (Classical.choose (not_forall.1 h), (⟨0, mem_closedBall_self zero_le_one⟩, 1))

/-- The class in the model of a point of the core at height `2`. -/
theorem ofCore_of_mem {x : X} (h : x ∈ D.core 2) :
    D.ofCore x = GluedSpace.inl D.seamCore seamTorus ⟨x, h⟩ :=
  dif_pos h

/-- The parametrisation of the thick part of the model by horospherical coordinates of
hyperbolic space: the point `y` goes to the class of `horo⁻¹ y`. -/
def paramThick (y : E3) : D.Model :=
  D.ofCore (S.proj (UpperHalfSpace.horo.symm y))

/-- The part of `X` strictly below the height `2` in the cusps: the core at height `2` without
the tori of height `2`. -/
def thick : Set X :=
  {x | ∀ i, x ∉ (D.chart i).E '' {q | 2 ≤ (q.2.2 : ℝ)}}

/-- The domain of the parametrisation of the thick part: the points over the complement of the
parts of height at least `2` of the cusps. -/
def domThick : Set E3 :=
  {y | S.proj (UpperHalfSpace.horo.symm y) ∈ D.thick}

/-- The thick part lies in the core at height `2`. -/
theorem thick_subset_core : D.thick ⊆ D.core 2 := by
  intro x hx i hi
  obtain ⟨q, hq, rfl⟩ := hi
  have hq' : 2 ≤ (q.2.2 : ℝ) := le_of_lt hq
  exact hx i ⟨q, hq', rfl⟩

/-- On its domain the parametrisation of the thick part is the projection. -/
theorem paramThick_of_mem {y : E3} (h : S.proj (UpperHalfSpace.horo.symm y) ∈ D.core 2) :
    D.paramThick y = GluedSpace.inl D.seamCore seamTorus ⟨_, h⟩ :=
  D.ofCore_of_mem h

/-- The thick part is open. -/
theorem isOpen_thick [Finite ι] : IsOpen D.thick := by
  have : D.thick = ⋂ i, ((D.chart i).E '' {q | 2 ≤ (q.2.2 : ℝ)})ᶜ := by
    ext x
    simp [thick]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_compl_iff.2 ?_
  refine (D.chart i).isClosedEmbedding.isClosedMap _ ?_
  exact isClosed_le continuous_const
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-- The domain of the parametrisation of the thick part is open. -/
theorem isOpen_domThick [Finite ι] : IsOpen D.domThick :=
  D.isOpen_thick.preimage (S.proj_continuous.comp UpperHalfSpace.horo.symm.continuous)

variable [TopologicalSpace ι]

/-- The inclusion of the thick part into the glued space is an open embedding. -/
theorem isOpenEmbedding_inl_thick [Finite ι] :
    IsOpenEmbedding fun x : D.thick =>
      GluedSpace.inl D.seamCore (seamTorus (ι := ι)) ⟨x.1, D.thick_subset_core x.2⟩ := by
  have hinj := GluedSpace.inl_injective D.seamCore_injective (seamTorus_injective (ι := ι))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact GluedSpace.continuous_inl.comp (Continuous.subtype_mk continuous_subtype_val _)
  · exact fun x x' h => Subtype.ext (congrArg (Subtype.val : D.core 2 → X) (hinj h))
  · intro W hW
    have himg : (fun x : D.thick =>
        GluedSpace.inl D.seamCore (seamTorus (ι := ι)) ⟨x.1, D.thick_subset_core x.2⟩) '' W =
        GluedSpace.inl D.seamCore seamTorus ''
          ((Subtype.val : D.core 2 → X) ⁻¹' ((Subtype.val : D.thick → X) '' W)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨w, hw, hwx⟩, rfl⟩
        exact ⟨w, hw, congrArg _ (Subtype.ext hwx)⟩
    rw [himg]
    refine GluedSpace.isOpen_iff.2 ⟨?_, ?_⟩
    · rw [preimage_image_eq _ hinj]
      exact (D.isOpen_thick.isOpenMap_subtype_val W hW).preimage continuous_subtype_val
    · convert isOpen_empty
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨x, ⟨w, -, hwx⟩, hz⟩
      obtain ⟨n, hn, -⟩ :=
        (GluedSpace.inl_eq_inr_iff D.seamCore_injective seamTorus_injective).1 hz
      refine w.2 n.1 ⟨(n.2.1, n.2.2, rayTwo), ?_, ?_⟩
      · show (2 : ℝ) ≤ 2
        exact le_rfl
      · rw [hwx, hn]
        rfl

/-- The inclusion of the thick part into the model is a local homeomorphism. -/
theorem isLocalHomeomorphOn_ofCore [Finite ι] : IsLocalHomeomorphOn D.ofCore D.thick := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  refine ⟨D.thick, D.isOpen_thick.mem_nhds hx, ?_⟩
  have hj : D.thick.domRestrict D.ofCore = fun x : D.thick =>
      GluedSpace.inl D.seamCore (seamTorus (ι := ι)) ⟨x.1, D.thick_subset_core x.2⟩ := by
    funext x
    exact D.ofCore_of_mem _
  rw [hj]
  exact D.isOpenEmbedding_inl_thick

/-- The parametrisation of the thick part is a local homeomorphism on its domain. -/
theorem isLocalHomeomorphOn_paramThick [Finite ι] :
    IsLocalHomeomorphOn D.paramThick D.domThick :=
  D.isLocalHomeomorphOn_ofCore.comp
    ((S.proj_isCoveringMap.isLocalHomeomorph.comp
      UpperHalfSpace.horo.symm.isLocalHomeomorph).isLocalHomeomorphOn (s := D.domThick))
    fun _ hy => hy

end Thick

/-! ### The cores of the solid tori -/

section Core

/-- The parametrisation of the core of the `i`-th solid torus by horospherical coordinates of
hyperbolic space, through Fermi coordinates about the vertical axis. -/
def paramCore (i : ι) (y : E3) : D.Model :=
  GluedSpace.inr D.seamCore seamTorus (i, Tube.core (D.chart i).seamRadius (D.chart i).scale
    (D.chart i).shear (D.chart i).width
    (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)))

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- The inclusion of the open solid torus over a cusp into the glued space is an open
embedding. -/
theorem isOpenEmbedding_inr_ball (i : ι) :
    IsOpenEmbedding fun q : {q : closedBall (0 : ℂ) 1 × Circle // ‖(q.1 : ℂ)‖ < 1} =>
      GluedSpace.inr D.seamCore (seamTorus (ι := ι)) (i, q.1) := by
  have hinj := GluedSpace.inr_injective D.seamCore_injective (seamTorus_injective (ι := ι))
  have ho : IsOpen {q : closedBall (0 : ℂ) 1 × Circle | ‖(q.1 : ℂ)‖ < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact GluedSpace.continuous_inr.comp (continuous_const.prodMk continuous_subtype_val)
  · exact fun q q' h => Subtype.ext (Prod.mk.inj (hinj h)).2
  · intro W hW
    have himg : (fun q : {q : closedBall (0 : ℂ) 1 × Circle // ‖(q.1 : ℂ)‖ < 1} =>
        GluedSpace.inr D.seamCore (seamTorus (ι := ι)) (i, q.1)) '' W =
        GluedSpace.inr D.seamCore seamTorus '' (({i} : Set ι) ×ˢ (Subtype.val '' W)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(i, w.1), ⟨mem_singleton i, w, hw, rfl⟩, rfl⟩
      · rintro ⟨⟨j, q⟩, ⟨hj, w, hw, hwq⟩, rfl⟩
        have hj' : j = i := hj
        have hwq' : w.1 = q := hwq
        subst hj' hwq'
        exact ⟨w, hw, rfl⟩
    rw [himg]
    refine GluedSpace.isOpen_iff.2 ⟨?_, ?_⟩
    · convert isOpen_empty
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨j, q⟩, ⟨-, w, -, hwq⟩, hx⟩
      have hwq' : w.1 = q := hwq
      obtain ⟨n, -, hn⟩ :=
        (GluedSpace.inl_eq_inr_iff D.seamCore_injective seamTorus_injective).1 hx.symm
      have h1 : ‖(q.1 : ℂ)‖ = 1 := by
        have : q = Manifold3.torusToSolidTorus n.2 := (Prod.mk.inj hn).2
        rw [this]
        exact n.2.1.norm_coe
      have h2 : ‖(q.1 : ℂ)‖ < 1 := hwq' ▸ w.2
      exact absurd h1 h2.ne
    · rw [preimage_image_eq _ hinj]
      exact (isOpen_discrete _).prod (ho.isOpenMap_subtype_val W hW)

/-- The inclusion of a solid torus into the model is a local homeomorphism off its boundary. -/
theorem isLocalHomeomorphOn_inr (i : ι) :
    IsLocalHomeomorphOn (fun q : closedBall (0 : ℂ) 1 × Circle =>
      (GluedSpace.inr D.seamCore seamTorus (i, q) : D.Model)) {q | ‖(q.1 : ℂ)‖ < 1} := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro q hq
  have ho : IsOpen {q : closedBall (0 : ℂ) 1 × Circle | ‖(q.1 : ℂ)‖ < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const
  exact ⟨_, ho.mem_nhds hq, D.isOpenEmbedding_inr_ball i⟩

/-- The parametrisation of the core of a solid torus is a local homeomorphism on the tube of
radius `ρ` about the axis, when `ρ` is at most the radius of the seam. -/
theorem isLocalHomeomorphOn_paramCore (i : ι) (hR : 0 < (D.chart i).seamRadius) {ρ : ℝ}
    (hρ : ρ ≤ (D.chart i).seamRadius) :
    IsLocalHomeomorphOn (D.paramCore i) (PinchedFilling.domCore ρ) := by
  have h1 : IsLocalHomeomorphOn
      (fun y : E3 => Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y))
      (PinchedFilling.domCore ρ) :=
    (UpperHalfSpace.horo.symm.trans Tube.fermiHomeomorph.symm).isLocalHomeomorph.isLocalHomeomorphOn
  have h2 := Tube.isLocalHomeomorphOn_core (τ := (D.chart i).shear) hR
    (D.chart i).scale_pos.ne' (D.chart i).width_ne_zero
  refine (D.isLocalHomeomorphOn_inr i).comp (h2.comp h1 fun y hy => lt_of_lt_of_le hy hρ)
    fun y hy => ?_
  show ‖((Tube.core _ _ _ _ _).1 : ℂ)‖ < 1
  have hy' : ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)).1‖ <
      (D.chart i).seamRadius := lt_of_lt_of_le hy hρ
  rw [Tube.norm_core_fst hR hy'.le]
  exact (div_lt_one hR).2 hy'

end Core

/-! ### The parametrisation of the tube in the coordinates of the cusp -/

section Formulas

/-- The point of height `e^{R₀ - r}` over the angles of `(r, x, y)`, for `r` between the seam
and the outer radius, is the class of the point with horospherical coordinates
`cuspAffine ê R₀ (r, x, y)` in the coordinate of the cusp. -/
theorem coe_cuspPoint {i : ι} {y : E3} (h : (D.chart i).seamRadius ≤ y 0)
    (h' : y 0 ≤ (D.chart i).outerRadius) :
    (D.cuspPoint i ((D.chart i).angles y) (Real.exp ((D.chart i).outerRadius - y 0)) : X) =
      S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
        (PinchedFilling.cuspAffine (D.chart i).dir (D.chart i).outerRadius y)) := by
  have h1 : 1 ≤ Real.exp ((D.chart i).outerRadius - y 0) := Real.one_le_exp (by linarith)
  have h2 : Real.exp ((D.chart i).outerRadius - y 0) ≤ 2 := by
    rw [← (D.chart i).exp_outerRadius_sub_seamRadius]
    exact Real.exp_le_exp.2 (by linarith)
  show (D.chart i).E (_, _, _) = _
  rw [(D.chart i).apply_angles, PinchedFilling.horo_symm_cuspAffine]
  congr 2
  refine UpperHalfSpace.ext rfl ?_
  show max 1 (min (Real.exp ((D.chart i).outerRadius - y 0)) 2) = _
  rw [min_eq_left h2, max_eq_right h1, UpperHalfSpace.mk_t]

/-- The points of the tube on and outside the seam lie in the core at height `2`. -/
theorem proj_cuspAffine_mem_core {i : ι} {y : E3} (h : (D.chart i).seamRadius ≤ y 0)
    (h' : y 0 ≤ (D.chart i).outerRadius) :
    S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
      (PinchedFilling.cuspAffine (D.chart i).dir (D.chart i).outerRadius y)) ∈ D.core 2 := by
  rw [← D.coe_cuspPoint h h']
  exact Subtype.coe_prop _

/-- On the seam the parametrisation of the tube is the attaching map of the torus. -/
theorem paramTube_of_eq {i : ι} (hR : 0 < (D.chart i).seamRadius) {y : E3}
    (h : y 0 = (D.chart i).seamRadius) :
    D.paramTube i y =
      GluedSpace.inl D.seamCore seamTorus (D.seamCore (i, (D.chart i).angles y)) := by
  have hy : y ∈ D.domTube i := by
    refine ⟨h ▸ hR, ?_⟩
    rw [h, (D.chart i).outerRadius_eq]
    linarith [Real.log_pos one_lt_two]
  rw [D.paramTube_eq_seamChart hR hy, h, PinchedFilling.seamCoord_of_le hR le_rfl,
    div_self hR.ne', Real.log_one, D.seamChart_zero]

/-- On and outside the seam the parametrisation of the tube is the parametrisation of the
cusp. -/
theorem paramTube_of_ge {i : ι} (hR : 0 < (D.chart i).seamRadius) {y : E3}
    (h : (D.chart i).seamRadius ≤ y 0) :
    D.paramTube i y = GluedSpace.inl D.seamCore seamTorus
      (D.cuspPoint i ((D.chart i).angles y) (Real.exp ((D.chart i).outerRadius - y 0))) := by
  rcases h.eq_or_lt with h | h
  · rw [D.paramTube_of_eq hR h.symm, ← h, (D.chart i).exp_outerRadius_sub_seamRadius]
    congr 1
    refine Subtype.ext ?_
    show (D.chart i).E (_, _, _) = (D.chart i).E (_, _, _)
    congr 3
    refine Subtype.ext ?_
    show (2 : ℝ) = max 1 (min 2 2)
    norm_num
  · exact D.paramTube_of_gt h

/-- On and outside the seam, the parametrisation of the tube in the coordinate of the cusp: the
class of the point with horospherical coordinates `cuspAffine ê R₀ (r, x, y)`. -/
theorem paramTube_eq_inl_proj {i : ι} (hR : 0 < (D.chart i).seamRadius) {y : E3}
    (h : (D.chart i).seamRadius ≤ y 0) (h' : y 0 ≤ (D.chart i).outerRadius) :
    D.paramTube i y = GluedSpace.inl D.seamCore seamTorus
      ⟨S.proj ((D.chart i).g • UpperHalfSpace.horo.symm
        (PinchedFilling.cuspAffine (D.chart i).dir (D.chart i).outerRadius y)),
        D.proj_cuspAffine_mem_core h h'⟩ := by
  rw [D.paramTube_of_ge hR h]
  congr 1
  exact Subtype.ext (D.coe_cuspPoint h h')

end Formulas

/-! ### The parametrisations cover the model -/

section Cover

/-- Every point of the torus is the point under some tube coordinates of a given radius. -/
theorem exists_angles_eq (i : ι) (r : ℝ) (u : Circle × Circle) :
    ∃ y : E3, y 0 = r ∧ (D.chart i).angles y = u := by
  obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective u.1
  obtain ⟨θ₂, hθ₂⟩ := Circle.exp_surjective u.2
  refine ⟨(PinchedFilling.tubeCoordHomeomorph (D.chart i).shear (D.chart i).scale_pos.ne'
    (D.chart i).width_ne_zero).symm (r, (θ₁, θ₂)), ?_, ?_⟩
  · rfl
  · have h := (PinchedFilling.tubeCoordHomeomorph (D.chart i).shear (D.chart i).scale_pos.ne'
      (D.chart i).width_ne_zero).apply_symm_apply (r, (θ₁, θ₂))
    refine Prod.ext ?_ ?_
    · rw [← hθ₁]
      exact congrArg Circle.exp (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)
    · rw [← hθ₂]
      exact congrArg Circle.exp (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)

/-- Every point of the chart around the seam is a point of the tube. -/
theorem exists_paramTube_eq_seamChart {i : ι} (hR : 0 < (D.chart i).seamRadius) (s : ℝ)
    (u : Circle × Circle) : ∃ y ∈ D.domTube i, D.paramTube i y = D.seamChart (s, (i, u)) := by
  obtain ⟨y, hy0, hy⟩ := D.exists_angles_eq i (PinchedFilling.seamRadius (D.chart i).seamRadius s) u
  have hmem : y ∈ D.domTube i := by
    have := PinchedFilling.seamRadius_mem hR s
    rw [← hy0, ← (D.chart i).outerRadius_eq] at this
    exact this
  refine ⟨y, hmem, ?_⟩
  rw [D.paramTube_eq_seamChart hR hmem, hy, hy0, PinchedFilling.seamCoord_seamRadius hR]

/-- The three kinds of parametrisations cover the model: every point is in the image of the
domain of the parametrisation of the thick part, of a tube, or of the core of a solid torus. -/
theorem exists_param_eq (hR : ∀ i, 0 < (D.chart i).seamRadius) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (x : D.Model) :
    (∃ y ∈ D.domThick, D.paramThick y = x) ∨ (∃ i, ∃ y ∈ D.domTube i, D.paramTube i y = x) ∨
      ∃ i, ∃ y ∈ PinchedFilling.domCore (ρ i), D.paramCore i y = x := by
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨⟨i, q⟩, rfl⟩
  · by_cases hp : (p : X) ∈ D.thick
    · obtain ⟨P, hP⟩ := S.proj_surj p
      have hP' : S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo P)) = p := by
        rw [Homeomorph.symm_apply_apply, hP]
      refine Or.inl ⟨UpperHalfSpace.horo P, ?_, ?_⟩
      · show S.proj _ ∈ D.thick
        rw [hP']
        exact hp
      · rw [D.paramThick_of_mem (hP'.symm ▸ p.2)]
        congr 1
        exact Subtype.ext hP'
    · obtain ⟨i, hi⟩ := not_forall.1 hp
      obtain ⟨q, hq, hqp⟩ := not_not.1 hi
      have hq2 : (q.2.2 : ℝ) = 2 := le_antisymm (D.apply_mem_core_iff.1 (hqp ▸ p.2)) hq
      obtain ⟨y, hy, hyx⟩ := D.exists_paramTube_eq_seamChart (hR i) 0 (q.1, q.2.1)
      refine Or.inr (Or.inl ⟨i, y, hy, hyx.trans ((D.seamChart_zero _).trans
        (congrArg (GluedSpace.inl D.seamCore seamTorus) (Subtype.ext ?_)))⟩)
      rw [← hqp]
      show (D.chart i).E (_, _, _) = (D.chart i).E q
      congr 1
      exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hq2.symm))
  · by_cases hq : (q.1 : ℂ) = 0
    · obtain ⟨p, hp, hpq⟩ := Tube.exists_core_eq (τ := (D.chart i).shear) (hR i)
        (D.chart i).scale_pos (D.chart i).width_ne_zero q
      rw [hq, norm_zero, mul_zero] at hp
      refine Or.inr (Or.inr ⟨i, UpperHalfSpace.horo (Tube.fermiHomeomorph p), ?_, ?_⟩)
      · show ‖(Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm
          (UpperHalfSpace.horo (Tube.fermiHomeomorph p)))).1‖ < ρ i
        rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hp]
        exact hρ i
      · rw [paramCore, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hpq]
    · have hmem : q.1 ∈ range PinchedFilling.discCollar := by
        rw [PinchedFilling.range_discCollar]
        exact hq
      obtain ⟨⟨s, u⟩, hsu⟩ := hmem
      obtain ⟨y, hy, hyx⟩ := D.exists_paramTube_eq_seamChart (hR i) s (u, q.2)
      refine Or.inr (Or.inl ⟨i, y, hy, hyx.trans ((D.seamChart_of_nonneg s.2 _).trans
        (congrArg (GluedSpace.inr D.seamCore seamTorus) ?_))⟩)
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show PinchedFilling.discCollar ((s : ℝ).toNNReal, u) = q.1
      rw [Real.toNNReal_coe, hsu]

end Cover

end FillingData

end CompleteStructure

end Hyperbolic
