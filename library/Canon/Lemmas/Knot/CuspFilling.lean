/-
Filling an end of a 3-manifold of the form torus × ray: the core circle is an embedded circle,
and its complement is the manifold.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Filling a torus end with a solid torus

Let `X` be a space with an end of the form torus × ray: a closed embedding
`G : S¹ × S¹ × [1, ∞) → X` that maps `S¹ × S¹ × (1, ∞)` onto an open subset of `X`.  This file
closes the end by a circle.  The result `Knot.EndFilling.Filling G` is `X` together with one new
point `core v` for each `v : S¹`, the limit of the points `G (u, v, t)` as `t → ∞`, for all `u`
at once: the circles `S¹ × {v} × {t}` of the end are filled by discs, so that the end becomes an
open solid torus with the new points as its core.

The topology is induced from a map into the product of the one-point compactification of `X`
and two complex lines; the two complex coordinates of `G (u, v, t)` are
`((1 - 1/t) u / t, (1 - 1/t) v)`, they vanish off the end, and the point `core v` is mapped to
`(∞, 0, v)`.

The charts near the core have values in `ℂ × ℝ`.  If `X` is a manifold modelled on a space `H`,
for instance a manifold with boundary, modelled on a half-space, the filling is a manifold
modelled on `H` as soon as the product of the open unit disc and an open interval is an open
subset of `H`: the charts near the core are followed by a chart `ι` of `ℂ × ℝ` in `H`.  The core
is a circle embedded in the filling as a closed subset, the axis `{0} × ℝ` of the charts near
it.  Nothing is assumed on the smoothness of `X` and of the end, so the charts of the filling
need not be smoothly compatible, and the core is not presented as a smooth knot.

## Main definitions and results

* `Knot.EndFilling.Filling G`: the filling, with its topology; it is Hausdorff when `X` is
  Hausdorff and locally compact.
* `Knot.EndFilling.Filling.isOpenEmbedding_ofSpace`: `X` is an open subset of the filling.
* `Knot.EndFilling.Filling.coreChart`: the chart `(u / t, arg (v / v₀))` near the core, a
  homeomorphism from a neighbourhood of the point `core v₀` onto the product of the open unit
  disc of `ℂ` and an open interval.
* `Knot.EndFilling.Filling.chartedSpace`: if `X` is a manifold modelled on `H`, so is the
  filling, given a chart `ι` of `ℂ × ℝ` in `H`.
* `Knot.EndFilling.Filling.isClosedEmbedding_core`: the core circle `v ↦ core v` is a closed
  embedding of the circle in the filling.
* `Knot.EndFilling.Filling.complementCoreHomeomorph`: the complement of the core is `X`.
* `Knot.EndFilling.exists_circle_compl_range_homeomorph_of_model`: all of these together: a
  Hausdorff, locally compact manifold modelled on `H` with such an end is the complement of an
  embedded circle in a Hausdorff manifold modelled on `H`.
* `Knot.EndFilling.exists_circle_compl_range_homeomorph`: the case of the model `ℂ × ℝ`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace EndFilling

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The two complex coordinates of the point `(u, v, t)` of the end `S¹ × S¹ × [1, ∞)`: the
pair `((1 - 1/t) u / t, (1 - 1/t) v)`.  Both vanish at `t = 1`; as `t → ∞` the first tends to
`0` and the second to `v`. -/
def endCoord (q : Circle × Circle × Ici (1 : ℝ)) : ℂ × ℂ :=
  ((((1 - 1 / (q.2.2 : ℝ)) / (q.2.2 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ),
    (((1 - 1 / (q.2.2 : ℝ) : ℝ)) : ℂ) * (q.2.1 : ℂ))

/-- The coordinates of the end are continuous. -/
theorem continuous_endCoord : Continuous endCoord := by
  have ht : Continuous fun q : Circle × Circle × Ici (1 : ℝ) => (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have h0 : ∀ q : Circle × Circle × Ici (1 : ℝ), (q.2.2 : ℝ) ≠ 0 := fun q =>
    (lt_of_lt_of_le one_pos q.2.2.2).ne'
  have hu : Continuous fun q : Circle × Circle × Ici (1 : ℝ) => (q.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous fun q : Circle × Circle × Ici (1 : ℝ) => (q.2.1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hg : Continuous fun q : Circle × Circle × Ici (1 : ℝ) => 1 - 1 / (q.2.2 : ℝ) :=
    continuous_const.sub (continuous_const.div ht h0)
  exact ((Complex.continuous_ofReal.comp (hg.div ht h0)).mul hu).prodMk
    ((Complex.continuous_ofReal.comp hg).mul hv)

variable (G : Circle × Circle × Ici (1 : ℝ) → X)

open Classical in
/-- The two complex coordinates on a space `X` with an end `G : S¹ × S¹ × [1, ∞) → X`: the
coordinates `endCoord` on the image of `G`, and `0` elsewhere. -/
def coord (x : X) : ℂ × ℂ :=
  if h : x ∈ range G then endCoord (Classical.choose h) else 0

variable {G}

omit [TopologicalSpace X] in
/-- The coordinates of a point of the end. -/
theorem coord_apply (hG : Function.Injective G) (q : Circle × Circle × Ici (1 : ℝ)) :
    coord G (G q) = endCoord q := by
  have h : G q ∈ range G := mem_range_self q
  rw [coord, dif_pos h]
  exact congrArg endCoord (hG (Classical.choose_spec h))

omit [TopologicalSpace X] in
/-- The coordinates vanish off the end. -/
theorem coord_of_notMem {x : X} (h : x ∉ range G) : coord G x = 0 :=
  dif_neg h

/-- The coordinates are continuous, if the end is closed and its part `t > 1` is open. -/
theorem continuous_coord (hG : IsClosedEmbedding G)
    (hopen : IsOpen (G '' {q | 1 < (q.2.2 : ℝ)})) : Continuous (coord G) := by
  rw [← continuousOn_univ]
  have hcover : (univ : Set X) = range G ∪ (G '' {q | 1 < (q.2.2 : ℝ)})ᶜ := by
    refine (eq_univ_of_forall fun x => ?_).symm
    by_cases hx : x ∈ range G
    · exact Or.inl hx
    · exact Or.inr fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hG.isClosed_range hopen.isClosed_compl
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (range G).domRestrict (coord G) =
        endCoord ∘ (hG.toIsEmbedding.toHomeomorph).symm := by
      funext y
      obtain ⟨x, q, rfl⟩ := y
      have h2 : (hG.toIsEmbedding.toHomeomorph).symm ⟨G q, mem_range_self q⟩ = q :=
        (hG.toIsEmbedding.toHomeomorph).symm_apply_apply q
      rw [Function.comp_apply, h2]
      exact coord_apply hG.injective q
    rw [h1]
    exact continuous_endCoord.comp (Homeomorph.continuous _)
  · refine (continuousOn_const (c := (0 : ℂ × ℂ))).congr fun x hx => ?_
    by_cases hxr : x ∈ range G
    · obtain ⟨q, rfl⟩ := hxr
      rw [coord_apply hG.injective]
      have ht : (q.2.2 : ℝ) = 1 := le_antisymm (not_lt.1 fun h => hx ⟨q, h, rfl⟩) q.2.2.2
      simp [endCoord, ht]
    · exact coord_of_notMem hxr

variable (G)

/-- The filling of the end `G` of `X`: the points of `X` together with a circle of new points,
the core. -/
def Filling (_G : Circle × Circle × Ici (1 : ℝ) → X) : Type _ := X ⊕ Circle

namespace Filling

/-- A point of `X`, as a point of the filling. -/
def ofSpace (x : X) : Filling G := Sum.inl x

/-- A point of the core circle of the filling. -/
def core (v : Circle) : Filling G := Sum.inr v

/-- The map from the filling to the product of the one-point compactification of `X` and two
complex lines that defines its topology: a point `x` of `X` goes to `(x, coord x)`, and the
point `v` of the core to `(∞, 0, v)`. -/
def toProd (m : Filling G) : OnePoint X × ℂ × ℂ :=
  Sum.elim (fun x : X => ((x : OnePoint X), coord G x))
    (fun v : Circle => (OnePoint.infty, (0, (v : ℂ)))) m

omit [TopologicalSpace X] in
/-- The image of a point of `X`. -/
theorem toProd_ofSpace (x : X) : toProd G (ofSpace G x) = ((x : OnePoint X), coord G x) := rfl

omit [TopologicalSpace X] in
/-- The image of a point of the core. -/
theorem toProd_core (v : Circle) : toProd G (core G v) = (OnePoint.infty, (0, (v : ℂ))) := rfl

omit [TopologicalSpace X] in
/-- Every point of the filling is a point of `X` or a point of the core. -/
theorem eq_ofSpace_or_eq_core (m : Filling G) :
    (∃ x, m = ofSpace G x) ∨ ∃ v, m = core G v := by
  rcases m with x | v
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

omit [TopologicalSpace X] in
/-- The map `toProd` is injective. -/
theorem toProd_injective : Function.Injective (toProd G) := by
  intro m m' h
  rcases eq_ofSpace_or_eq_core G m with ⟨x, rfl⟩ | ⟨v, rfl⟩ <;>
    rcases eq_ofSpace_or_eq_core G m' with ⟨x', rfl⟩ | ⟨v', rfl⟩
  · rw [toProd_ofSpace, toProd_ofSpace] at h
    rw [OnePoint.coe_injective (congrArg Prod.fst h)]
  · rw [toProd_ofSpace, toProd_core] at h
    exact absurd (congrArg Prod.fst h) (OnePoint.coe_ne_infty x)
  · rw [toProd_ofSpace, toProd_core] at h
    exact absurd (congrArg Prod.fst h).symm (OnePoint.coe_ne_infty x')
  · rw [toProd_core, toProd_core] at h
    have h1 : (v : ℂ) = v' := congrArg (fun p => p.2.2) h
    rw [Circle.ext h1]

/-- The topology of the filling: the one induced by `toProd`. -/
instance : TopologicalSpace (Filling G) :=
  TopologicalSpace.induced (toProd G) inferInstance

/-- The map `toProd` is an embedding. -/
theorem isEmbedding_toProd : IsEmbedding (toProd G) :=
  ⟨⟨rfl⟩, toProd_injective G⟩

/-- The filling of a Hausdorff, locally compact space is Hausdorff. -/
instance [T2Space X] [WeaklyLocallyCompactSpace X] : T2Space (Filling G) :=
  (isEmbedding_toProd G).t2Space

variable {G}

/-- The space `X` is an open subset of the filling. -/
theorem isOpenEmbedding_ofSpace (hc : Continuous (coord G)) : IsOpenEmbedding (ofSpace G) := by
  have h1 : IsEmbedding (toProd G ∘ ofSpace G) := by
    refine IsEmbedding.of_comp (g := Prod.fst) ?_ continuous_fst ?_
    · exact OnePoint.continuous_coe.prodMk hc
    · exact OnePoint.isOpenEmbedding_coe.isEmbedding
  have h2 : IsEmbedding (ofSpace G) := (IsEmbedding.of_comp_iff (isEmbedding_toProd G)).1 h1
  refine ⟨h2, ?_⟩
  have h3 : range (ofSpace G) =
      toProd G ⁻¹' (range ((↑) : X → OnePoint X) ×ˢ (univ : Set (ℂ × ℂ))) := by
    ext m
    rcases eq_ofSpace_or_eq_core G m with ⟨x, rfl⟩ | ⟨v, rfl⟩
    · simp [toProd_ofSpace]
    · simp only [mem_range, mem_preimage, toProd_core, mem_prod, mem_univ, and_true,
        OnePoint.coe_ne_infty, exists_false, iff_false]
      rintro ⟨x, hx⟩
      have := congrArg (toProd G) hx
      rw [toProd_ofSpace, toProd_core] at this
      exact OnePoint.coe_ne_infty x (congrArg Prod.fst this)
  rw [h3]
  exact (OnePoint.isOpen_range_coe.prod isOpen_univ).preimage (isEmbedding_toProd G).continuous

/-- The core circle is embedded continuously in the filling. -/
theorem continuous_core : Continuous (core G) := by
  rw [(isEmbedding_toProd G).isInducing.continuous_iff]
  exact continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)


/-! ### The chart near the core -/

variable (G)

/-- The chart of the filling near the core, centred at the point `v₀` of the core: the point
`G (u, v, t)` of the end has the coordinates `(u / t, arg (v / v₀))`, and the point `v` of the
core the coordinates `(0, arg (v / v₀))`. -/
def coreChartFun (v₀ : Circle) (m : Filling G) : ℂ × ℝ :=
  ((toProd G m).2.1 / (‖(toProd G m).2.2‖ : ℂ), Complex.arg ((toProd G m).2.2 / (v₀ : ℂ)))

open Classical in
/-- The inverse of the chart near the core: `(0, s)` goes to the point `v₀ e^{is}` of the core,
and `(w, s)` with `w ≠ 0` to the point `G (w / |w|, v₀ e^{is}, 1 / |w|)` of the end. -/
def coreChartInv (v₀ : Circle) (p : ℂ × ℝ) : Filling G :=
  if p.1 = 0 then core G (v₀ * Circle.exp p.2)
  else ofSpace G (G (Circle.exp (Complex.arg p.1), v₀ * Circle.exp p.2,
    ⟨max 1 (1 / ‖p.1‖), mem_Ici.2 (le_max_left _ _)⟩))

/-- The domain of the chart near the core centred at `v₀`. -/
def coreChartSource (v₀ : Circle) : Set (Filling G) :=
  {m | (toProd G m).2.2 / (v₀ : ℂ) ∈ Complex.slitPlane}

/-- The image of the charts near the core. -/
def coreChartTarget : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ < 1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi}

variable {G}

omit [TopologicalSpace X] in
/-- The chart near the core, at a point of the core. -/
theorem coreChartFun_core (v₀ v : Circle) :
    coreChartFun G v₀ (core G v) = (0, Complex.arg ((v : ℂ) / (v₀ : ℂ))) := by
  simp [coreChartFun, toProd_core]

omit [TopologicalSpace X] in
/-- The chart near the core, at a point of the end. -/
theorem coreChartFun_ofSpace (hG : Function.Injective G) (v₀ : Circle)
    {q : Circle × Circle × Ici (1 : ℝ)} (hq : 1 < (q.2.2 : ℝ)) :
    coreChartFun G v₀ (ofSpace G (G q)) =
      ((q.1 : ℂ) / ((q.2.2 : ℝ) : ℂ), Complex.arg ((q.2.1 : ℂ) / (v₀ : ℂ))) := by
  have ht : (0 : ℝ) < q.2.2 := by linarith
  have hg : 0 < 1 - 1 / (q.2.2 : ℝ) := by
    rw [sub_pos, div_lt_one ht]
    exact hq
  rw [coreChartFun, toProd_ofSpace, coord_apply hG]
  simp only [endCoord]
  generalize 1 - 1 / (q.2.2 : ℝ) = g at hg
  refine Prod.ext ?_ ?_
  · simp only
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hg.le]
    have h1 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
    have h2 : (((q.2.2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [Complex.ofReal_div]
    field_simp
  · simp only
    rw [mul_div_assoc, Complex.arg_real_mul _ hg]

omit [TopologicalSpace X] in
/-- A point of the domain of a chart near the core is a point of the core or a point of the end
with `t > 1`. -/
theorem eq_core_or_eq_ofSpace_of_mem_coreChartSource {v₀ : Circle} {m : Filling G}
    (hG : Function.Injective G) (hm : m ∈ coreChartSource G v₀) :
    (∃ v, m = core G v) ∨
      ∃ q : Circle × Circle × Ici (1 : ℝ), 1 < (q.2.2 : ℝ) ∧ m = ofSpace G (G q) := by
  rcases eq_ofSpace_or_eq_core G m with ⟨x, rfl⟩ | ⟨v, rfl⟩
  · right
    have h1 : (toProd G (ofSpace G x)).2.2 ≠ 0 := by
      intro h0
      have h2 : (toProd G (ofSpace G x)).2.2 / (v₀ : ℂ) ∈ Complex.slitPlane := hm
      rw [h0, zero_div] at h2
      exact Complex.slitPlane_ne_zero h2 rfl
    rw [toProd_ofSpace] at h1
    by_cases hx : x ∈ range G
    · obtain ⟨q, rfl⟩ := hx
      refine ⟨q, lt_of_le_of_ne q.2.2.2 fun h => h1 ?_, rfl⟩
      rw [coord_apply hG]
      simp [endCoord, ← h]
    · rw [coord_of_notMem hx] at h1
      exact absurd rfl h1
  · exact Or.inl ⟨v, rfl⟩

omit [TopologicalSpace X] in
/-- The two complex coordinates of the inverse of the chart near the core: the point with chart
coordinates `(w, s)`, `|w| < 1`, has the coordinates `((1 - |w|) w, (1 - |w|) v₀ e^{is})`. -/
theorem toProd_coreChartInv (hG : Function.Injective G) (v₀ : Circle) {p : ℂ × ℝ}
    (hp : ‖p.1‖ < 1) :
    (toProd G (coreChartInv G v₀ p)).2 = (((1 - ‖p.1‖ : ℝ) : ℂ) * p.1,
      ((1 - ‖p.1‖ : ℝ) : ℂ) * ((v₀ : ℂ) * Complex.exp (p.2 * Complex.I))) := by
  unfold coreChartInv
  split_ifs with h0
  · rw [toProd_core]
    simp [h0, Circle.coe_exp]
  · have hn : 0 < ‖p.1‖ := norm_pos_iff.2 h0
    have hmax : max 1 (1 / ‖p.1‖) = 1 / ‖p.1‖ :=
      max_eq_right (by rw [le_div_iff₀ hn]; linarith)
    rw [toProd_ofSpace, coord_apply hG]
    simp only [endCoord, hmax, Circle.coe_mul, Circle.coe_exp]
    have h1 : (1 - 1 / (1 / ‖p.1‖)) / (1 / ‖p.1‖) = (1 - ‖p.1‖) * ‖p.1‖ := by
      field_simp
    have h2 : 1 - 1 / (1 / ‖p.1‖) = 1 - ‖p.1‖ := by
      field_simp
    rw [h1, h2]
    refine Prod.ext ?_ rfl
    simp only
    rw [Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I]


omit [TopologicalSpace X] in
/-- A point of the core lies in the domain of the chart centred at `v₀` when it is not the
point opposite to `v₀`. -/
theorem core_mem_coreChartSource_iff (v₀ v : Circle) :
    core G v ∈ coreChartSource G v₀ ↔ (v : ℂ) / (v₀ : ℂ) ∈ Complex.slitPlane :=
  Iff.rfl

omit [TopologicalSpace X] in
/-- A point `G (u, v, t)`, `t > 1`, of the end lies in the domain of the chart centred at `v₀`
when `v` is not the point opposite to `v₀`. -/
theorem ofSpace_mem_coreChartSource_iff (hG : Function.Injective G) (v₀ : Circle)
    {q : Circle × Circle × Ici (1 : ℝ)} (hq : 1 < (q.2.2 : ℝ)) :
    ofSpace G (G q) ∈ coreChartSource G v₀ ↔ (q.2.1 : ℂ) / (v₀ : ℂ) ∈ Complex.slitPlane := by
  have ht : (0 : ℝ) < q.2.2 := by linarith
  have hg : 0 < 1 - 1 / (q.2.2 : ℝ) := by
    rw [sub_pos, div_lt_one ht]
    exact hq
  change (toProd G (ofSpace G (G q))).2.2 / (v₀ : ℂ) ∈ Complex.slitPlane ↔ _
  rw [toProd_ofSpace, coord_apply hG]
  simp only [endCoord]
  rw [mul_div_assoc, Complex.mem_slitPlane_iff_arg, Complex.mem_slitPlane_iff_arg,
    Complex.arg_real_mul _ hg, mul_ne_zero_iff, Complex.ofReal_ne_zero]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hg.ne', h.2⟩⟩

omit [TopologicalSpace X] in
/-- The chart near the core maps its domain into the product of the open unit disc and an
open interval. -/
theorem coreChartFun_mem_coreChartTarget (hG : Function.Injective G) {v₀ : Circle}
    {m : Filling G} (hm : m ∈ coreChartSource G v₀) :
    coreChartFun G v₀ m ∈ coreChartTarget := by
  have harg : ∀ z : ℂ, z ∈ Complex.slitPlane → Complex.arg z ∈ Ioo (-Real.pi) Real.pi :=
    fun z hz => ⟨Complex.neg_pi_lt_arg z,
      lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz).1⟩
  rcases eq_core_or_eq_ofSpace_of_mem_coreChartSource hG hm with ⟨v, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [coreChartFun_core]
    exact ⟨by simp, harg _ ((core_mem_coreChartSource_iff v₀ v).1 hm)⟩
  · have ht : (0 : ℝ) < q.2.2 := by linarith
    rw [coreChartFun_ofSpace hG v₀ hq]
    refine ⟨?_, harg _ ((ofSpace_mem_coreChartSource_iff hG v₀ hq).1 hm)⟩
    change ‖(q.1 : ℂ) / ((q.2.2 : ℝ) : ℂ)‖ < 1
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg ht.le,
      div_lt_one ht]
    exact hq

omit [TopologicalSpace X] in
/-- The inverse of the chart near the core maps the product of the open unit disc and the open
interval into the domain of the chart. -/
theorem coreChartInv_mem_coreChartSource (hG : Function.Injective G) (v₀ : Circle)
    {p : ℂ × ℝ} (hp : p ∈ coreChartTarget) : coreChartInv G v₀ p ∈ coreChartSource G v₀ := by
  have hr : 0 < 1 - ‖p.1‖ := sub_pos.2 hp.1
  change (toProd G (coreChartInv G v₀ p)).2.2 / (v₀ : ℂ) ∈ Complex.slitPlane
  rw [congrArg Prod.snd (toProd_coreChartInv hG v₀ hp.1)]
  simp only
  have h1 : ((1 - ‖p.1‖ : ℝ) : ℂ) * ((v₀ : ℂ) * Complex.exp (p.2 * Complex.I)) / (v₀ : ℂ) =
      ((1 - ‖p.1‖ : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I) := by
    have := Circle.coe_ne_zero v₀
    field_simp
  rw [h1, Complex.mem_slitPlane_iff_arg, Complex.arg_real_mul _ hr, ← Circle.coe_exp,
    Circle.arg_exp hp.2.1 hp.2.2.le]
  exact ⟨hp.2.2.ne, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)⟩

omit [TopologicalSpace X] in
/-- The inverse of the chart near the core, at a point `(0, s)`. -/
theorem coreChartInv_zero (v₀ : Circle) (s : ℝ) :
    coreChartInv G v₀ (0, s) = core G (v₀ * Circle.exp s) :=
  if_pos rfl

omit [TopologicalSpace X] in
/-- The inverse of the chart near the core is a left inverse on the domain of the chart. -/
theorem coreChartInv_coreChartFun (hG : Function.Injective G) {v₀ : Circle} {m : Filling G}
    (hm : m ∈ coreChartSource G v₀) : coreChartInv G v₀ (coreChartFun G v₀ m) = m := by
  have hv : ∀ v : Circle, v₀ * Circle.exp (Complex.arg ((v : ℂ) / (v₀ : ℂ))) = v := by
    intro v
    rw [← Circle.coe_div, Circle.exp_arg, mul_div_cancel]
  rcases eq_core_or_eq_ofSpace_of_mem_coreChartSource hG hm with ⟨v, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [coreChartFun_core, coreChartInv_zero, hv]
  · have ht : (0 : ℝ) < q.2.2 := by linarith
    rw [coreChartFun_ofSpace hG v₀ hq]
    have hne : (q.1 : ℂ) / ((q.2.2 : ℝ) : ℂ) ≠ 0 :=
      div_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 ht.ne')
    rw [coreChartInv, if_neg hne]
    simp only
    congr 2
    refine Prod.ext ?_ (Prod.ext (hv q.2.1) (Subtype.ext ?_))
    · simp only
      rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.2 ht),
        Circle.exp_arg]
    · simp only
      rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg ht.le,
        one_div_one_div]
      exact max_eq_right q.2.2.2

omit [TopologicalSpace X] in
/-- The inverse of the chart near the core is a right inverse on the product of the open unit
disc and the open interval. -/
theorem coreChartFun_coreChartInv (hG : Function.Injective G) (v₀ : Circle) {p : ℂ × ℝ}
    (hp : p ∈ coreChartTarget) : coreChartFun G v₀ (coreChartInv G v₀ p) = p := by
  have hr : 0 < 1 - ‖p.1‖ := sub_pos.2 hp.1
  have h := toProd_coreChartInv hG v₀ hp.1
  rw [coreChartFun, congrArg Prod.fst h, congrArg Prod.snd h]
  simp only
  refine Prod.ext ?_ ?_
  · simp only
    rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')
  · simp only
    have h1 : ((1 - ‖p.1‖ : ℝ) : ℂ) * ((v₀ : ℂ) * Complex.exp (p.2 * Complex.I)) / (v₀ : ℂ) =
        ((1 - ‖p.1‖ : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I) := by
      have := Circle.coe_ne_zero v₀
      field_simp
    rw [h1, Complex.arg_real_mul _ hr, ← Circle.coe_exp, Circle.arg_exp hp.2.1 hp.2.2.le]

/-- The domain of a chart near the core is open. -/
theorem isOpen_coreChartSource (v₀ : Circle) : IsOpen (coreChartSource G v₀) := by
  have hc : Continuous fun m : Filling G => (toProd G m).2.2 / (v₀ : ℂ) :=
    (continuous_snd.comp (continuous_snd.comp (isEmbedding_toProd G).continuous)).div_const _
  exact Complex.isOpen_slitPlane.preimage hc

/-- The image of the charts near the core is open. -/
theorem isOpen_coreChartTarget : IsOpen coreChartTarget := by
  have h1 : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {p : ℂ × ℝ | p.2 ∈ Ioo (-Real.pi) Real.pi} :=
    isOpen_Ioo.preimage continuous_snd
  exact h1.inter h2

/-- The chart near the core is continuous on its domain. -/
theorem continuousOn_coreChartFun (v₀ : Circle) :
    ContinuousOn (coreChartFun G v₀) (coreChartSource G v₀) := by
  have hc := (isEmbedding_toProd G).continuous
  have h1 : Continuous fun m : Filling G => (toProd G m).2.1 :=
    continuous_fst.comp (continuous_snd.comp hc)
  have h2 : Continuous fun m : Filling G => (toProd G m).2.2 :=
    continuous_snd.comp (continuous_snd.comp hc)
  refine ContinuousOn.prodMk ?_ ?_
  · refine h1.continuousOn.div (Complex.continuous_ofReal.comp h2.norm).continuousOn ?_
    intro m hm h0
    have h3 : (toProd G m).2.2 = 0 := norm_eq_zero.1 (Complex.ofReal_eq_zero.1 h0)
    have h4 : (toProd G m).2.2 / (v₀ : ℂ) ∈ Complex.slitPlane := hm
    rw [h3, zero_div] at h4
    exact Complex.slitPlane_ne_zero h4 rfl
  · intro m hm
    have h3 : ContinuousWithinAt (fun m : Filling G => (toProd G m).2.2 / (v₀ : ℂ))
        (coreChartSource G v₀) m := (h2.div_const _).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (Complex.continuousAt_arg hm) h3


/-- The inverse of the chart near the core is continuous on the product of the open unit disc
and the open interval: as `w → 0` the points `G (w / |w|, v, 1 / |w|)` leave every compact
subset of `X`, because the end is closed. -/
theorem continuousOn_coreChartInv (hG : IsClosedEmbedding G) (v₀ : Circle) :
    ContinuousOn (coreChartInv G v₀) coreChartTarget := by
  rw [(isEmbedding_toProd G).isInducing.continuousOn_iff]
  have hsnd : ContinuousOn (fun p => (toProd G (coreChartInv G v₀ p)).2) coreChartTarget := by
    have hform : Continuous fun p : ℂ × ℝ => ((((1 - ‖p.1‖ : ℝ) : ℂ) * p.1,
        ((1 - ‖p.1‖ : ℝ) : ℂ) * ((v₀ : ℂ) * Complex.exp (p.2 * Complex.I))) : ℂ × ℂ) := by
      fun_prop
    exact hform.continuousOn.congr fun p hp => toProd_coreChartInv hG.injective v₀ hp.1
  have hfst : ContinuousOn (fun p => (toProd G (coreChartInv G v₀ p)).1) coreChartTarget := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : p.1 = 0
    · have hval : (toProd G (coreChartInv G v₀ p)).1 = OnePoint.infty := by
        rw [coreChartInv, if_pos h0, toProd_core]
      rw [ContinuousAt, hval, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨-, hK⟩
      have hcomp : IsCompact (G ⁻¹' K) := hG.isProperMap.isCompact_preimage hK
      have hcont : Continuous fun q : Circle × Circle × Ici (1 : ℝ) => (q.2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      obtain ⟨T, hT⟩ := (hcomp.image hcont).bddAbove
      have hpos : 0 < 1 / max T 1 := by positivity
      have hnhds : {p' : ℂ × ℝ | ‖p'.1‖ < 1 / max T 1} ∈ 𝓝 p := by
        refine (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds ?_
        change ‖p.1‖ < 1 / max T 1
        rw [h0, norm_zero]
        exact hpos
      filter_upwards [hnhds] with p' hp'
      by_cases h0' : p'.1 = 0
      · right
        rw [coreChartInv, if_pos h0', toProd_core]
        rfl
      · left
        rw [coreChartInv, if_neg h0', toProd_ofSpace]
        refine ⟨_, fun hK' => ?_, rfl⟩
        have h1 : max 1 (1 / ‖p'.1‖) ≤ T := hT ⟨_, hK', rfl⟩
        have h2 : 0 < ‖p'.1‖ := norm_pos_iff.2 h0'
        have h3 : ‖p'.1‖ < 1 / max T 1 := hp'
        have h4 : max T 1 < 1 / ‖p'.1‖ := by
          rw [lt_div_iff₀ h2]
          have h5 := (lt_div_iff₀ (by positivity : (0 : ℝ) < max T 1)).1 h3
          linarith
        have h6 := le_max_left T 1
        have h7 := le_max_right 1 (1 / ‖p'.1‖)
        linarith
    · have hopen : IsOpen {p' : ℂ × ℝ | p'.1 ≠ 0} :=
        isOpen_ne_fun continuous_fst continuous_const
      have hH : ContinuousOn (fun p' : ℂ × ℝ => ((G (Circle.exp (Complex.arg p'.1),
          v₀ * Circle.exp p'.2, ⟨max 1 (1 / ‖p'.1‖), mem_Ici.2 (le_max_left _ _)⟩) : X) :
            OnePoint X)) {p' | p'.1 ≠ 0} := by
        refine OnePoint.continuous_coe.comp_continuousOn (hG.continuous.comp_continuousOn ?_)
        refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
        · have hind : Topology.IsInducing (fun z : Circle => (z : ℂ)) :=
            Topology.IsInducing.subtypeVal
          rw [hind.continuousOn_iff]
          have h1 : ContinuousOn (fun p' : ℂ × ℝ => p'.1 / (‖p'.1‖ : ℂ)) {p' | p'.1 ≠ 0} :=
            continuous_fst.continuousOn.div
              (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).continuousOn
              fun p' hp' => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp')
          refine h1.congr fun p' hp' => ?_
          have h2 : (‖p'.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp')
          change (Circle.exp (Complex.arg p'.1) : ℂ) = p'.1 / (‖p'.1‖ : ℂ)
          rw [Circle.coe_exp, eq_div_iff h2, mul_comm, Complex.norm_mul_exp_arg_mul_I]
        · exact (continuous_const.mul (Circle.exp.continuous.comp continuous_snd)).continuousOn
        · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
          have hmax : Continuous fun x : ℝ => max 1 x := continuous_const.max continuous_id
          exact hmax.comp_continuousOn (continuousOn_const.div
            (continuous_norm.comp continuous_fst).continuousOn
            fun p' hp' => norm_ne_zero_iff.2 hp')
      have hon : ContinuousOn (fun p' : ℂ × ℝ => (toProd G (coreChartInv G v₀ p')).1)
          {p' | p'.1 ≠ 0} :=
        hH.congr fun p' hp' => by rw [coreChartInv, if_neg hp', toProd_ofSpace]
      exact hon.continuousAt (hopen.mem_nhds h0)
  exact hfst.prodMk hsnd

/-- The chart of the filling near the core centred at the point `v₀` of the core, as a
homeomorphism from an open subset of the filling onto the product of the open unit disc and an
open interval. -/
def coreChart (hG : IsClosedEmbedding G) (v₀ : Circle) :
    OpenPartialHomeomorph (Filling G) (ℂ × ℝ) where
  toFun := coreChartFun G v₀
  invFun := coreChartInv G v₀
  source := coreChartSource G v₀
  target := coreChartTarget
  map_source' _ hm := coreChartFun_mem_coreChartTarget hG.injective hm
  map_target' _ hp := coreChartInv_mem_coreChartSource hG.injective v₀ hp
  left_inv' _ hm := coreChartInv_coreChartFun hG.injective hm
  right_inv' _ hp := coreChartFun_coreChartInv hG.injective v₀ hp
  open_source := isOpen_coreChartSource v₀
  open_target := isOpen_coreChartTarget
  continuousOn_toFun := continuousOn_coreChartFun v₀
  continuousOn_invFun := continuousOn_coreChartInv hG v₀


/-! ### The core -/

omit [TopologicalSpace X] in
/-- The core circle is injective. -/
theorem core_injective : Function.Injective (core G) :=
  Sum.inr_injective

omit [TopologicalSpace X] in
/-- The points of the filling off the core are the points of `X`. -/
theorem range_ofSpace : range (ofSpace G) = (range (core G))ᶜ := by
  ext m
  rcases eq_ofSpace_or_eq_core G m with ⟨x, rfl⟩ | ⟨v, rfl⟩
  · simp only [mem_range_self, mem_compl_iff, mem_range, true_iff]
    rintro ⟨v, hv⟩
    exact Sum.inr_ne_inl hv
  · simp only [mem_compl_iff, mem_range_self, not_true_eq_false, iff_false]
    rintro ⟨x, hx⟩
    exact Sum.inl_ne_inr hx


/-! ### The manifold structure -/

variable {H : Type*} [TopologicalSpace H]

section Charted

variable [ChartedSpace H X]

/-- The preferred chart of the filling at a point, with values in the model space `H` of `X`:
at a point `x` of `X` a chart of `X` at `x`, on the open subset `X` of the filling, and at the
point `v` of the core the chart near the core centred at `v` followed by the chart `ι` of
`ℂ × ℝ` in `H`. -/
def fillingChartAt (hG : IsClosedEmbedding G) (hc : Continuous (coord G))
    (ι : OpenPartialHomeomorph (ℂ × ℝ) H) (m : Filling G) : OpenPartialHomeomorph (Filling G) H :=
  haveI : Nonempty X := ⟨G (1, 1, ⟨1, mem_Ici.2 le_rfl⟩)⟩
  Sum.elim (fun x : X => ((isOpenEmbedding_ofSpace hc).toOpenPartialHomeomorph
    (ofSpace G)).symm.trans (chartAt H x)) (fun v : Circle => (coreChart hG v).trans ι) m

/-- The filling as a manifold modelled on the model space `H` of `X`: its charts are the charts
of `X`, on the open subset `X` of the filling, and the charts near the core followed by a chart
`ι` of `ℂ × ℝ` in `H` whose domain contains the image of the charts near the core. -/
abbrev chartedSpace (hG : IsClosedEmbedding G) (hc : Continuous (coord G))
    (ι : OpenPartialHomeomorph (ℂ × ℝ) H) (hι : coreChartTarget ⊆ ι.source) :
    ChartedSpace H (Filling G) where
  atlas := range (fillingChartAt hG hc ι)
  chartAt := fillingChartAt hG hc ι
  mem_chart_source m := by
    rcases eq_ofSpace_or_eq_core G m with ⟨x, rfl⟩ | ⟨v, rfl⟩
    · have : Nonempty X := ⟨G (1, 1, ⟨1, mem_Ici.2 le_rfl⟩)⟩
      change ofSpace G x ∈ (((isOpenEmbedding_ofSpace hc).toOpenPartialHomeomorph
        (ofSpace G)).symm.trans (chartAt H x)).source
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      refine ⟨mem_range_self x, ?_⟩
      rw [mem_preimage, (isOpenEmbedding_ofSpace hc).toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source H x
    · have hv : core G v ∈ (coreChart hG v).source := by
        change core G v ∈ coreChartSource G v
        rw [core_mem_coreChartSource_iff, div_self (Circle.coe_ne_zero v)]
        exact Complex.one_mem_slitPlane
      change core G v ∈ ((coreChart hG v).trans ι).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hv, hι ((coreChart hG v).map_source hv)⟩
  chart_mem_atlas m := mem_range_self m

end Charted

section Core

/-- The core circle is a closed embedding of the circle in the filling of a Hausdorff, locally
compact space. -/
theorem isClosedEmbedding_core [T2Space X] [WeaklyLocallyCompactSpace X] :
    IsClosedEmbedding (core G) :=
  continuous_core.isClosedEmbedding core_injective

/-- The complement of the core circle in the filling is the space `X`. -/
def complementCoreHomeomorph (hc : Continuous (coord G)) : ↥(range (core G))ᶜ ≃ₜ X :=
  (Homeomorph.setCongr (range_ofSpace (G := G)).symm).trans
    (isOpenEmbedding_ofSpace hc).isEmbedding.toHomeomorph.symm

end Core

end Filling

/-- Filling a torus end of a manifold modelled on any space with a solid torus. Let `X` be a
Hausdorff, locally compact manifold modelled on `H`, let `ι` be a chart of `ℂ × ℝ` in `H`, defined
on the product of the open unit disc and the interval `(-π, π)`, and let `G` be a closed embedding
of `S¹ × S¹ × [1, ∞)` into `X` that maps `S¹ × S¹ × (1, ∞)` onto an open subset. Then `X` is the
complement of a circle embedded, as a closed subset, in a Hausdorff manifold modelled on `H`: the
manifold is `X` with a circle added at the end, and the embedded circle is this circle. -/
theorem exists_circle_compl_range_homeomorph_of_model [T2Space X] [WeaklyLocallyCompactSpace X]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H X] (ι : OpenPartialHomeomorph (ℂ × ℝ) H)
    (hι : Filling.coreChartTarget ⊆ ι.source) {G : Circle × Circle × Ici (1 : ℝ) → X}
    (hG : IsClosedEmbedding G) (hopen : IsOpen (G '' {q | 1 < (q.2.2 : ℝ)})) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : T2Space M)
      (c : Circle → M), IsClosedEmbedding c ∧ Nonempty (↥(range c)ᶜ ≃ₜ X) :=
  ⟨Filling G, inferInstance, Filling.chartedSpace hG (continuous_coord hG hopen) ι hι,
    inferInstance, Filling.core G, Filling.isClosedEmbedding_core,
    ⟨Filling.complementCoreHomeomorph (continuous_coord hG hopen)⟩⟩

/-- Filling a torus end with a solid torus.  Let `X` be a Hausdorff, locally compact manifold
modelled on `ℂ × ℝ`, and let `G` be a closed embedding of `S¹ × S¹ × [1, ∞)` into `X` that maps
`S¹ × S¹ × (1, ∞)` onto an open subset.  Then `X` is the complement of a circle embedded, as a
closed subset, in a Hausdorff manifold modelled on `ℂ × ℝ`: the manifold is `X` with a circle
added at the end, and the embedded circle is this circle. -/
theorem exists_circle_compl_range_homeomorph [T2Space X] [WeaklyLocallyCompactSpace X]
    [ChartedSpace (ℂ × ℝ) X] {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G)
    (hopen : IsOpen (G '' {q | 1 < (q.2.2 : ℝ)})) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (ℂ × ℝ) M) (_ : T2Space M)
      (c : Circle → M), IsClosedEmbedding c ∧ Nonempty (↥(range c)ᶜ ≃ₜ X) :=
  exists_circle_compl_range_homeomorph_of_model (OpenPartialHomeomorph.refl (ℂ × ℝ))
    (fun _ _ => trivial) hG hopen

end EndFilling

end Knot
