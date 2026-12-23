import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Graph charts and charts of a submanifold

A graph chart `HigherBord.GraphChart n M p` parametrises a piece of the subset `M` of a normed space
by a ball, as a graph over a linear projection. It is a chart `CobordismLow.SubmanifoldChart n M`
whose coordinates are the restriction of an affine map. In a finite-dimensional space the two kinds
of charts exist at the same points.

## Main definitions

* `Published3.Links.GraphCharts.toSubmanifoldChart`: the chart of a graph chart.

## Main results

* `Published3.Links.GraphCharts.exists_toSubmanifoldChart_eq_iff`: which charts are graph charts.
* `Published3.Links.GraphCharts.nonempty_graphChart_iff`: the points with a chart.
-/

open Set Metric HigherBord
open CobordismLow (SubmanifoldChart)
open scoped ContDiff

noncomputable section

namespace Published3.Links.GraphCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {M : Set E} {p : E}

/-- The chart of a submanifold given by a graph chart: the coordinates are affine. -/
def toSubmanifoldChart (C : GraphChart n M p) : SubmanifoldChart n M where
  domain := {u | WithLp.toLp 2 u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.radius}
  source := {x ∈ C.nhd | C.proj (x - p) ∈ ball 0 C.radius}
  param u := C.param (WithLp.toLp 2 u)
  coord x := (C.proj (x - p)).ofLp
  isOpen_domain := isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  isOpen_source := C.isOpen_nhd.inter (isOpen_ball.preimage (by fun_prop))
  contDiffOn_param := (C.contDiff_param.comp PiLp.contDiff_toLp).contDiffOn
  contDiffOn_coord := (PiLp.contDiff_ofLp.comp
    (C.proj.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
  param_mem u hu := ⟨(C.param_mem hu).1, (C.param_mem hu).2, by rwa [C.proj_param]⟩
  coord_mem x hx := hx.2
  coord_param u _ := by simp [C.proj_param]
  param_coord x hx := (C.param_proj hx.1 hx.2.1).2

/-- Charts with the same data are equal. -/
theorem submanifoldChart_ext {c c' : SubmanifoldChart n M} (h1 : c.domain = c'.domain)
    (h2 : c.source = c'.source) (h3 : c.param = c'.param) (h4 : c.coord = c'.coord) : c = c' := by
  cases c
  cases c'
  obtain rfl := h1
  obtain rfl := h2
  obtain rfl := h3
  obtain rfl := h4
  rfl

/-- **Which charts are graph charts.** A chart of a submanifold is that of a graph chart at `p`
exactly when it is parametrised by a ball round the origin, the parametrisation is smooth everywhere
and sends the origin to `p`, and the coordinates of `x` are given by a linear map at `x - p` that
everywhere inverts the parametrisation. -/
theorem exists_toSubmanifoldChart_eq_iff (c : SubmanifoldChart n M) :
    (∃ C : GraphChart n M p, toSubmanifoldChart C = c) ↔
      (∃ r > 0, c.domain = {u | ‖WithLp.toLp 2 u‖ < r}) ∧ ContDiff ℝ ∞ c.param ∧ c.param 0 = p ∧
        ∃ P : E →L[ℝ] Fin n → ℝ, (∀ x, c.coord x = P (x - p)) ∧ ∀ u, P (c.param u - p) = u := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨⟨C.radius, C.radius_pos, by simp [toSubmanifoldChart]⟩,
      C.contDiff_param.comp PiLp.contDiff_toLp, C.param_zero,
      (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin n → ℝ).comp C.proj,
      fun x => rfl, fun u => ?_⟩
    exact congrArg WithLp.ofLp (C.proj_param (WithLp.toLp 2 u))
  · rintro ⟨⟨r, hr, hdom⟩, hparam, h0, P, hP, hinv⟩
    have hball : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ ball 0 r ↔ u.ofLp ∈ c.domain := fun u => by
      rw [hdom, mem_ball_zero_iff]
      rfl
    refine ⟨{
      proj := ((EuclideanSpace.equiv (Fin n) ℝ).symm :
        (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp P
      param := fun u => c.param u.ofLp
      radius := r
      nhd := c.source
      radius_pos := hr
      isOpen_nhd := c.isOpen_source
      contDiff_param := hparam.comp PiLp.contDiff_ofLp
      param_zero := h0
      proj_param := fun u => congrArg (WithLp.toLp 2) (hinv u.ofLp)
      inter_nhd := ?_ }, submanifoldChart_ext ?_ ?_ rfl ?_⟩
    · ext x
      constructor
      · intro hx
        exact ⟨WithLp.toLp 2 (c.coord x), (hball _).2 (c.coord_mem x hx.2), c.param_coord x hx⟩
      · rintro ⟨u, hu, rfl⟩
        exact c.param_mem _ ((hball u).1 hu)
    · ext u
      exact hball (WithLp.toLp 2 u)
    · ext x
      exact and_iff_left_of_imp fun hx => (hball _).2 (by
        have := c.coord_mem x hx
        rwa [hP] at this)
    · exact funext fun x => (hP x).symm

/-- **The points with a chart.** A subset of a finite-dimensional space has a graph chart at the
point `p` exactly when `p` is one of its points in a chart of a submanifold. -/
theorem nonempty_graphChart_iff [FiniteDimensional ℝ E] :
    Nonempty (GraphChart n M p) ↔ ∃ c : SubmanifoldChart n M, p ∈ M ∩ c.source := by
  constructor
  · rintro ⟨C⟩
    exact ⟨toSubmanifoldChart C, C.mem, C.mem_nhd, by simpa using C.radius_pos⟩
  · rintro ⟨c, hp⟩
    have himage : c.param '' c.domain = M ∩ c.source := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact c.param_mem u hu
      · exact fun hx => ⟨c.coord x, c.coord_mem x hx.2, c.param_coord x hx⟩
    have hM : IsSubmanifold n (M ∩ c.source) := fun q hq => by
      have hu := c.coord_mem q hq.2
      obtain ⟨d, F, hd, hF, -⟩ := exists_isLocalEquation_of_parametrization c.isOpen_domain hu
        c.contDiffOn_param (Function.LeftInverse.injective (c.fderiv_coord_param hu))
        c.isOpen_source himage
        (c.contDiffOn_coord.continuousOn.mono (himage.subset.trans inter_subset_right))
        c.coord_param
      rw [c.param_coord q hq] at hF
      exact ⟨d, F, hd, hF.inter_open c.isOpen_source hq.2⟩
    obtain ⟨C⟩ := hM.exists_graphChart hp
    exact ⟨{ C with
      nhd := c.source ∩ C.nhd
      isOpen_nhd := c.isOpen_source.inter C.isOpen_nhd
      inter_nhd := by rw [← inter_assoc, C.inter_nhd] }⟩

end Published3.Links.GraphCharts
