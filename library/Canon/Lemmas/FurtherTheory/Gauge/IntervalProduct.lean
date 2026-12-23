/-
The product of a Riemannian three-manifold with an interval, over the half-space.
-/
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The product `X × I` with the metric `h + dt²`

For any Riemannian three-manifold `(X, h)` the product with `I = [0, 1]`, charted over the
half-space, has the product metric, and each of its preferred charts is a product chart, with
`y = t` or `y = 1 - t`.

## Main results

* `FurtherTheory.IntervalProduct.metric h`: the metric `h + dt²`.
* `FurtherTheory.IntervalProduct.isProductChart_chartAt`: the preferred charts are product charts.
-/

open Set Bundle Manifold Fact.Manifold KapustinWitten
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.IntervalProduct

/-- The model space of the four-manifold. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The model space of the three-manifold. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinate of the interval first. -/
def split : Fin 3 ⊕ Fin 1 ≃ Fin 4 :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

/-- The coordinate of the interval is the distinguished one. -/
theorem split_zero : split (Sum.inr 0) = 0 := rfl

variable (X : Type*) [TopologicalSpace X] [ChartedSpace E3 X]

/-- `X × [0, 1]` over the half-space. -/
abbrev Space : Type _ :=
  EuclideanProdOverHalfSpace split split_zero (X × Icc (0 : ℝ) 1)

variable {X}

variable [IsManifold (𝓡 3) ∞ X]

/-- The identification with the product. -/
def toProd : Space X ≃ₘ^∞⟮𝓡∂ 4, (𝓡 3).prod (𝓡∂ 1)⟯ X × Icc (0 : ℝ) 1 :=
  (EuclideanProdOverHalfSpace.diffeomorph split split_zero _ ∞).symm

/-- The projection to `X`. -/
def proj (q : Space X) : X := (toProd q).1

/-- The parameter along the interval. -/
def height (q : Space X) : ℝ := ((toProd q).2 : ℝ)

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ (proj : Space X → X) :=
  contMDiff_fst.comp toProd.contMDiff

/-- The parameter is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (height : Space X → ℝ) :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp toProd.contMDiff)

/-- The differential of the projection on the model spaces. -/
abbrev dProj (q : Space X) : E4 →L[ℝ] E3 := mfderiv (𝓡∂ 4) (𝓡 3) proj q

/-- The differential of the parameter on the model space. -/
abbrev dHeight (q : Space X) : E4 →L[ℝ] ℝ := mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) height q

/-- The differentials of projection and parameter vanish together only at `0`. -/
theorem eq_zero_of_differentials {q : Space X} {v : E4} (h1 : dProj q v = 0)
    (h2 : dHeight q v = 0) : v = 0 := by
  let L : E4 →L[ℝ] E3 × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 4) ((𝓡 3).prod (𝓡∂ 1)) toProd q
  have hd : MDifferentiableAt (𝓡∂ 4) ((𝓡 3).prod (𝓡∂ 1)) (toProd : Space X → _) q :=
    toProd.contMDiff.mdifferentiableAt (by simp)
  have e1 : dProj q v = (L v).1 := by
    show mfderiv (𝓡∂ 4) (𝓡 3) (Prod.fst ∘ toProd) q v = _
    rw [mfderiv_comp q mdifferentiableAt_fst hd, mfderiv_fst]
    rfl
  have e2 : dHeight q v = IntervalOverPoint.chartSign (toProd q).2 * (L v).2 0 := by
    show mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (Subtype.val ∘ (Prod.snd ∘ toProd)) q v = _
    rw [mfderiv_comp q ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero)
        (mdifferentiableAt_snd.comp q hd), mfderiv_comp q mdifferentiableAt_snd hd, mfderiv_snd]
    exact IntervalOverPoint.mfderiv_subtypeVal _ _
  have hL : L v = 0 := by
    rw [e1] at h1
    rw [e2, mul_eq_zero, or_iff_right (IntervalOverPoint.chartSign_ne_zero _)] at h2
    exact Prod.ext h1 (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h2)
  exact (toProd.mfderivToContinuousLinearEquiv (by simp) q).injective
    (hL.trans (map_zero L).symm)

variable (h : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x))

/-- The pull-back of `h` by the projection. -/
def base (q : Space X) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (show E3 →L[ℝ] E3 →L[ℝ] ℝ from h.inner (proj q)).bilinearComp (dProj q) (dProj q)

set_option backward.isDefEq.respectTransparency false in
/-- The pull-back of `h` is a smooth section. -/
theorem contMDiff_base : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
    fun y : Space X => TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (E := fun x : Space X => TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x →L[ℝ] ℝ) y
      (base h y :) := by
  intro y₀
  rw [contMDiffAt_section]
  set e' := trivializationAt E4 (TangentSpace (𝓡∂ 4) (M := Space X)) y₀ with he'
  set e := trivializationAt E3 (TangentSpace (𝓡 3) (M := X)) (proj y₀) with he
  let G : X → (E3 →L[ℝ] E3 →L[ℝ] ℝ) := fun x =>
    (trivializationAt (E3 →L[ℝ] E3 →L[ℝ] ℝ)
      (fun p : X => TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] ℝ) (proj y₀)
      ⟨x, h.inner x⟩).2
  have hG : ContMDiffAt (𝓡 3) 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ) ∞ G (proj y₀) :=
    (contMDiffAt_section (proj y₀)).1 h.contMDiff.contMDiffAt
  let A : Space X → (E4 →L[ℝ] E3) :=
    inTangentCoordinates (𝓡∂ 4) (𝓡 3) id proj (mfderiv (𝓡∂ 4) (𝓡 3) proj) y₀
  have hφ : ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ (proj : Space X → X) y₀ := contMDiff_proj.contMDiffAt
  have hA : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, E4 →L[ℝ] E3) ∞ A y₀ := hφ.mfderiv_const le_rfl
  refine ((Manifold.contDiff_bilinearComp_self (E := E4) (F := E3)).contMDiff.contMDiffAt.comp y₀
    ((hG.comp y₀ hφ).prodMk_space hA)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (EuclideanHalfSpace 4) y₀).open_source.mem_nhds
      (mem_chart_source _ y₀),
    hφ.continuousAt.preimage_mem_nhds
      ((chartAt E3 (proj y₀)).open_source.mem_nhds (mem_chart_source E3 (proj y₀)))] with y hy hy'
  have hyb' : proj y ∈ e.baseSet := hy'
  ext v w
  have key : ∀ z : E4, e.symmL ℝ (proj y) (A y z) =
      mfderiv (𝓡∂ 4) (𝓡 3) proj y (e'.symmL ℝ y z) := fun z =>
    e.symmL_continuousLinearMapAt hyb' _
  simp [G, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy, ← he, ← he',
    base, ContinuousLinearMap.bilinearComp_apply]
  rw [if_pos ⟨hy', mem_univ _⟩]
  exact (congrArg₂ (fun a b => h.inner (proj y) a b) (key v) (key w)).symm

/-- The form `dt²`. -/
def normal (q : Space X) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (dHeight q) (dHeight q)

/-- The form `dt²` is a smooth section. -/
theorem contMDiff_normal : ContMDiff (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
    fun y : Space X => TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (E := fun x : Space X => TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x →L[ℝ] ℝ) y
      (normal y :) :=
  fun _ => Manifold.contMDiffAt_bilinearComp_mfderiv
    (β := fun _ => ContinuousLinearMap.mul ℝ ℝ) contMDiffAt_const contMDiff_height.contMDiffAt

/-- The values of the sum of the two forms. -/
theorem base_add_normal_apply (q : Space X) (v w : E4) :
    (base h q + normal q) v w =
      h.inner (proj q) (dProj q v) (dProj q w) + dHeight q v * dHeight q w := rfl

/-- The sum of the two forms is positive. -/
theorem sum_pos (q : Space X) {v : E4} (hv : v ≠ 0) : 0 < (base h q + normal q) v v := by
  rw [base_add_normal_apply]
  rcases eq_or_ne (dProj q v) 0 with h1 | h1
  · have h2 : dHeight q v ≠ 0 := fun h2 => hv (eq_zero_of_differentials h1 h2)
    rw [h1]
    refine lt_of_lt_of_eq (mul_self_pos.2 h2) (right_eq_add.2 ?_)
    exact map_zero (show E3 →L[ℝ] ℝ from h.inner (proj q) (0 : E3))
  · exact add_pos_of_pos_of_nonneg (h.pos _ _ h1) (mul_self_nonneg _)

/-- The metric `h + dt²`. -/
def metric : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ E4
    (fun x : Space X => TangentSpace (𝓡∂ 4) x) where
  inner q := (base h q + normal q :)
  symm q (v : E4) (w : E4) := by
    show (base h q + normal q) v w = (base h q + normal q) w v
    rw [base_add_normal_apply, base_add_normal_apply, mul_comm (dHeight q v)]
    exact congrArg (· + _) (h.symm (proj q) (dProj q v) (dProj q w))
  pos q (v : E4) hv := sum_pos h q hv
  isVonNBounded q :=
    isVonNBounded_setOf_posDef_lt_one (base h q + normal q) fun v hv => sum_pos h q hv
  contMDiff := (contMDiff_base h).add_section contMDiff_normal

/-- The values of the product metric. -/
theorem metric_inner (q : Space X) (v w : E4) :
    (metric h).inner q v w =
      h.inner (proj q) (dProj q v) (dProj q w) + dHeight q v * dHeight q w := rfl

/-- The coordinates along `X`. -/
def tangential : Coord →L[ℝ] E3 :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3).comp
    (ContinuousLinearMap.pi fun a : Fin 3 => ContinuousLinearMap.proj a.castSucc)

omit [IsManifold (𝓡 3) ∞ X] in
/-- The values of the coordinates along `X`. -/
theorem tangential_apply (z : Coord) (a : Fin 3) : tangential z a = z a.castSucc := rfl

/-- In the preferred chart at `p` the coordinates are those of the chart of `X` and `t`, or
`1 - t` at the end `1`. -/
theorem coords_chartAt (p : Space X) {q : Space X}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 4) p).source) :
    proj q ∈ (chartAt E3 (proj p)).source ∧
      tangential (coords (chartAt (EuclideanHalfSpace 4) p) q) = chartAt E3 (proj p) (proj q) ∧
      (coords (chartAt (EuclideanHalfSpace 4) p) q 3 =
        if height p < 1 then height q else 1 - height q) := by
  set φ := chartAt (EuclideanHalfSpace 4) p with hφ
  set cX := chartAt E3 (proj p) with hcX
  set cI := chartAt (EuclideanHalfSpace 1) (toProd p).2 with hcI
  have hq' : (toProd q) ∈ (cX.prod cI).source := hq.1
  have hr : ∀ (z : Coord) (k : Fin 4), reorder z (finRotate 4 k) = z k := fun z k =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) z k
  have hco : ∀ k, coords φ q k = (euclideanProdHalfSpace split split_zero
      (cX (proj q), cI (toProd q).2)).val (finRotate 4 k) := fun k => by
    rw [← hr (coords φ q) k]
    simp only [coords, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  refine ⟨hq'.1, ?_, ?_⟩
  · ext a
    rw [tangential_apply, hco,
      show finRotate 4 a.castSucc = split (Sum.inl a) by fin_cases a <;> rfl,
      euclideanProdHalfSpace_apply_inl]
  · rw [hco, show finRotate 4 3 = split (Sum.inr 0) from rfl, euclideanProdHalfSpace_apply_inr]
    show (cI (toProd q).2).val 0 = _
    by_cases hp : height p < 1
    · rw [if_pos hp, hcI, Icc_chartedSpaceChartAt_of_le_top hp, IccLeftChart_apply]
      exact sub_zero ((toProd q).2 : ℝ)
    · rw [if_neg hp, hcI, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hp), IccRightChart_apply]
      rfl

/-- The parameter at the point with given coordinates in the preferred chart at `p`. -/
theorem height_param (p : Space X) {z : Coord}
    (hz : z ∈ domain (chartAt (EuclideanHalfSpace 4) p)) :
    height (param (chartAt (EuclideanHalfSpace 4) p) z) =
      if height p < 1 then z 3 else 1 - z 3 := by
  have e := (coords_chartAt p (param_mem_source hz)).2.2
  rw [coords_param hz] at e
  split_ifs at e ⊢ <;> linarith

/-- The projection of the point with given coordinates in the preferred chart at `p`. -/
theorem proj_param (p : Space X) {z : Coord}
    (hz : z ∈ domain (chartAt (EuclideanHalfSpace 4) p)) :
    tangential z ∈ (chartAt E3 (proj p)).target ∧
      proj (param (chartAt (EuclideanHalfSpace 4) p) z) =
        (chartAt E3 (proj p)).symm (tangential z) := by
  obtain ⟨h1, h2, -⟩ := coords_chartAt p (param_mem_source hz)
  rw [coords_param hz] at h2
  exact ⟨h2 ▸ (chartAt E3 (proj p)).map_source h1, by rw [h2, (chartAt E3 (proj p)).left_inv h1]⟩

/-- The projection of the coordinate vectors of the preferred chart at `p`. -/
theorem dProj_frame (p : Space X) {z : Coord}
    (hz : z ∈ domain (chartAt (EuclideanHalfSpace 4) p)) (μ : Fin 4) :
    dProj (param (chartAt (EuclideanHalfSpace 4) p) z)
        (frame (chartAt (EuclideanHalfSpace 4) p) z μ) =
      mfderiv (𝓡 3) (𝓡 3) (chartAt E3 (proj p)).symm (tangential z)
        (tangential (Pi.single μ 1)) := by
  set φ := chartAt (EuclideanHalfSpace 4) p
  set c := chartAt E3 (proj p)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) (domain φ) z :=
    (uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin z ((contMDiff_proj (param φ z)).mdifferentiableAt (by simp))
    ((contMDiffOn_param (IsManifold.chart_mem_maximalAtlas p) z hz).mdifferentiableWithinAt
      (by simp)) hu
  have h2 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, Coord)) (I' := 𝓡 3) (I'' := 𝓡 3)
    (g := c.symm) (f := tangential) z
    ((contMDiffOn_chart_symm (n := ∞) (x := proj p)).contMDiffAt
      (c.open_target.mem_nhds (proj_param p hz).1) |>.mdifferentiableAt (by simp))
    tangential.mdifferentiableWithinAt hu
  have e : mfderivWithin 𝓘(ℝ, Coord) (𝓡 3) (proj ∘ param φ) (domain φ) z =
      mfderivWithin 𝓘(ℝ, Coord) (𝓡 3) (c.symm ∘ tangential) (domain φ) z :=
    mfderivWithin_congr (fun w hw => (proj_param p hw).2) (proj_param p hz).2
  rw [h1, h2, mfderivWithin_eq_fderivWithin] at e
  refine (congrArg (fun L : Coord →L[ℝ] E3 => L (Pi.single μ 1)) e).trans ?_
  show mfderiv (𝓡 3) (𝓡 3) c.symm (tangential z)
    (fderivWithin ℝ tangential (domain φ) z (Pi.single μ 1)) = _
  rw [tangential.fderivWithin (uniqueDiffOn_domain φ z hz)]

/-- The derivatives of the parameter along the coordinate vectors of the preferred chart at `p`. -/
theorem dHeight_frame (p : Space X) {z : Coord}
    (hz : z ∈ domain (chartAt (EuclideanHalfSpace 4) p)) (μ : Fin 4) :
    dHeight (param (chartAt (EuclideanHalfSpace 4) p) z)
        (frame (chartAt (EuclideanHalfSpace 4) p) z μ) =
      (if height p < 1 then 1 else -1) * (Pi.single μ 1 : Coord) 3 := by
  set φ := chartAt (EuclideanHalfSpace 4) p
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) (domain φ) z :=
    (uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin z ((contMDiff_height (param φ z)).mdifferentiableAt
    (by simp)) ((contMDiffOn_param (IsManifold.chart_mem_maximalAtlas p) z hz
      ).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (height ∘ param φ) (domain φ) z =
      (if height p < 1 then (1 : ℝ) else -1) • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ) := by
    have hw : ∀ w ∈ domain φ, (height ∘ param φ) w = (if height p < 1 then (0 : ℝ) else 1) +
        (if height p < 1 then (1 : ℝ) else -1) * w 3 := fun w hw => by
      rw [Function.comp_apply, height_param p hw]
      split_ifs <;> ring
    refine (fderivWithin_congr hw (hw z hz)).trans ?_
    exact (((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt.const_mul _).const_add
      _).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_domain φ z hz)
  rw [h2] at h1
  exact (congrArg (fun L : Coord →L[ℝ] ℝ => L (Pi.single μ 1)) h1).symm

/-- **Each preferred chart of `X × I` is a product chart of `h + dt²`.** -/
theorem isProductChart_chartAt (p : Space X) :
    IsProductChart (metric h) (chartAt (EuclideanHalfSpace 4) p) := by
  set φ := chartAt (EuclideanHalfSpace 4) p with hφdef
  let D : E3 → E3 →L[ℝ] E3 := fun x => mfderiv (𝓡 3) (𝓡 3) (chartAt E3 (proj p)).symm x
  let B : X → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun x => h.inner x
  have hgram : ∀ z ∈ domain φ, ∀ μ ν, gram (metric h) φ z μ ν =
      B ((chartAt E3 (proj p)).symm (tangential z)) (D (tangential z) (tangential (Pi.single μ 1)))
        (D (tangential z) (tangential (Pi.single ν 1))) +
      (Pi.single μ 1 : Coord) 3 * (Pi.single ν 1 : Coord) 3 := by
    intro z hz μ ν
    refine (metric_inner h (param φ z) (frame φ z μ) (frame φ z ν)).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · show B (proj (param φ z)) (dProj (param φ z) (frame φ z μ))
        (dProj (param φ z) (frame φ z ν)) = _
      rw [dProj_frame p hz, dProj_frame p hz, (proj_param p hz).2]
      rfl
    · rw [dHeight_frame p hz, dHeight_frame p hz, mul_mul_mul_comm]
      split_ifs <;> ring
  have hnormal : tangential (Pi.single (3 : Fin 4) 1) = 0 := by
    ext a
    rw [tangential_apply, Pi.single_eq_of_ne
      (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne)]
    rfl
  refine ⟨IsManifold.chart_mem_maximalAtlas p, fun z hz => ⟨?_, fun a => ?_⟩,
    fun z hz z' hz' he => ?_⟩
  · rw [hgram z hz, hnormal]
    simp
  · rw [hgram z hz, hnormal]
    simp [Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from (Fin.castSucc_lt_last a).ne')]
  · have ht : tangential z = tangential z' := by
      ext a
      rw [tangential_apply, tangential_apply]
      exact congrFun he a
    ext μ ν
    rw [hgram z hz, hgram z' hz', ht]

/-- `X × I` is a product near its boundary. -/
theorem isProductNearBoundary : IsProductNearBoundary (metric h) :=
  fun p _ => ⟨chartAt (EuclideanHalfSpace 4) p, mem_chart_source _ p, isProductChart_chartAt h p⟩

/-- The ends `t = 0` and `t = 1` lie on the boundary. -/
theorem mem_boundary (x : X) {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    ((toProd (X := X)).symm (x, t)) ∈ (𝓡∂ 4).boundary (Space X) := by
  set p := (toProd (X := X)).symm (x, t) with hp
  set φ := chartAt (EuclideanHalfSpace 4) p
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Space X) := IsManifold.chart_mem_maximalAtlas p
  have hs : p ∈ φ.source := mem_chart_source _ p
  have h3 : coords φ p 3 = 0 := by
    rw [(coords_chartAt p hs).2.2]
    have e : height p = (t : ℝ) := by rw [height, hp, Diffeomorph.apply_symm_apply]
    rcases ht with ht | ht <;> simp [e, ht]
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, ← param_coords hs,
    param_mem_interior_iff hφ (coords_mem_domain hs), h3]
  exact lt_irrefl 0

end FurtherTheory.IntervalProduct

end
