/-
The Levi-Civita connection in holomorphic charts as a connection of type `(1, 0)`.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.RozanskyWitten.Representatives

/-!
# Metrics in holomorphic charts whose Christoffel symbols are complex linear

Let a Riemannian metric on a complex manifold be given by its coordinates `G a` in the chart at
every point `a`.  If its Christoffel symbols are complex linear, they are the symbols of a smooth
connection of type `(1, 0)`, and the part of the Riemannian curvature that is conjugate linear in
the first direction is the (1,1)-part of the curvature of that connection.

## Main results

* `FurtherTheorems.HyperkahlerWeights.IsChartMetric`: the coordinates of a metric in all charts.
* `FurtherTheorems.HyperkahlerWeights.IsChartMetric.isConnectionOneZero`: the connection.
* `FurtherTheorems.HyperkahlerWeights.IsChartMetric.dbarAt_christoffelInChart`: its curvature.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Manifold Riemannian RozanskyWitten

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

section Pointwise

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

/-- The complex linear part of a real linear map, as a continuous real linear map. -/
def linearPartL : (E →L[ℝ] V) →L[ℝ] (E →L[ℂ] V) :=
  LinearMap.mkContinuous
    { toFun := linearPart
      map_add' := fun L L' => by
        ext u
        simp only [linearPart_apply, add_apply]
        module
      map_smul' := fun c L => by
        ext u
        simp only [linearPart_apply, smul_apply, RingHom.id_apply]
        module } 1 fun L => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := L.le_opNorm u
    have h2 := L.le_opNorm (I • u)
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    calc ‖linearPart L u‖ = 2⁻¹ * ‖L u - I • L (I • u)‖ := by
          rw [linearPart_apply, norm_smul]; norm_num
      _ ≤ 2⁻¹ * (‖L u‖ + ‖I • L (I • u)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 1 * ‖L‖ * ‖u‖ := by
          rw [norm_smul, Complex.norm_I]
          linarith

/-- The values of the complex linear part. -/
@[simp]
theorem linearPartL_apply (L : E →L[ℝ] V) : linearPartL L = linearPart L := rfl

/-- The part of a real bilinear map that is complex linear in both arguments. -/
def bilinearPartL : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] (E →L[ℂ] E →L[ℂ] V) :=
  linearPartL.comp (ContinuousLinearMap.compL ℝ E (E →L[ℝ] V) (E →L[ℂ] V) linearPartL)

/-- A real bilinear map that is complex linear in both arguments is its complex bilinear part. -/
theorem bilinearPartL_apply {B : E →L[ℝ] E →L[ℝ] V} (h : ∀ u v, B (I • u) v = I • B u v)
    (h' : ∀ u v, B u (I • v) = I • B u v) (u v : E) : bilinearPartL B u v = B u v := by
  have h0 : ∀ w : V, (2 : ℂ)⁻¹ • (w - I • I • w) = w := fun w => by
    rw [smul_smul, Complex.I_mul_I]
    module
  have h1 : ∀ u, linearPart (B u) v = B u v := fun u => by
    rw [linearPart_apply, h', h0]
  show (2 : ℂ)⁻¹ • (linearPart (B u) v - I • linearPart (B (I • u)) v) = B u v
  rw [h1, h1, h, h0]

end Pointwise

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]

section ChartChange

variable [IsManifold 𝓘(ℂ, Coord m) ω X]

/-- The real derivative of a change of coordinates. -/
theorem fderiv_real_chartChange {a b : X} {z : Coord m} (hz : z ∈ chartOverlap (E := Coord m) a b) :
    fderiv ℝ (chartChange a b) z = (chartChangeDeriv a b z).restrictScalars ℝ := by
  rw [((contDiffAt_chartChange hz).differentiableAt (by simp)).fderiv_restrictScalars ℝ,
    fderiv_chartChange hz]

/-- The second real derivative of a change of coordinates is the complex one. -/
theorem fderiv_fderiv_real_chartChange {a b : X} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) (u v : Coord m) :
    fderiv ℝ (fderiv ℝ (chartChange a b)) z u v = fderiv ℂ (fderiv ℂ (chartChange a b)) z u v := by
  have h1 : fderiv ℝ (chartChange a b) =ᶠ[𝓝 z] fun y =>
      (fderiv ℂ (chartChange a b) y).restrictScalars ℝ :=
    Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy =>
      ((contDiffAt_chartChange hy).differentiableAt (by simp)).fderiv_restrictScalars ℝ
  have h2 : DifferentiableAt ℂ (fderiv ℂ (chartChange a b)) z :=
    ((contDiffAt_chartChange hz).fderiv_right (m := ω) le_rfl).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun y => (fderiv ℂ (chartChange a b) y).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ (Coord m) (Coord m) ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ (chartChange a b)) z).restrictScalars ℝ)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Coord m) (Coord m) ℝ ℝ).hasFDerivAt.comp z
      (h2.hasFDerivAt.restrictScalars ℝ)
  rw [h1.fderiv_eq, h3.fderiv]
  rfl

end ChartChange

/-- The family `G` gives the coordinates of a Riemannian metric on the complex manifold `X` in the
chart at every point. -/
structure IsChartMetric (G : X → Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ) : Prop where
  isMetricOn : ∀ a, IsMetricOn (G a) (extChartAt 𝓘(ℂ, Coord m) a).target
  pullsBackNear : ∀ a b, ∀ z ∈ chartOverlap a b, PullsBackNear (G a) (G b) (chartChange a b) z

/-- Multiplication by `i` is parallel for the metric: at the centre of every chart the Christoffel
symbols are complex linear in the second argument. -/
def IsComplexParallel (G : X → Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ) : Prop :=
  ∀ (x : X) (u v : Coord m), christoffel (G x) (extChartAt 𝓘(ℂ, Coord m) x x) u (I • v) =
    I • christoffel (G x) (extChartAt 𝓘(ℂ, Coord m) x x) u v

/-- The complex bilinear part of the Christoffel symbols, at every point in the chart there. -/
def symbols (G : X → Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ) (x : X) :
    Coord m →L[ℂ] Coord m →L[ℂ] Coord m :=
  bilinearPartL (christoffelCLM (G x) (extChartAt 𝓘(ℂ, Coord m) x x))

namespace IsChartMetric

variable {G : X → Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ} (hG : IsChartMetric G)
  (hI : IsComplexParallel G)

include hG hI

/-- The symbols of the connection are the Christoffel symbols of the metric at the point. -/
theorem symbols_apply (x : X) (u v : Coord m) :
    symbols G x u v = christoffel (G x) (extChartAt 𝓘(ℂ, Coord m) x x) u v := by
  refine bilinearPartL_apply (fun u v => ?_) (fun u v => hI x u v) u v
  show christoffel (G x) _ (I • u) v = I • christoffel (G x) _ u v
  rw [christoffel_comm (hG.isMetricOn x).symm, hI x, christoffel_comm (hG.isMetricOn x).symm]

/-- The connection is symmetric. -/
theorem symbols_comm (x : X) (u v : Coord m) : symbols G x u v = symbols G x v u := by
  rw [hG.symbols_apply hI, hG.symbols_apply hI, christoffel_comm (hG.isMetricOn x).symm]

variable [IsManifold 𝓘(ℂ, Coord m) ω X]

/-- The Christoffel symbols of the connection in every chart are those of the metric. -/
theorem christoffelInChart_symbols {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u v : Coord m) :
    christoffelInChart (symbols G) a z u v = christoffel (G a) z u v := by
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, Coord m) a).symm z = x := ⟨_, rfl⟩
  have hax : z ∈ chartOverlap a x := hx ▸ mem_chartOverlap_self hz
  have hc : chartChange a x z = extChartAt 𝓘(ℂ, Coord m) x x := by
    show extChartAt 𝓘(ℂ, Coord m) x ((extChartAt 𝓘(ℂ, Coord m) a).symm z) = _
    rw [hx]
  have h := fderiv_christoffel (hG.isMetricOn a) (hG.isMetricOn x) hz
    (chartChange_mem_overlap hax).1 (((contDiffAt_chartChange hax).restrict_scalars ℝ).of_le
      (by exact le_top)) (hG.pullsBackNear a x z hax) u v
  rw [fderiv_fderiv_real_chartChange hax, fderiv_real_chartChange hax, hc] at h
  rw [christoffelInChart_apply, hx]
  refine (congrArg (fun w => tangentCoordChange 𝓘(ℂ, Coord m) x a x
    (fderiv ℂ (fderiv ℂ (chartChange a x)) z u v + w)) (hG.symbols_apply hI x
      (chartChangeDeriv a x z u) (chartChangeDeriv a x z v))).trans ?_
  refine (congrArg (tangentCoordChange 𝓘(ℂ, Coord m) x a x) h.symm).trans ?_
  have h3 := chartDeriv_inv hax (christoffel (G a) z u v)
  rw [chartChangeDeriv, symm_chartChange hax, hx] at h3
  exact h3

/-- Multiplication by `i` is parallel at every point of a chart. -/
theorem christoffel_smul_I {a : X} {z : Coord m} (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target)
    (u v : Coord m) : christoffel (G a) z u (I • v) = I • christoffel (G a) z u v := by
  rw [← hG.christoffelInChart_symbols hI hz, ← hG.christoffelInChart_symbols hI hz, map_smul]

/-- The symbols in every chart are the complex bilinear part of the Christoffel symbols. -/
theorem christoffelInChart_eq {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    christoffelInChart (symbols G) a z = bilinearPartL (christoffelCLM (G a) z) := by
  ext1 u
  ext1 v
  rw [hG.christoffelInChart_symbols hI hz]
  refine (bilinearPartL_apply (B := christoffelCLM (G a) z) (fun u v => ?_)
    (hG.christoffel_smul_I hI hz) u v).symm
  show christoffel (G a) z (I • u) v = I • christoffel (G a) z u v
  rw [christoffel_comm (hG.isMetricOn a).symm, hG.christoffel_smul_I hI hz,
    christoffel_comm (hG.isMetricOn a).symm]

/-- **The Levi-Civita connection is a smooth connection of type `(1, 0)`** if the Christoffel
symbols are complex linear. -/
theorem isConnectionOneZero : IsConnectionOneZero (symbols G) := fun a => by
  rw [extChartAt_real_eq]
  exact ((bilinearPartL (E := Coord m) (V := Coord m)).contDiff.comp_contDiffOn
    (hG.isMetricOn a).contDiffOn_christoffelCLM).congr fun z hz => hG.christoffelInChart_eq hI hz

/-- The conjugate linear derivative of the symbols is the conjugate linear part of the Riemannian
curvature in its first direction. -/
theorem dbarAt_christoffelInChart {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u v w : Coord m) :
    dbarAt (christoffelInChart (symbols G) a) z u v w =
      (2 : ℂ)⁻¹ • (curvature (G a) z u v w + I • curvature (G a) z (I • u) v w) := by
  have hm := hG.isMetricOn a
  have hd := (hm.differentiableAt_christoffelCLM hz).hasFDerivAt
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) a).mem_nhds hz
  have he : christoffelInChart (symbols G) a =ᶠ[𝓝 z] fun y =>
      bilinearPartL (christoffelCLM (G a) y) :=
    Filter.eventually_of_mem hnhds fun y hy => hG.christoffelInChart_eq hI hy
  set C := christoffelCLM (G a) with hC
  set D := fderiv ℝ C z with hD
  have hCI : ∀ y ∈ (extChartAt 𝓘(ℂ, Coord m) a).target, ∀ p q, C y (I • p) q = I • C y p q :=
    fun y hy p q => by
      show christoffel (G a) y (I • p) q = I • christoffel (G a) y p q
      rw [christoffel_comm hm.symm, hG.christoffel_smul_I hI hy, christoffel_comm hm.symm]
  have hCI' : ∀ y ∈ (extChartAt 𝓘(ℂ, Coord m) a).target, ∀ p q, C y p (I • q) = I • C y p q :=
    fun y hy p q => hG.christoffel_smul_I hI hy p q
  have hDpq : ∀ p q, HasFDerivAt (fun y => C y p q) ((D.flip p).flip q) z := fun p q =>
    ((hd.clm_apply (hasFDerivAt_const p z)).clm_apply (hasFDerivAt_const q z)).congr_fderiv
      (by ext; simp)
  have hDI : ∀ r p q, D r (I • p) q = I • D r p q := fun r p q =>
    DFunLike.congr_fun ((hDpq (I • p) q).unique (((hDpq p q).const_smul I).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun y hy => hCI y hy p q))) r
  have hDI' : ∀ r p q, D r p (I • q) = I • D r p q := fun r p q =>
    DFunLike.congr_fun ((hDpq p (I • q)).unique (((hDpq p q).const_smul I).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun y hy => hCI' y hy p q))) r
  have h1 : fderiv ℝ (christoffelInChart (symbols G) a) z = bilinearPartL.comp D := by
    rw [he.fderiv_eq]
    exact (bilinearPartL.hasFDerivAt.comp z hd).fderiv
  have h2 : ∀ r, bilinearPartL (D r) v w = D r v w := fun r =>
    bilinearPartL_apply (hDI r) (hDI' r) v w
  rw [hm.curvature_eq hz, hm.curvature_eq hz, dbarAt_apply, h1]
  show (2 : ℂ)⁻¹ • (bilinearPartL (D u) v w + I • bilinearPartL (D (I • u)) v w) =
    (2 : ℂ)⁻¹ • (D u v w - D v u w + C z u (C z v w) - C z v (C z u w) +
      I • (D (I • u) v w - D v (I • u) w + C z (I • u) (C z v w) - C z v (C z (I • u) w)))
  rw [h2, h2, hDI, hCI z hz, hCI z hz, hCI' z hz]
  congr 1
  simp only [smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

end IsChartMetric

end FurtherTheorems.HyperkahlerWeights

end
