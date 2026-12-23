/-
A bundle of odd degree on the spheres of the circle times the sphere, with a connection.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircle
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Phase
import Canon.Lemmas.GaugeAnalysis.SphereMarking.Spinors

/-!
# The bundle of odd degree on the circle times the sphere

In the preferred chart at a point the section of the spinor of its pole has no zero.  The phases
of the products of these sections change the frames of the sum of their line and a trivial line,
and their rates of turning are a connection.

## Main definitions

* `GaugeAnalysis.SphereMarking.lineBundle`: the bundle.
* `GaugeAnalysis.SphereMarking.lineConnection`: the connection.

## Main results

* `GaugeAnalysis.SphereMarking.isConnection_lineConnection`: it is a connection of the bundle.
-/

noncomputable section

namespace GaugeAnalysis.SphereMarking

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The sum of the squares of a point of the sphere. -/
theorem sphere_sq (p : SphereCircle.Sphere) :
    (p : Space) 0 ^ 2 + (p : Space) 1 ^ 2 + (p : Space) 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (p : Space)
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  linarith

/-- The pole of a chart. -/
def pole (i : SphereCircle.Y) : Space := (SphereCircle.parts i).2

/-- The sphere component in a chart. -/
def spherePart (i : SphereCircle.Y) (x : Coord 3) : Space :=
  (SphereCircle.parts (SphereCircle.chart i x)).2

/-- The sum of its squares is one. -/
theorem spherePart_sq (i : SphereCircle.Y) (x : Coord 3) :
    spherePart i x 0 ^ 2 + spherePart i x 1 ^ 2 + spherePart i x 2 ^ 2 = 1 :=
  sphere_sq _

/-- It is smooth. -/
theorem contDiff_spherePart (i : SphereCircle.Y) : ContDiff ℝ ∞ (spherePart i) :=
  ((ContinuousLinearMap.snd ℝ ℂ Space).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ Space).toContinuousLinearMap).contDiff.comp
      (SphereCircle.contDiff_shape i)

/-- It is never opposite the pole. -/
theorem spherePart_ne (i : SphereCircle.Y) (x : Coord 3) : spherePart i x ≠ -pole i := fun h =>
  ((SphereCircle.mem_stdChart_source i _).1 (SphereCircle.chart_mem i x)).2 (Subtype.ext h)

/-- The spinor of a chart. -/
def spinor (i : SphereCircle.Y) : ℂ × ℂ := spinorAt (pole i)

/-- The product of the sections of two charts, in the first one. -/
def product (i j : SphereCircle.Y) (x : Coord 3) : ℂ :=
  lineForm (spherePart i x) (spinor j) (spinor i)

/-- The size of the section of a chart is positive. -/
theorem size_pos (i : SphereCircle.Y) (x : Coord 3) :
    0 < (lineForm (spherePart i x) (spinor i) (spinor i)).re :=
  lineForm_spinorAt_pos (spherePart_sq i x) (sphere_sq _) (spherePart_ne i x)

/-- Over one point two charts have one sphere component. -/
theorem spherePart_eq {i j : SphereCircle.Y} {x y : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y) : spherePart i x = spherePart j y :=
  congrArg (fun m => ((SphereCircle.parts m).2 : Space)) h

/-- There the section of the second chart has no zero either. -/
theorem size_pos_of_eq {i j : SphereCircle.Y} {x y : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y) :
    0 < (lineForm (spherePart i x) (spinor j) (spinor j)).re := by
  rw [spherePart_eq h]
  exact size_pos j y

/-- So the product is not zero. -/
theorem product_ne_zero {i j : SphereCircle.Y} {x y : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y) : product i j x ≠ 0 := by
  rw [← Complex.normSq_pos, product, normSq_lineForm (spherePart_sq i x)]
  exact mul_pos (size_pos_of_eq h) (size_pos i x)

/-- The phase by which the frames change. -/
def change (i j : SphereCircle.Y) (x : Coord 3) : Circle := phase (product i j x)

/-- The changes form a cocycle. -/
theorem change_mul {i j l : SphereCircle.Y} {x y z : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y)
    (h' : SphereCircle.chart j y = SphereCircle.chart l z) :
    change j l y * change i j x = change i l x := by
  have hy := spherePart_eq h
  have hl : lineForm (spherePart i x) (spinor l) (spinor i) ≠ 0 := product_ne_zero (h.trans h')
  rw [change, change, change, ← phase_mul (product_ne_zero h') (product_ne_zero h), product,
    product, ← hy, lineForm_mul (spherePart_sq i x), lineForm_self _ (spinor j),
    phase_mul hl (by exact_mod_cast (size_pos_of_eq h).ne'),
    phase_ofReal (size_pos_of_eq h), mul_one]
  rfl

/-- A chart and itself have the phase one. -/
theorem change_self (i : SphereCircle.Y) (x : Coord 3) : change i i x = 1 := by
  rw [change, product, lineForm_self]
  exact phase_ofReal (size_pos i x)

/-- The pairing with the Clifford action, linear in the vector. -/
def innerPauli (a b : ℂ × ℂ) : Space →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => spinorInner a (pauli v b)
      map_add' := fun v w => by simp [spinorInner, pauli]; ring
      map_smul' := fun c v => by simp [spinorInner, pauli, Complex.real_smul]; ring }

/-- The product through the linear map. -/
theorem lineForm_eq (y : Space) (a b : ℂ × ℂ) :
    lineForm y a b = (spinorInner a b + innerPauli a b y) / 2 := rfl

/-- The product is smooth. -/
theorem contDiff_product (i j : SphereCircle.Y) : ContDiff ℝ ∞ (product i j) :=
  (contDiff_const.add ((innerPauli (spinor j) (spinor i)).contDiff.comp
    (contDiff_spherePart i))).div_const 2

/-- The changes of frames of a bundle whose degree on each sphere is odd. -/
def lineBundle : BifoldBundle SphereCircle.sphereAtlas where
  transition i j x _ := turn (change i j x)
  isRotation _ _ _ _ _ _ _ := isRotation_turn _
  transition_self i x _ := by rw [change_self, turn_one]
  transition_comp i j l x y z _ _ _ h h' := by rw [← turn_mul, change_mul h h']
  exists_extension i j U ψ hl :=
    ⟨fun r => turn (change i j r), contDiffOn_turn_phase (contDiff_product i j).contDiffOn
      fun r hr => product_ne_zero (hl.2.2.2.2 r hr).symm, fun _ _ _ => rfl⟩
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The rate at which the section of a chart turns, linear in the vector. -/
def rate (a : ℂ × ℂ) (y : Space) : Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (turning y v a).im / (lineForm y a a).re
      map_add' := fun v w => by
        rw [show turning y (v + w) a = turning y v a + turning y w a by
          simp [turning, lineForm, spinorInner, pauli]; ring]
        simp [add_div]
      map_smul' := fun c v => by
        rw [show turning y (c • v) a = (c : ℂ) * turning y v a by
          simp [turning, lineForm, spinorInner, pauli]; ring]
        simp [mul_div_assoc] }

/-- The connection of the rates. -/
def lineConnection : FrameOneForm SphereCircle.sphereAtlas := fun i x μ =>
  rate (spinor i) (spherePart i x) (fderiv ℝ (spherePart i) x (EuclideanSpace.single μ 1)) •
    generator

/-- It is smooth. -/
theorem contDiffOn_lineConnection (i : SphereCircle.Y) (μ : Fin 3) :
    ContDiff ℝ ∞ fun x => lineConnection i x μ := by
  have hV : ∀ k : Fin 3, ContDiff ℝ ∞ fun x =>
      fderiv ℝ (spherePart i) x (EuclideanSpace.single μ 1) k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp
      (((contDiff_spherePart i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  have hY : ∀ k : Fin 3, ContDiff ℝ ∞ fun x => spherePart i x k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp (contDiff_spherePart i)
  show ContDiff ℝ ∞ fun x =>
    ((turning (spherePart i x) (fderiv ℝ (spherePart i) x (EuclideanSpace.single μ 1))
      (spinor i)).im / (lineForm (spherePart i x) (spinor i) (spinor i)).re) • generator
  refine ContDiff.smul (ContDiff.div ?_ ?_ fun x => (size_pos i x).ne') contDiff_const
  · refine ContDiff.comp (f := fun x => turning (spherePart i x)
      (fderiv ℝ (spherePart i) x (EuclideanSpace.single μ 1)) (spinor i))
      Complex.imCLM.contDiff ?_
    have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x =>
        ((fderiv ℝ (spherePart i) x (EuclideanSpace.single μ 1) k : ℝ) : ℂ) := fun k =>
      Complex.ofRealCLM.contDiff.comp (hV k)
    have hy : ∀ k : Fin 3, ContDiff ℝ ∞ fun x => ((spherePart i x k : ℝ) : ℂ) := fun k =>
      Complex.ofRealCLM.contDiff.comp (hY k)
    simp only [turning, lineForm, spinorInner, pauli]
    fun_prop
  · exact Complex.reCLM.contDiff.comp (contDiff_product i i)

/-- A velocity of the sphere component is tangent. -/
theorem spherePart_tangent (i : SphereCircle.Y) (x w : Coord 3) :
    spherePart i x 0 * fderiv ℝ (spherePart i) x w 0 +
      spherePart i x 1 * fderiv ℝ (spherePart i) x w 1 +
        spherePart i x 2 * fderiv ℝ (spherePart i) x w 2 = 0 := by
  have hf : HasFDerivAt (spherePart i) (fderiv ℝ (spherePart i) x) x :=
    ((contDiff_spherePart i).differentiable (by simp) x).hasFDerivAt
  have h1 : ∀ y, inner ℝ (spherePart i y) (spherePart i y) = (1 : ℝ) := fun y => by
    rw [real_inner_self_eq_norm_sq]
    simp [spherePart, norm_eq_of_mem_sphere]
  have h := (hf.inner ℝ hf).congr_of_eventuallyEq (Eventually.of_forall fun y => (h1 y).symm)
  have e := DFunLike.congr_fun (h.unique (hasFDerivAt_const (1 : ℝ) x)) w
  simp [PiLp.inner_apply, Fin.sum_univ_three] at e
  linarith

/-- The rates of the two charts differ by that of the change of frames. -/
theorem im_rate {i j : SphereCircle.Y} {x y : Coord 3}
    (h : SphereCircle.chart i x = SphereCircle.chart j y) (w : Coord 3) :
    (conj (product i j x) *
        (innerPauli (spinor j) (spinor i) (fderiv ℝ (spherePart i) x w) / 2)).im /
        Complex.normSq (product i j x) =
      rate (spinor i) (spherePart i x) (fderiv ℝ (spherePart i) x w) -
        rate (spinor j) (spherePart i x) (fderiv ℝ (spherePart i) x w) := by
  have hi := size_pos i x
  have hj := size_pos_of_eq h
  have e := im_conj_mul_derivative (spherePart_sq i x) (spherePart_tangent i x w) (spinor j) (spinor i)
  rw [product, normSq_lineForm (spherePart_sq i x)]
  show (conj (lineForm (spherePart i x) (spinor j) (spinor i)) *
    (spinorInner (spinor j) (pauli (fderiv ℝ (spherePart i) x w) (spinor i)) / 2)).im / (_ : ℝ) = _
  rw [e]
  show _ = (_ : ℝ) / _ - _ / _
  field_simp

/-- **The rates are a connection of the bundle.** -/
theorem isConnection_lineConnection : lineBundle.IsConnection lineConnection := by
  refine ⟨fun i μ => (contDiffOn_lineConnection i μ).contDiffOn,
    fun i x hx => absurd (mem_univ x) hx,
    fun i x μ => by rw [lineConnection, star_smul, star_generator, smul_neg, star_trivial],
    fun i j U ψ hl r hr _ μ => ?_⟩
  set e : Coord 3 := EuclideanSpace.single μ 1
  have hov : SphereCircle.chart i r = SphereCircle.chart j (ψ r) := (hl.2.2.2.2 r hr).symm
  have hY : spherePart i r = spherePart j (ψ r) := spherePart_eq hov
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  have hev : spherePart i =ᶠ[𝓝 r] spherePart j ∘ ψ := by
    filter_upwards [hl.1.mem_nhds hr] with t ht
    exact spherePart_eq (hl.2.2.2.2 t ht).symm
  have hV : fderiv ℝ (spherePart i) r e =
      ∑ ν, jacobian ψ r ν μ •
        fderiv ℝ (spherePart j) (ψ r) (EuclideanSpace.single ν (1 : ℝ)) := by
    rw [hev.fderiv_eq,
      fderiv_comp r ((contDiff_spherePart j).differentiable (by simp) _) hψ,
      ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (fderiv ℝ ψ r e)]
    simp [map_sum, jacobian, e]
  have hs : ∑ ν, jacobian ψ r ν μ • lineConnection j (ψ r) ν =
      rate (spinor j) (spherePart i r) (fderiv ℝ (spherePart i) r e) • generator := by
    rw [hV, map_sum, hY]
    refine Eq.trans ?_ (Finset.sum_smul (R := ℝ) (M := End3)).symm
    exact Finset.sum_congr rfl fun ν _ => by
      rw [lineConnection, map_smul, smul_eq_mul, smul_smul]
  -- the derivative of the change of frames along `e`
  have hd : DifferentiableAt ℝ (fun t => turn (change i j t)) r :=
    ((contDiffOn_turn_phase (U := U) (contDiff_product i j).contDiffOn fun t ht =>
      product_ne_zero (hl.2.2.2.2 t ht).symm).contDiffAt (hl.1.mem_nhds hr)).differentiableAt
        (by simp)
  have hline : HasDerivAt (fun s : ℝ => r + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add r
  have hu : HasDerivAt (fun s : ℝ => product i j (r + s • e))
      (innerPauli (spinor j) (spinor i) (fderiv ℝ (spherePart i) r e) / 2) 0 := by
    have hp := (((contDiff_spherePart i).differentiable (by simp) r).hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
    exact (((innerPauli (spinor j) (spinor i)).hasFDerivAt.comp_hasDerivAt 0 hp).const_add
      (spinorInner (spinor j) (spinor i))).div_const 2
  have hr0 : r + (0 : ℝ) • e = r := by simp
  have key := hasDerivAt_turn_phase hu (by rw [hr0]; exact product_ne_zero hov)
  rw [hr0] at key
  have hp : pderiv μ (fun t => lineBundle.transition i j t (ψ t)) r =
      (rate (spinor i) (spherePart i r) (fderiv ℝ (spherePart i) r e) -
        rate (spinor j) (spherePart i r) (fderiv ℝ (spherePart i) r e)) •
          (turn (change i j r) * generator) := by
    rw [← generator_turn, ← im_rate hov e]
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hr0.symm).unique key
  rw [hp, hs]
  show _ • generator * turn (change i j r) =
    turn (change i j r) * (_ • generator) - _
  have hl' : ∀ (c : ℝ) (a b : End3), (c • a) * b = c • (a * b) := fun _ _ _ => rfl
  have hr' : ∀ (c : ℝ) (a b : End3), a * (c • b) = c • (a * b) := fun c a b =>
    ContinuousLinearMap.comp_smul a c b
  rw [hl', hr', generator_turn, show EuclideanSpace.single μ (1 : ℝ) = e from rfl]
  module

end GaugeAnalysis.SphereMarking

end
