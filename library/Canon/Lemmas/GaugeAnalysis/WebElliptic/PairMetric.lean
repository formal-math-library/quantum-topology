/-
The fibre metric of the bundle of pairs and the range of the extended Hessian.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebElliptic.CoreRange
import Canon.Lemmas.GaugeAnalysis.WebElliptic.GlobalGreen

/-!
# The range of the extended Hessian

A bifold metric and a metric of the manifold give the bundle of pairs a fibre metric whose integral
is the product of pairs of forms, for which the unperturbed extended Hessian is its own formal
adjoint.  So on a closed oriented bifold without singular set its range is the orthogonal of its
kernel, and it is bijective as soon as it is injective.

## Main definitions

* `GaugeAnalysis.pairMetric`: the fibre metric.

## Main results

* `GaugeAnalysis.exists_freeHessian_eq`: the range is the orthogonal of the kernel.
* `GaugeAnalysis.bijective_freeHessian`: injective operators are bijective.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Topology InnerProductSpace Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of two pairs of coefficients at a point of a chart, times the volume density. -/
def fibreProduct (g : BifoldMetric A) (i : A.Index) (x : Coord 3) :
    PairFibre 3 →ₗ[ℝ] PairFibre 3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => Real.sqrt (g.gram i x).det * innerEnd (a.1 : End3) (b.1 : End3) +
      Real.sqrt (g.gram i x).det *
        ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a.2 μ : End3) (b.2 ν : End3))
    (fun a a' b => by
      simp only [PairFibre.fst_add, PairFibre.snd_add, Submodule.coe_add, innerEnd_add_left,
        mul_add, Finset.sum_add_distrib]
      ring)
    (fun c a b => by
      simp only [PairFibre.fst_smul, PairFibre.snd_smul, Submodule.coe_smul,
        innerEnd_smul_left, Finset.mul_sum, smul_eq_mul, mul_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)
    (fun a b b' => by
      have h : ∀ u v w : End3, innerEnd u (v + w) = innerEnd u v + innerEnd u w := fun u v w => by
        rw [innerEnd_comm, innerEnd_add_left, innerEnd_comm v, innerEnd_comm w]
      simp only [PairFibre.fst_add, PairFibre.snd_add, Submodule.coe_add, h,
        mul_add, Finset.sum_add_distrib]
      ring)
    (fun c a b => by
      simp only [PairFibre.fst_smul, PairFibre.snd_smul, Submodule.coe_smul,
        innerEnd_smul_right, Finset.mul_sum, smul_eq_mul, mul_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of the product of two pairs of coefficients. -/
theorem fibreProduct_apply (g : BifoldMetric A) (i : A.Index) (x : Coord 3) (a b : PairFibre 3) :
    fibreProduct g i x a b = Real.sqrt (g.gram i x).det * innerEnd (a.1 : End3) (b.1 : End3) +
      Real.sqrt (g.gram i x).det *
        ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a.2 μ : End3) (b.2 ν : End3) :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density of two pairs of forms is the product of their coefficients. -/
theorem pairDensity_eq_fibreProduct (g : BifoldMetric A) {u v : FramePair A}
    (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) (i : A.Index) (x : Coord 3) :
    pairDensity g i u v x = fibreProduct g i x (pairValue u i x) (pairValue v i x) := by
  simp only [pairDensity, Perturbation.innerDensity, fibreProduct_apply,
    (components_eq hu i x).1, (components_eq hu i x).2, (components_eq hv i x).1,
    (components_eq hv i x).2]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of coefficients is symmetric. -/
theorem fibreProduct_comm (g : BifoldMetric A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (a b : PairFibre 3) : fibreProduct g i x a b = fibreProduct g i x b a := by
  simp only [fibreProduct_apply, innerEnd_comm (a.1 : End3)]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
    rw [inv_gram_symm g hx, innerEnd_comm]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of coefficients is positive. -/
theorem fibreProduct_pos (g : BifoldMetric A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    {a : PairFibre 3} (ha : a ≠ 0) : 0 < fibreProduct g i x a a := by
  have hs := sqrt_det_pos g hx
  rw [fibreProduct_apply, ← mul_add]
  refine mul_pos hs ?_
  by_cases h2 : (fun μ => (a.2 μ : End3)) = 0
  · have h2' : ∀ μ, a.2 μ = 0 := fun μ => Subtype.ext (congrFun h2 μ)
    have h1 : (a.1 : End3) ≠ 0 := fun h => ha (PairFibre.ext (Subtype.ext h) h2')
    have : 0 < innerEnd (a.1 : End3) (a.1 : End3) :=
      lt_of_le_of_ne (innerEnd_self_nonneg _) fun h => h1 (innerEnd_self_eq_zero h.symm)
    simpa [h2', innerEnd] using this
  · exact add_pos_of_nonneg_of_pos (innerEnd_self_nonneg _)
      (sum_inv_mul_innerEnd_pos (g.posDef_gram i x hx) h2)

variable (G : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

variable (P) in
/-- The product at a point, against the measure of `G`, as a continuous bilinear form. -/
def fibreForm (g : BifoldMetric A) (p : M) : PairFibre 3 →L[ℝ] PairFibre 3 →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap : (PairFibre 3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (PairFibre 3 →L[ℝ] ℝ)).toLinearMap
    ∘ₗ ((pullbackDensity G ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p))⁻¹ •
      fibreProduct g ((pairCore P).indexAt p).index
        (((pairCore P).indexAt p).toFun p))).toContinuousLinearMap

/-- The value of the form. -/
theorem fibreForm_apply (g : BifoldMetric A) (p : M) (a b : PairFibre 3) :
    fibreForm P G g p a b =
      (pullbackDensity G ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p))⁻¹ *
        fibreProduct g ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p) a b :=
  rfl

/-- The form is positive. -/
theorem fibreForm_pos (g : BifoldMetric A) (p : M) {a : PairFibre 3} (ha : a ≠ 0) :
    0 < fibreForm P G g p a a := by
  have hp := ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p)
  rw [fibreForm_apply]
  exact mul_pos (inv_pos.2 ((contDiffOn_pullbackDensity G _).2 _ hp)) (fibreProduct_pos g hp ha)

variable (P) in
/-- The fibre metric of the bundle of pairs. -/
def pairMetric (g : BifoldMetric A) : RiemannianMetric (pairCore P).Fiber where
  inner p := fibreForm P G g p
  symm p a b := by
    show fibreForm P G g p (show PairFibre 3 from a) (show PairFibre 3 from b) =
      fibreForm P G g p (show PairFibre 3 from b) (show PairFibre 3 from a)
    rw [fibreForm_apply, fibreForm_apply,
      fibreProduct_comm g (ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p))]
  pos p a ha := fibreForm_pos G g p (a := (show PairFibre 3 from a)) ha
  continuousAt p := by
    have h : Continuous fun a : PairFibre 3 => fibreForm P G g p a a :=
      (fibreForm P G g p).continuous.clm_apply continuous_id
    exact h.continuousAt
  isVonNBounded p :=
    _root_.isVonNBounded_setOf_posDef_lt_one (F := PairFibre 3) (fibreForm P G g p)
      fun a ha => fibreForm_pos G g p ha

/-- The product of two sections at a point is that of their pairs of forms. -/
theorem fibreForm_section (g : BifoldMetric A) (s t : PairSections P) (p : M) :
    fibreForm P G g p (s.1 p) (t.1 p) =
      pairProduct G g P (pairSectionsEquiv P s).1 (pairSectionsEquiv P t).1 p := by
  have hp := (pairCore P).mem_baseSet_at p
  have h : ∀ r : PairSections P, pairValue (pairSectionsEquiv P r).1 ((pairCore P).indexAt p).index
      (((pairCore P).indexAt p).toFun p) = r.1 p := fun r =>
    (pairSectionsEquiv_apply P r _ _).trans ((sectionValue_toFun P r hp).trans
      ((pairCore P).coordChange_self _ p hp _))
  rw [pairProduct, pairDensity_eq_fibreProduct g (pairSectionsEquiv P s).2
    (pairSectionsEquiv P t).2, div_eq_inv_mul]
  refine (fibreForm_apply G g p _ _).trans ?_
  exact congrArg₂ (fun a b => _ * fibreProduct g _ _ a b) (h s).symm (h t).symm

/-- The product of two pairs of forms is smooth. -/
theorem contMDiff_pairProduct (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (pairProduct G g P u v) := fun p => by
  obtain ⟨σ, hp⟩ := exists_chartSection_mem A p
  have hx := (A.isOpen_domain σ.index).mem_nhds (σ.mapsTo hp)
  have hc : ContDiffAt ℝ ∞ (fun x => pairDensity g σ.index u v x / pullbackDensity G σ.index x)
      (σ.toFun p) :=
    ((contDiffOn_pairDensity g hu hv σ.index).contDiffAt hx).div
      ((contDiffOn_pullbackDensity G σ.index).1.contDiffAt hx)
      ((contDiffOn_pullbackDensity G σ.index).2 _ (σ.mapsTo hp)).ne'
  refine (hc.contMDiffAt.comp p (σ.contMDiffOn_toFun.contMDiffAt
    (σ.isOpen_baseSet.mem_nhds hp))).congr_of_eventuallyEq ?_
  filter_upwards [σ.isOpen_baseSet.mem_nhds hp] with q hq
  rw [Function.comp_apply, ← pairProduct_chart G g hu hv (σ.mapsTo hq), σ.chart_toFun q hq]

variable [CompactSpace M] [T2Space M]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- A pair of forms orthogonal to the kernel of the unperturbed Hessian is in its range. -/
theorem exists_freeHessian_eq [MeasurableSpace M] [BorelSpace M] (g : BifoldMetric A)
    (hA : A.IsOriented) (hB : P.IsConnection B) (v : pairForms P)
    (hperp : ∀ z : pairForms P, freeHessian g hA hB z = 0 →
      ∫ p, pairProduct G g P z.1 v.1 p ∂Riemannian.volumeMeasure G = 0) :
    ∃ u, freeHessian g hA hB u = v := by
  have : ∀ p, IsTopologicalAddGroup ((pairCore P).Fiber p) := fun _ =>
    (inferInstance : IsTopologicalAddGroup (PairFibre 3))
  have : ∀ p, ContinuousConstSMul ℝ ((pairCore P).Fiber p) := fun _ =>
    (inferInstance : ContinuousConstSMul ℝ (PairFibre 3))
  have hfree : ∀ s : PairSections P, pairSectionsEquiv P (freeOperator g hA hB s) =
      freeHessian g hA hB (pairSectionsEquiv P s) := fun s =>
    (pairSectionsEquiv P).apply_symm_apply _
  have hint : ∀ s t : PairSections P,
      ∫ p, (pairMetric P G g).inner p (s.1 p) (t.1 p) ∂Riemannian.volumeMeasure G =
        ∫ p, pairProduct G g P (pairSectionsEquiv P s).1 (pairSectionsEquiv P t).1 p
          ∂Riemannian.volumeMeasure G := fun s t =>
    integral_congr_ae (Eventually.of_forall fun p => fibreForm_section G g s t p)
  obtain ⟨s, hs⟩ := exists_apply_eq_of_symm G (pairMetric P G g)
    (fun s t => (contMDiff_pairProduct G g (pairSectionsEquiv P s).2
      (pairSectionsEquiv P t).2).congr fun p => fibreForm_section G g s t p)
    le_rfl (isEllipticOperator_freeOperator g hA hB)
    (fun s t => by
      refine (hint _ t).trans (Eq.trans ?_ (hint s _).symm)
      rw [hfree, hfree]
      exact integral_pairProduct_freePart_symm G g hA hB (pairSectionsEquiv P s).2
        (pairSectionsEquiv P t).2)
    ((pairSectionsEquiv P).symm v) fun w hw => by
      refine (hint w _).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      refine hperp _ ?_
      rw [← hfree, hw, map_zero]
  exact ⟨pairSectionsEquiv P s, by rw [← hfree, hs, LinearEquiv.apply_symm_apply]⟩

/-- An injective unperturbed Hessian is bijective. -/
theorem bijective_freeHessian (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    (h : ∀ z : pairForms P, freeHessian g hA hB z = 0 → z = 0) :
    Function.Bijective (freeHessian g hA hB : pairForms P → pairForms P) := by
  refine ⟨(injective_iff_map_eq_zero _).2 h, fun v => ?_⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := Coord 3)
  refine exists_freeHessian_eq G g hA hB v fun z hz => ?_
  simp [h z hz, pairProduct, pairDensity, Perturbation.innerDensity, innerEnd]

end GaugeAnalysis

end
