/-
The kernel of the extended Hessian at the product connection of the round three-sphere.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Lemmas.GaugeAnalysis.WebDegenerate
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianSymmetric
import Canon.Lemmas.GaugeAnalysis.WebIrregular

/-!
# The round three-sphere has no harmonic one-form

On the round three-sphere a one-form with values in the product bundle and zero curl is the
derivative of a section: it is one on each stereographic chart, and the overlap of the two charts
is connected.  So the pairs that the extended Hessian of the product connection annihilates have
no one-form part.  The constant sections are among them, so the connection is degenerate through
its sections alone.

## Main results

* `GaugeAnalysis.WebsExamples.exists_primitive_sphere`: closed one-forms are exact.
* `GaugeAnalysis.WebsExamples.sphere_kernel`: degenerate, and without one-forms in the kernel.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open InstantonWeb.FlatModel InstantonWeb.SphereModel InstantonWeb.CylinderModel
open GaugeAnalysis.Marking
open GaugeAnalysis.WebIrregular (productBundle productMarked axes_sphereCharts)

noncomputable section

namespace GaugeAnalysis.WebsExamples

attribute [local instance] InstantonWeb.SphereModel.fact_four

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The components of a one-form on space as a covector with values in `F`. -/
def covector (a : Fin 3 → F) : Coord 3 →L[ℝ] F :=
  ∑ μ, (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (a μ)

/-- The covector on a vector. -/
theorem covector_apply (a : Fin 3 → F) (v : Coord 3) : covector a v = ∑ μ, v μ • a μ := by
  simp [covector]

/-- The covector on a coordinate vector. -/
theorem covector_single (a : Fin 3 → F) (ν : Fin 3) :
    covector a (EuclideanSpace.single ν 1) = a ν := by
  fin_cases ν <;> simp [covector_apply]

/-- A closed one-form on space with values in the fixed space of an involution `S` has a primitive
with values there. -/
theorem exists_primitive_space [CompleteSpace F] (S : F →L[ℝ] F) (hS : ∀ a, S (S a) = a)
    {b : Coord 3 → Fin 3 → F} (hb : ∀ μ, ContDiff ℝ ∞ fun x => b x μ)
    (hfix : ∀ x μ, S (b x μ) = b x μ)
    (hc : ∀ x μ ν, pderiv μ (fun y => b y ν) x = pderiv ν (fun y => b y μ) x) :
    ∃ f : Coord 3 → F, ContDiff ℝ ∞ f ∧ (∀ x, S (f x) = f x) ∧
      ∀ x, HasFDerivAt f (covector (b x)) x := by
  set T : Fin 3 → F →L[ℝ] (Coord 3 →L[ℝ] F) := fun μ =>
    ContinuousLinearMap.smulRightL ℝ (Coord 3) F (EuclideanSpace.proj (𝕜 := ℝ) μ) with hT
  have hcov : (fun y => covector (b y)) = fun y => ∑ μ, T μ (b y μ) := rfl
  have hd : ∀ x, HasFDerivAt (fun y => covector (b y))
      (∑ μ, (T μ).comp (fderiv ℝ (fun y => b y μ) x)) x := fun x => by
    rw [hcov]
    exact HasFDerivAt.fun_sum fun μ _ =>
      (T μ).hasFDerivAt.comp x (((hb μ).differentiable (by simp)) x).hasFDerivAt
  have hsp : ∀ (a v : Coord 3) μ, fderiv ℝ (fun z => b z μ) a v =
      ∑ ν, v ν • pderiv ν (fun z => b z μ) a := fun a v μ => by
    have e : v = ∑ ν, v ν • EuclideanSpace.single ν (1 : ℝ) := by
      refine PiLp.ext fun ν => ?_
      simp [Pi.single_apply]
    conv_lhs => rw [e]
    simp [pderiv]
  obtain ⟨f, hf⟩ : ∃ f : Coord 3 → F, ∀ a ∈ univ, HasFDerivAt f (covector (b a)) a :=
    convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun a _ x y => by
        simp only [(hd a).fderiv, sum_apply, ContinuousLinearMap.comp_apply, hT,
          ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
          EuclideanSpace.proj, PiLp.proj_apply, hsp, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
          rw [hc a, mul_comm]
  have hf' : ∀ x, HasFDerivAt (fun y => (2 : ℝ)⁻¹ • (f y + S (f y))) (covector (b x)) x := by
    intro x
    refine (((hf x trivial).add (S.hasFDerivAt.comp x (hf x trivial))).const_smul
      (2 : ℝ)⁻¹).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show (2 : ℝ)⁻¹ • (covector (b x) v + S (covector (b x) v)) = covector (b x) v
    simp only [covector_apply, map_sum, map_smul, hfix, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨_, contDiff_infty_iff_fderiv.2 ⟨fun x => (hf' x).differentiableAt, ?_⟩, fun x => ?_,
    hf'⟩
  · rw [funext fun x => (hf' x).fderiv, hcov]
    exact ContDiff.sum fun μ _ => (T μ).contDiff.comp (hb μ)
  · rw [map_smul, map_add, hS, add_comm]

end Space

/-- The overlap of the two charts is the first one without its origin. -/
theorem mem_half_false_iff (x : Coord 3) :
    (signedPoint (standardSigns true) x : Four) ∈ half (standardSigns false) ↔ x ≠ 0 := by
  have hn : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  simp only [half, mem_ofPred_eq, signedPoint_apply]
  simp [standardSigns, div_lt_one hn, neg_div']
  constructor
  · rintro h rfl
    norm_num at h
  · intro hx
    nlinarith [norm_pos_iff.2 hx]

/-- **On the round sphere closed one-forms of the product bundle are exact.** -/
theorem exists_primitive_sphere {b : FrameOneForm sphereCharts}
    (hb : (productBundle sphereCharts axes_sphereCharts).IsOneForm b)
    (hc : ∀ i, ∀ x ∈ sphereCharts.domain i, ∀ μ ν, covCurl 0 b i x μ ν = 0) :
    ∃ γ, (productBundle sphereCharts axes_sphereCharts).IsZeroForm γ ∧
      ∀ i, ∀ x ∈ sphereCharts.domain i, b i x = covDeriv 0 γ i x := by
  have hf : ∀ i, ∃ f : Coord 3 → End3, ContDiff ℝ ∞ f ∧ (∀ x, star (f x) = -f x) ∧
      ∀ x, HasFDerivAt f (covector (b i x)) x := fun i =>
    let ⟨f, h1, h2, h3⟩ := exists_primitive_space (-(starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap)
      (fun a => show -star (-star a) = a by
        rw [show star (-star a) = -star (star a) from map_neg (starL' ℝ : End3 ≃L[ℝ] End3) (star a),
          star_star, neg_neg])
      (fun μ => contDiffOn_univ.1 (hb.1 i μ))
      (fun x μ => show -star (b i x μ) = b i x μ by rw [hb.2.2.1 i x μ, neg_neg]) fun x μ ν =>
      sub_eq_zero.1 (by simpa [covCurl] using hc i x trivial μ ν)
    ⟨f, h1, fun x => neg_eq_iff_eq_neg.1 (h2 x), h3⟩
  choose f hfs hfskew hfd using hf
  set V : Set (Coord 3) :=
    (fun x => (signedPoint (standardSigns true) x : Four)) ⁻¹' half (standardSigns false)
  set ψ : Coord 3 → Coord 3 := fun x => coords (standardSigns false)
    (signedPoint (standardSigns true) x)
  have hV : IsOpen V := (isOpen_half _).preimage (contDiff_signedPoint _).continuous
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    (contDiffOn_coords _).comp (contDiff_signedPoint _).contDiffOn fun _ h => h
  have hl : sphereCharts.IsLift true false V ψ :=
    ⟨hV, subset_univ _, fun _ _ => trivial, hψ, fun r hr => signedPoint_coords _ hr⟩
  have hd : ∀ r ∈ V, HasFDerivAt (fun x => f false (ψ x) - f true x) (0 : Coord 3 →L[ℝ] End3) r := by
    intro r hr
    have hψd := ((hψ.contDiffAt (hV.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
    refine (((hfd false (ψ r)).comp r hψd).sub (hfd true r)).congr_fderiv
      (ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
        fun μ => ?_))
    have h := hb.2.2.2 true false V ψ hl r hr (isFree_empty r) μ
    change (∑ ν, jacobian ψ r ν μ • b false (ψ r) ν) * 1 = 1 * b true r μ at h
    rw [mul_one, one_mul] at h
    show covector (b false (ψ r)) (fderiv ℝ ψ r (EuclideanSpace.basisFun (Fin 3) ℝ μ)) -
      covector (b true r) (EuclideanSpace.basisFun (Fin 3) ℝ μ) = 0
    rw [EuclideanSpace.basisFun_apply, covector_single, covector_apply, sub_eq_zero, ← h]
    simp [jacobian]
  have hconn : IsPreconnected V := by
    rw [show V = ({0} : Set (Coord 3))ᶜ from ext fun x => mem_half_false_iff x]
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) 0).2
  obtain ⟨c, hc'⟩ := hV.exists_is_const_of_fderiv_eq_zero hconn
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) fun r hr => (hd r hr).fderiv
  have h1 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ V := (mem_half_false_iff _).2 (by simp)
  have hcskew : star c = -c := by
    rw [← hc' _ h1]
    refine (map_sub (starL' ℝ : End3 ≃L[ℝ] End3) _ _).trans ?_
    show star (f false _) - star (f true _) = _
    exact (congrArg₂ (fun a b : End3 => a - b) (hfskew false _) (hfskew true _)).trans
      (neg_sub_neg _ _ |>.trans (neg_sub _ _).symm)
  let γ : FrameZeroForm sphereCharts := fun (i : Bool) x => cond i (f true x + c) (f false x)
  have hglue : ∀ x y, signedPoint (standardSigns false) y = signedPoint (standardSigns true) x →
      γ false y = γ true x := fun x y e => by
    have hx : x ∈ V := by
      show (signedPoint (standardSigns true) x : Four) ∈ half _
      rw [← e]; exact signedPoint_mem_half _ _
    have hy : ψ x = y := by
      show coords _ (signedPoint (standardSigns true) x : Four) = y
      rw [← e, coords_signedPoint]
    simp [γ, ← hy, ← hc' x hx]
  refine ⟨γ, ⟨fun i => ?_, fun i x hx => absurd (mem_univ x) hx, fun i x => ?_,
    fun i j U χ hl' r hr _ => ?_⟩, fun i x _ => funext fun μ => ?_⟩
  · cases i
    · exact (hfs false).contDiffOn
    · exact ((hfs true).add contDiff_const).contDiffOn
  · cases i
    · exact hfskew false x
    · refine (map_add (starL' ℝ : End3 ≃L[ℝ] End3) (f true x) c).trans ?_
      show star (f true x) + star c = -(f true x + c)
      exact (congrArg₂ (fun a b : End3 => a + b) (hfskew true x) hcskew).trans (neg_add _ _).symm
  · show γ j (χ r) * 1 = 1 * γ i r
    rw [mul_one, one_mul]
    have e : signedPoint (standardSigns j) (χ r) = signedPoint (standardSigns i) r :=
      hl'.2.2.2.2 r hr
    cases i <;> cases j
    · rw [← coords_signedPoint (standardSigns false) (χ r), e, coords_signedPoint]
    · exact (hglue _ _ e.symm).symm
    · exact hglue _ _ e
    · rw [← coords_signedPoint (standardSigns true) (χ r), e, coords_signedPoint]
  · have hγd : HasFDerivAt (γ i) (covector (b i x)) x := by
      cases i
      · exact hfd false x
      · exact (hfd true x).add_const c
    simp [covDeriv, pderiv, hγd.fderiv, covector_single]

set_option synthInstance.maxHeartbeats 80000 in
/-- **The product connection of the round sphere is degenerate, and only through sections**: no
pair that its extended Hessian annihilates has a one-form part. -/
theorem sphere_kernel :
    ¬ IsNondegenerate sphereMetric ([] : Perturbation sphereCharts univ ∅)
        (productMarked sphereCharts axes_sphereCharts).spin
        (productMarked sphereCharts axes_sphereCharts).form ∧
      ∀ u : FramePair sphereCharts,
        (productBundle sphereCharts axes_sphereCharts).IsZeroForm u.1 →
          (productBundle sphereCharts axes_sphereCharts).IsOneForm u.2 →
            (∀ i, ∀ x ∈ sphereCharts.domain i,
              (extendedHessian sphereMetric ([] : Perturbation sphereCharts univ ∅)
                  (productMarked sphereCharts axes_sphereCharts).spin
                  (productMarked sphereCharts axes_sphereCharts).form u).1 i x = 0 ∧
                (extendedHessian sphereMetric ([] : Perturbation sphereCharts univ ∅)
                  (productMarked sphereCharts axes_sphereCharts).spin
                  (productMarked sphereCharts axes_sphereCharts).form u).2 i x = 0) →
              u.2 = 0 := by
  have hA := isOriented_sphereCharts
  have hB := (productMarked sphereCharts axes_sphereCharts).isConnection
  have hF : ∀ i, ∀ x ∈ sphereCharts.domain i, ∀ μ ν,
      curvature (productMarked sphereCharts axes_sphereCharts).form i x μ ν = 0 :=
    fun i x _ => WebIrregular.curvature_zero sphereCharts i x
  refine ⟨fun hn => ?_, fun u hu1 hu2 hker => ?_⟩
  · have h := ((isNondegenerate_nil_iff _ _ hA hB hF).1 hn).1 (fun _ _ => generator)
      ⟨fun _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx, fun _ _ => star_generator,
        fun _ _ _ _ _ r _ _ => (mul_one generator).trans (one_mul generator).symm⟩
      fun i x _ => funext fun μ => by simp [covDeriv, pderiv, productMarked]
    exact GaugeAnalysis.generator_ne_zero (congrFun (congrFun h true) 0)
  let _ : MeasurableSpace Sphere3 := borel Sphere3
  have : BorelSpace Sphere3 := ⟨rfl⟩
  set B := (productMarked sphereCharts axes_sphereCharts).form
  set P := productBundle sphereCharts axes_sphereCharts
  have h0 : freePart sphereMetric B u = 0 := by
    have key : ∀ i x, (freePart sphereMetric B u).1 i x = 0 ∧
        (freePart sphereMetric B u).2 i x = 0 := fun i x => by
      obtain ⟨e1, e2⟩ := extendedHessian_nil_eq_freePart sphereMetric
        (productMarked sphereCharts axes_sphereCharts).spin B u (mem_univ x : x ∈ _)
      exact ⟨e1.symm.trans (hker i x trivial).1, e2.symm.trans (hker i x trivial).2⟩
    exact Prod.ext (funext₂ fun i x => (key i x).1) (funext₂ fun i x => (key i x).2)
  have hsec := freePart_section_eq_zero sphereMetric hA hB hF ⟨hu1, hu2⟩ h0
  have hz : ((0 : FrameZeroForm sphereCharts), u.2) ∈ pairForms P :=
    ⟨(pairForms P).zero_mem.1, hu2⟩
  have hone : freePart sphereMetric B (((0 : FrameZeroForm sphereCharts), u.2) : FramePair _) =
      0 := by
    have e : u = (1 : ℝ) • (((u.1, 0) : FramePair sphereCharts)) +
        ((0 : FrameZeroForm sphereCharts), u.2) := by
      rw [one_smul]; exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [e, freePart_smul_add sphereMetric hA hB
      (show (u.1, 0) ∈ pairForms P from ⟨hu1, (pairForms P).zero_mem.2⟩) hz, hsec, one_smul,
      zero_add] at h0
    exact h0
  have hcurl : ∀ i, ∀ x ∈ sphereCharts.domain i, ∀ μ ν, covCurl B u.2 i x μ ν = 0 :=
    fun i x hx => (starTwo_eq_zero_iff sphereMetric (covCurl_swap B u.2) hx).1 <| funext fun μ => by
      simpa [freePart, indicator_of_mem hx, covDeriv, pderiv] using
        congrFun (congrFun (congrFun (congrArg Prod.snd hone) i) x) μ
  obtain ⟨η, hη, he⟩ := exists_primitive_sphere hu2 hcurl
  have hη0 : ((η, 0) : FramePair sphereCharts) ∈ pairForms P := ⟨hη, (pairForms P).zero_mem.2⟩
  have ha : freePart sphereMetric B (η, 0) =
      (-1 : ℝ) • (((0 : FrameZeroForm sphereCharts), u.2) : FramePair _) + 0 := by
    rw [freePart_section]
    refine Prod.ext (funext₂ fun i x => ?_) (funext fun i => funext fun x => funext fun μ => ?_)
    · show (0 : End3) = (-1 : ℝ) • (0 : End3) + 0
      rw [smul_zero_end, add_zero]
    · show (sphereCharts.domain i).indicator (fun y μ => -covDeriv B η i y μ) x μ =
        (-1 : ℝ) • u.2 i x μ + 0
      rw [indicator_of_mem (show x ∈ sphereCharts.domain i from id (mem_univ x)),
        he i x trivial, add_zero]
      exact (neg_one_smul ℝ (covDeriv B η i x μ)).symm
  have hu0 : freePart sphereMetric B (η, 0) = 0 := by
    refine eq_zero_of_integral_pairProduct_self sphereMetric
      (freePart_mem sphereMetric hA hB hη0) ?_
    rw [← integral_pairProduct_freePart_symm _ sphereMetric hA hB
      (freePart_mem sphereMetric hA hB hη0) hη0, ha,
      freePart_smul_add sphereMetric hA hB hz (pairForms P).zero_mem, hone, freePart_zero]
    simp [pairProduct, pairDensity, Perturbation.innerDensity, innerEnd]
  rw [ha, add_zero] at hu0
  funext i x μ
  exact neg_eq_zero.1 ((neg_one_smul ℝ (u.2 i x μ)).symm.trans
    (congrFun (congrFun (congrFun (congrArg Prod.snd hu0) i) x) μ))

end GaugeAnalysis.WebsExamples

end
