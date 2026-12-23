/-
The Gram matrix of the connection forms of a family of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConnectionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.LogDet

/-!
# The Gram matrix of a frame of connection forms

The Gram operator of a frame of connection forms is given by a positive definite matrix, and the
trace of the connection of the bundle of twisted forms is the derivative of the logarithm of its
determinant.

## Main definition

* `FurtherTheory.Faithful.IsConnectionFrame.formGram`: the Gram matrix.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.posDef_formGram`
* `FurtherTheory.Faithful.IsConnectionFrame.traceCLM_christoffel`
-/

open Complex MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexOrder ContDiff Manifold MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

/-- The trace of the operator of a matrix. -/
theorem traceCLM_toEuclideanCLM (M : Matrix (Fin m) (Fin m) ℂ) :
    traceCLM (EuclideanSpace ℂ (Fin m)) (Matrix.toEuclideanCLM (𝕜 := ℂ) M) = M.trace := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin m) ℂ),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, ContinuousLinearMap.coe_coe]
  simp [Matrix.ofLp_toEuclideanCLM]

/-- The adjoint of the linear map of a family of forms. -/
theorem formsCLM_adjoint_single (f : Fin m → Matrix (Fin n) (Fin n) ℂ) (c : Fin m) :
    ((formsCLM n m f)†) (EuclideanSpace.single c 1) = toVec (star (f c)) := by
  refine ext_inner_right ℂ fun v => ?_
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_toVec, star_star,
    EuclideanSpace.inner_single_left, formsCLM_toVec, map_one, one_mul]

/-- **The Gram operator is positive.** -/
theorem FormFrame.isPositive_gram {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (F : FormFrame ι U κ V W) (hχ : IsCutoff ι χ) {s : E} (hs : s ∈ U) :
    (F.gram χ s).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).2 fun x => ?_
  have hcont := F.continuousOn_frame hs
  have hT : ContinuousOn (fun z => F.frame (s, z) ∘L (F.frame (s, z))†) upperHalfPlaneSet :=
    hcont.clm_comp ((adjointReal V W).continuous.comp_continuousOn hcont)
  let L : (W →L[ℂ] W) →L[ℂ] ℂ := innerSL ℂ x ∘L ContinuousLinearMap.apply ℂ W x
  have e := (L.restrictScalars ℝ).integral_comp_comm (integrable_cutoff hχ hT)
  have e1 : inner ℂ x (F.gram χ s x) = ((∫ z, χ z * ‖((F.frame (s, z))†) x‖ ^ 2 : ℝ) : ℂ) := by
    refine e.symm.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
      integral_ofReal)
    beta_reduce
    rw [map_smul]
    change χ z • inner ℂ x (F.frame (s, z) (((F.frame (s, z))†) x)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    simp
  rw [← inner_conj_symm, e1, conj_ofReal]
  exact ⟨rfl, integral_nonneg fun z => mul_nonneg (hχ.nonneg z) (by positivity)⟩

namespace IsConnectionFrame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hB : IsConnectionFrame h F U B) {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} {s : Fin m → ℂ}

variable (B χ) in
/-- The Gram matrix of the forms of the frame. -/
def formGram (s : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a c => ∫ z, χ z • (form B a (s, z) * star (form B c (s, z))).trace

include hB

/-- The frame is given by the forms. -/
theorem formFrame_frame (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (p : (Fin m → ℂ) × ℂ) :
    (hB.formFrame hι).frame p = formsCLM n m fun a => form B a p :=
  rfl

/-- The Gram matrix is the matrix of the Gram operator. -/
theorem gram_eq (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) :
    (hB.formFrame hι).gram χ s = Matrix.toEuclideanCLM (𝕜 := ℂ) (formGram B χ s) := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext
    fun c => ?_)
  have hcont := (hB.formFrame hι).continuousOn_frame hs
  have hT : ContinuousOn (fun z => (hB.formFrame hι).frame (s, z) ∘L
      ((hB.formFrame hι).frame (s, z))†) upperHalfPlaneSet :=
    hcont.clm_comp ((adjointReal _ _).continuous.comp_continuousOn hcont)
  ext a
  let L : (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ] ℂ :=
    EuclideanSpace.proj a ∘L ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single c 1)
  have hL : ∀ T, L T = T (EuclideanSpace.single c 1) a := fun _ => rfl
  have e := (L.restrictScalars ℝ).integral_comp_comm (integrable_cutoff hχ hT)
  simp only [map_smul, ContinuousLinearMap.coe_restrictScalars', hL,
    ContinuousLinearMap.comp_apply, hB.formFrame_frame, formsCLM_adjoint_single,
    formsCLM_toVec] at e
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine e.symm.trans ?_
  simp [Matrix.ofLp_toEuclideanCLM, formGram]

/-- **The Gram matrix is positive definite.** -/
theorem posDef_formGram (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ) (hs : s ∈ U) : (formGram B χ s).PosDef := by
  have e := hB.gram_eq hι hχ hs
  have h1 := (hB.formFrame hι).isPositive_gram hχ hs
  have h2 := (hB.formFrame hι).isUnit_gram hp hχ hs
  rw [e] at h1 h2
  refine (Matrix.PosSemidef.posDef_iff_isUnit ?_).2 ?_
  · rw [← ContinuousLinearMap.isPositive_toLinearMap_iff] at h1
    exact Matrix.isPositive_toEuclideanLin_iff.1 h1
  · exact (MulEquiv.isUnit_map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ))).1 h2

/-- The Gram matrix is smooth. -/
theorem contDiffAt_formGram (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hχ : IsCutoff ι χ) (hs : s ∈ U) : ContDiffAt ℝ ∞ (formGram B χ) s := by
  refine contDiffAt_matrix_iff.2 fun a c => ?_
  let L : (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ] ℂ :=
    EuclideanSpace.proj a ∘L ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single c 1)
  have h1 := ((hB.formFrame hι).contDiffOn_gram hχ).contDiffAt (hB.isOpen.mem_nhds hs)
  refine ((L.restrictScalars ℝ).contDiff.contDiffAt.comp s h1).congr_of_eventuallyEq ?_
  filter_upwards [hB.isOpen.mem_nhds hs] with r hr
  change _ = (hB.formFrame hι).gram χ r (EuclideanSpace.single c 1) a
  rw [hB.gram_eq hι hχ hr]
  simp [Matrix.ofLp_toEuclideanCLM]

/-- **The trace of the connection of the bundle of forms** is the derivative of the logarithm of the
determinant of the Gram matrix. -/
theorem traceCLM_christoffel (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ) (a : Fin m) (hs : s ∈ U) :
    traceCLM (EuclideanSpace ℂ (Fin m)) ((hB.formFrame hι).christoffel χ a s) =
      dHol (Pi.single a 1) (fun r => (Real.log (formGram B χ r).det.re : ℂ)) s := by
  let T : Matrix (Fin m) (Fin m) ℂ →L[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  have hT : ∀ M, T M = Matrix.toEuclideanCLM (𝕜 := ℂ) M := fun _ => rfl
  have hG := (hB.contDiffAt_formGram hι hχ hs).differentiableAt (by simp)
  have hU := hB.isOpen.mem_nhds hs
  have e1 : cderiv (holVector (Pi.single a 1)) ((hB.formFrame hι).gram χ) s =
      T (cderiv (holVector (Pi.single a 1)) (formGram B χ) s) := by
    rw [← cderiv_clm T hG]
    exact cderiv_congr (eventually_of_mem hU fun r hr => hB.gram_eq hι hχ hr)
  have e2 : Ring.inverse ((hB.formFrame hι).gram χ s) = T (formGram B χ s)⁻¹ := by
    obtain ⟨u, hu⟩ := (hB.posDef_formGram hι hp hχ hs).isUnit
    rw [hB.gram_eq hι hχ hs, ← hu, ← Matrix.coe_units_inv]
    exact Ring.inverse_unit (Units.map
      (MonoidHomClass.toMonoidHom (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ))) u)
  rw [(hB.formFrame hι).trace_christoffel hp hχ a hs, ← (cderiv_holVector _ _ _).1,
    cderiv_log_det hG]
  · change traceCLM _ (cderiv (holVector (Pi.single a 1)) ((hB.formFrame hι).gram χ) s ∘L _) = _
    rw [e1, e2, Matrix.trace_mul_comm, ← traceCLM_toEuclideanCLM, map_mul]
    rfl
  · filter_upwards [hU] with r hr
    have h1 := (hB.posDef_formGram hι hp hχ hr).det_pos
    exact ⟨(Complex.lt_def.1 h1).1, (Complex.lt_def.1 h1).2.symm⟩

end IsConnectionFrame

end FurtherTheory.Faithful
