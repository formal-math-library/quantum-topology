/-
The extended Hessians on jets of pairs with quaternion values.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.FullHessian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Intertwined
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields

/-!
# The extended Hessians in the model of jets

On jets of class `L²_1` the extended Hessian at a connection is the operator of Dirac type of the
frame plus a bounded symmetric field. Its eigenvectors are smooth: those with imaginary values are
those of the operator on smooth pairs, and those with real values do not depend on the connection.
The flow from the trivial connection to its transform by a gauge transformation is twice the flow
of the left multiplication.

## Main definitions

* `FarTopology.InstantonClosed.hessianTerm`: the bounded part.
* `FarTopology.InstantonClosed.fieldsLp`: smooth imaginary fields as square integrable functions.
* `FarTopology.InstantonClosed.realEigenspace`: the eigenvectors with real values.

## Main results

* `FarTopology.InstantonClosed.eigenspace_hessianJet`: the eigenspaces.
* `FarTopology.InstantonClosed.boundedFlow_hessianTerm`: the flow of a loop.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed SpectralFlow SpectralFlow.CompactResolvent

/-- A bounded perturbation of a symmetric operator is symmetric on its domain. -/
theorem inner_perturbed {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}
    (hT : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {K : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗) (a b : X) :
    ⟪perturbed j T K a, j b⟫ = ⟪j a, perturbed j T K b⟫ := by
  rw [perturbed_apply, perturbed_apply, inner_add_left, inner_add_right, hT, hK]

/-- The inner product of square integrable functions through representatives. -/
theorem inner_eq_integral_of_ae {X F : Type*} {m : MeasurableSpace X} {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : Lp F 2 ν} {φ ψ : X → F}
    (hf : f =ᵐ[ν] φ) (hg : g =ᵐ[ν] ψ) : ⟪f, g⟫ = ∫ x, ⟪φ x, ψ x⟫ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]

/-- A combination of inner products with one function, through representatives. -/
theorem inner_sub_eq_integral_of_ae {X F : Type*} {m : MeasurableSpace X} {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v f g : Lp F 2 ν) (μ : ℝ) {φ ψ : X → F}
    (hf : f =ᵐ[ν] φ) (hg : g =ᵐ[ν] ψ) :
    ⟪v, f⟫ - μ * ⟪v, g⟫ = ∫ x, (⟪v x, φ x⟫ - μ * ⟪v x, ψ x⟫) ∂ν := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_sub (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul μ)]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]

/-- Eigenvectors of the partially defined operator of a pair of maps. -/
theorem mem_eigenspace_toPMap_pair_iff {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}
    (hj : Function.Injective j) {μ : ℝ} {h : 𝓗} :
    h ∈ eigenspace (toPMap j T) μ ↔ ∃ b, T b = μ • j b ∧ j b = h := by
  rw [CompactResolvent.eigenspace_toPMap hj, Submodule.mem_map]
  refine exists_congr fun b => and_congr ?_ Iff.rfl
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The values of jets. -/
abbrev jetIncl : ↥(frameSobolevJets PairSpace e.isFrame) →L[ℝ]
    Lp PairSpace 2 (frameVolume e.toFun) :=
  SeibergWitten.jetValue e.isFrame PairSpace

/-- The operator of Dirac type of the frame. -/
abbrev jetDirac : ↥(frameSobolevJets PairSpace e.isFrame) →L[ℝ]
    Lp PairSpace 2 (frameVolume e.toFun) :=
  diracL e.isFrame hessianSymbol _ (isFrameChange_one (I := 𝓡 3) (M := M))

/-- The field of order zero that the extended Hessian adds to the operator of the frame. -/
def hessianField {A : Form M} (hA : IsConnection A) : C(M, PairSpace →L[ℝ] PairSpace) :=
  ⟨fun x => orderZeroAt e A x -
      halfDivergence e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x, by
    refine (contMDiff_orderZeroAt e hA).continuous.sub ?_
    have hd := (continuous_diracAt (σ := hessianSymbol) e.isFrame
      (isFrameChange_one (I := 𝓡 3) (M := M))).clm_comp
        (continuous_const (y := ContinuousLinearMap.inl ℝ PairSpace (Fin 3 → PairSpace)))
    refine hd.congr fun x => ContinuousLinearMap.ext fun p => ?_
    simp [diracAt_apply]⟩

/-- The bounded part of the extended Hessian. -/
def hessianTerm {A : Form M} (hA : IsConnection A) :
    Lp PairSpace 2 (frameVolume e.toFun) →L[ℝ] Lp PairSpace 2 (frameVolume e.toFun) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  fieldOp (frameVolume e.toFun) (hessianField e hA)

omit [T2Space M] in
/-- The bounded part is pointwise. -/
theorem coeFn_hessianTerm {A : Form M} (hA : IsConnection A)
    (f : Lp PairSpace 2 (frameVolume e.toFun)) :
    hessianTerm e hA f =ᵐ[frameVolume e.toFun] fun x => hessianField e hA x (f x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  exact coeFn_fieldOp (frameVolume e.toFun) _ f

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The operator of the frame and the half divergence. -/
theorem diracFun_one_frame (φ : M → PairSpace) (x : M) :
    diracFun e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) φ x =
      (∑ a, hessianSymbol a (frameDeriv e.toFun a φ x)) +
        halfDivergence e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x (φ x) := by
  simp [diracFun, diracAt_apply, Matrix.one_apply]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The extended Hessian in terms of the operator of the frame. -/
theorem fullHessian_eq_diracFun (A : Form M) (φ : M → PairSpace) (x : M) :
    fullHessian e A φ x =
      diracFun e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) φ x +
        (orderZeroAt e A x -
          halfDivergence e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
            (φ x) := by
  rw [diracFun_one_frame, fullHessian, _root_.sub_apply]
  abel

/-- On smooth functions the perturbed operator is the extended Hessian. -/
theorem coeFn_perturbed_smoothJet {A : Form M} (hA : IsConnection A)
    (φ : SmoothFun PairSpace (𝓡 3) M) :
    perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA) (smoothJet e.isFrame φ)
      =ᵐ[frameVolume e.toFun] fullHessian e A φ.1 := by
  filter_upwards [Lp.coeFn_add (jetDirac e (smoothJet e.isFrame φ))
      (hessianTerm e hA (jetIncl e (smoothJet e.isFrame φ))),
    coeFn_hessianTerm e hA (jetIncl e (smoothJet e.isFrame φ)), coeFn_smoothJet e.isFrame φ,
    coeFn_diracL_smoothJet (σ := hessianSymbol) e.isFrame
      (isFrameChange_one (I := 𝓡 3) (M := M)) φ] with x h1 h2 h3 h4
  rw [perturbed_apply, h1, Pi.add_apply, h2, h3, h4, fullHessian_eq_diracFun]
  rfl

/-- The bounded part is symmetric. -/
theorem hessianTerm_mem_symmOps {A : Form M} (hA : IsConnection A) :
    hessianTerm e hA ∈ symmOps (Lp PairSpace 2 (frameVolume e.toFun)) := by
  set K := hessianTerm e hA
  set j := jetIncl e
  let comp : Fin 4 → PairSpace →L[ℝ] ℍ[ℝ] := PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ])
  let un : (M → PairSpace) → Pair M := fun φ => (fun y => φ y 0, fun a y => φ y a.succ)
  have hun : ∀ φ, pairVec (un φ) = φ := fun φ => funext fun y => by
    ext k : 1
    fin_cases k <;> rfl
  refine mem_symmOps_of_perturbed (T := jetDirac e) (j := j)
    (inner_diracL isCliffordSystem_hessianSymbol e.isFrame _) (smoothJet e.isFrame) (fun d hd => ?_)
    fun φ ψ => ?_
  · refine eq_zero_of_forall_smooth (he := e.isFrame) fun ψ hψ => ?_
    refine (integral_congr_ae ?_).trans ((L2.inner_def _ _).symm.trans (hd ⟨ψ, hψ⟩))
    exact (coeFn_smoothJet e.isFrame ⟨ψ, hψ⟩).mono fun x hx =>
      congrArg (fun w => ⟪(d : M → PairSpace) x, w⟫) hx.symm
  · refine (inner_eq_integral_of_ae (coeFn_perturbed_smoothJet e hA φ)
      (coeFn_smoothJet e.isFrame ψ)).trans (Eq.trans ?_ (inner_eq_integral_of_ae
        (coeFn_smoothJet e.isFrame φ) (coeFn_perturbed_smoothJet e hA ψ)).symm)
    have hu : ∀ φ : SmoothFun PairSpace (𝓡 3) M, fullHessian e A φ.1 =
        pairVec (extendedHessian e A (un φ.1)) := fun φ => funext fun x => by
      rw [← fullHessian_pairVec e A (u := un φ.1) ((comp 0).contMDiff.comp φ.2)
        (fun c => (comp c.succ).contMDiff.comp φ.2), hun]
    simp only [hu]
    conv_lhs => rw [← hun ψ.1]
    conv_rhs => rw [← hun φ.1]
    simp only [inner_pairVec]
    exact integral_inner_extendedHessian e A hA _ _ ((comp 0).contMDiff.comp φ.2)
      (fun c => (comp c.succ).contMDiff.comp φ.2) ((comp 0).contMDiff.comp ψ.2)
      fun c => (comp c.succ).contMDiff.comp ψ.2

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of a smooth imaginary field are smooth. -/
theorem contMDiff_fieldValues (v : PairFields e) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ fun x => ((v x).1 : PairSpace) :=
  imaginaryValues.subtypeL.contMDiff.comp v.contMDiff

/-- The smooth imaginary fields as square integrable functions. -/
def fieldsLp : PairFields e →ₗ[ℝ] Lp PairSpace 2 (frameVolume e.toFun) where
  toFun v := jetIncl e (smoothJet e.isFrame ⟨_, contMDiff_fieldValues e v⟩)
  map_add' v w := Lp.ext (by
    filter_upwards [coeFn_smoothJet e.isFrame ⟨_, contMDiff_fieldValues e (v + w)⟩,
      coeFn_smoothJet e.isFrame ⟨_, contMDiff_fieldValues e v⟩,
      coeFn_smoothJet e.isFrame ⟨_, contMDiff_fieldValues e w⟩,
      Lp.coeFn_add (jetIncl e (smoothJet e.isFrame ⟨_, contMDiff_fieldValues e v⟩))
        (jetIncl e (smoothJet e.isFrame ⟨_, contMDiff_fieldValues e w⟩))] with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3]
    rfl)
  map_smul' c v := Lp.ext (by
    filter_upwards [coeFn_smoothJet e.isFrame ⟨_, contMDiff_fieldValues e (c • v)⟩,
      coeFn_smoothJet e.isFrame ⟨_, contMDiff_fieldValues e v⟩,
      Lp.coeFn_smul c (jetIncl e (smoothJet e.isFrame ⟨_, contMDiff_fieldValues e v⟩))]
      with x h1 h2 h3
    rw [RingHom.id_apply, h3, Pi.smul_apply, h1, h2]
    rfl)

/-- The value of a field as a function. -/
theorem coeFn_fieldsLp (v : PairFields e) :
    fieldsLp e v =ᵐ[frameVolume e.toFun] fun x => ((v x).1 : PairSpace) :=
  coeFn_smoothJet e.isFrame _

/-- A field is determined by its function. -/
theorem fieldsLp_injective : Function.Injective (fieldsLp e) := fun v w h => by
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have h1 := (coeFn_fieldsLp e v).symm
  rw [h] at h1
  replace h1 := h1.trans (coeFn_fieldsLp e w)
  exact FrameFields.ext' (funext fun x => Subtype.ext (congrFun
    ((Continuous.ae_eq_iff_eq _ (contMDiff_fieldValues e v).continuous
      (contMDiff_fieldValues e w).continuous).1 h1) x))

/-- The imaginary part of square integrable functions. -/
def imaginaryOp :
    Lp PairSpace 2 (frameVolume e.toFun) →L[ℝ] Lp PairSpace 2 (frameVolume e.toFun) :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  fieldOp (frameVolume e.toFun) ⟨fun _ => componentMap imaginaryComponent, continuous_const⟩

omit [T2Space M] in
/-- The imaginary part is pointwise. -/
theorem coeFn_imaginaryOp (f : Lp PairSpace 2 (frameVolume e.toFun)) :
    imaginaryOp e f =ᵐ[frameVolume e.toFun] fun x => componentMap imaginaryComponent (f x) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  exact coeFn_fieldOp (frameVolume e.toFun) _ f

/-- The imaginary part keeps the fields. -/
theorem imaginaryOp_fieldsLp (v : PairFields e) : imaginaryOp e (fieldsLp e v) = fieldsLp e v :=
  Lp.ext (by
    filter_upwards [coeFn_imaginaryOp e (fieldsLp e v), coeFn_fieldsLp e v] with x h1 h2
    rw [h1, h2]
    ext k : 1
    simp [imaginaryComponent, (v x).2 k])

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- On imaginary fields the operator is the extended Hessian. -/
theorem coe_extendedHessianEnd {A : Form M} (hA : IsConnection A) (v : PairFields e) (x : M) :
    ((extendedHessianEnd hA v x).1 : PairSpace) =
      fullHessian e A (fun y => ((v y).1 : PairSpace)) x := by
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair v
  rw [← pairVec_toPair, toPair_extendedHessianEnd, ← fullHessian_pairVec e A h1 fun a => (h2 a).1]
  exact congrArg (fullHessian e A · x) (funext (pairVec_toPair v))

/-- **Eigenvectors in the model of jets are smooth eigenfunctions.** -/
theorem mem_eigenspace_hessianJet_iff {A : Form M} (hA : IsConnection A) {μ : ℝ}
    {h : Lp PairSpace 2 (frameVolume e.toFun)} :
    h ∈ eigenspace (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))) μ ↔
      ∃ φ : M → PairSpace, ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ ∧
        h =ᵐ[frameVolume e.toFun] φ ∧ ∀ x, fullHessian e A φ x = μ • φ x := by
  have := SeibergWitten.isFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  set j := jetIncl e
  set T := perturbed j (jetDirac e) (hessianTerm e hA)
  have hinj : Function.Injective j := SeibergWitten.injective_jetValue e.isFrame
  rw [mem_eigenspace_toPMap_pair_iff hinj]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hsym : ∀ c, ⟪T b, j c⟫ = ⟪j b, T c⟫ :=
      inner_perturbed (inner_diracL isCliffordSystem_hessianSymbol e.isFrame _)
        (hessianTerm_mem_symmOps e hA) b
    have hweak : ∀ ψ : M → PairSpace, ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ ψ → HasCompactSupport ψ →
        ∫ x, (⟪j b x, ∑ i, hessianSymbol i (frameDeriv e.toFun i ψ x)⟫ +
          ⟪(ContinuousLinearMap.adjoint (orderZeroAt e A x) -
            μ • ContinuousLinearMap.id ℝ PairSpace) (j b x), ψ x⟫) ∂frameVolume e.toFun =
        ∫ x, ⟪(0 : PairSpace), ψ x⟫ ∂frameVolume e.toFun := fun ψ hψ _ => by
      have h1 : ⟪j b, T (smoothJet e.isFrame ⟨ψ, hψ⟩)⟫ -
          μ * ⟪j b, j (smoothJet e.isFrame ⟨ψ, hψ⟩)⟫ = 0 := by
        rw [← hsym, hb, real_inner_smul_left, sub_self]
      refine (integral_congr_ae ?_).trans (((inner_sub_eq_integral_of_ae (j b) _ _ μ
        (coeFn_perturbed_smoothJet e hA ⟨ψ, hψ⟩)
        (coeFn_smoothJet e.isFrame ⟨ψ, hψ⟩)).symm.trans h1).trans (by simp))
      refine ae_of_all _ fun x => ?_
      simp only [fullHessian, inner_add_right, _root_.sub_apply, inner_sub_left,
        ContinuousLinearMap.adjoint_inner_left, _root_.smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left]
      ring
    obtain ⟨φ, hφ, hbφ⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution e.isFrame
      inner_hessianSymbol hessianSymbol_clifford
      (((LinearMap.toContinuousLinearMap
        { toFun := fun L : PairSpace →L[ℝ] PairSpace => ContinuousLinearMap.adjoint L
          map_add' := fun L L' => map_add _ L L'
          map_smul' := fun c L => by simp }).contMDiff.comp
          (contMDiff_orderZeroAt e hA)).sub contMDiff_const)
      (Lp.memLp (j b)) contMDiff_const hweak
    have hjet : smoothJet e.isFrame ⟨φ, hφ⟩ = b :=
      hinj (Lp.ext ((coeFn_smoothJet e.isFrame _).trans hbφ.symm))
    refine ⟨φ, hφ, hbφ, congrFun ((Continuous.ae_eq_iff_eq (frameVolume e.toFun) ?_
      (hφ.continuous.const_smul μ)).1 ?_)⟩
    · exact (continuous_finsetSum _ fun a _ => (hessianSymbol a).continuous.comp
        (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a).continuous hφ
          (by simp))).add ((contMDiff_orderZeroAt e hA).continuous.clm_apply hφ.continuous)
    · have h2 := coeFn_perturbed_smoothJet e hA ⟨φ, hφ⟩
      rw [hjet, show perturbed j (jetDirac e) (hessianTerm e hA) b = _ from hb] at h2
      filter_upwards [h2, Lp.coeFn_smul μ (j b), hbφ] with x e1 e2 e3
      rw [← e1, e2, Pi.smul_apply, show (j b : M → PairSpace) x = φ x from e3]
      rfl
  · rintro ⟨φ, hφ, hh, he⟩
    refine ⟨smoothJet e.isFrame ⟨φ, hφ⟩, Lp.ext ?_,
      Lp.ext ((coeFn_smoothJet e.isFrame ⟨φ, hφ⟩).trans hh.symm)⟩
    filter_upwards [coeFn_perturbed_smoothJet e hA ⟨φ, hφ⟩, coeFn_smoothJet e.isFrame ⟨φ, hφ⟩,
      Lp.coeFn_smul μ (j (smoothJet e.isFrame ⟨φ, hφ⟩))] with x e1 e2 e3
    exact e1.trans ((he x).trans ((congrArg (μ • ·) e2.symm).trans e3.symm))

/-- The eigenvectors with real values, at the trivial connection. -/
def realEigenspace (μ : ℝ) : Submodule ℝ (Lp PairSpace 2 (frameVolume e.toFun)) :=
  eigenspace (toPMap (jetIncl e)
      (perturbed (jetIncl e) (jetDirac e) (hessianTerm e (isConnection_trivial (M := M))))) μ ⊓
    LinearMap.ker ((imaginaryOp e).toLinearMap)

/-- **The eigenspaces split** into the imaginary fields and the real values, the latter free of
the connection. -/
theorem eigenspace_hessianJet {A : Form M} (hA : IsConnection A) (μ : ℝ) :
    eigenspace (toPMap (jetIncl e) (perturbed (jetIncl e) (jetDirac e) (hessianTerm e hA))) μ =
      (eigenspace ((extendedHessianEnd hA).toPMap ⊤) μ).map (fieldsLp e) ⊔ realEigenspace e μ := by
  refine le_antisymm (fun h hh => ?_) (sup_le ?_ ?_)
  · obtain ⟨φ, hφ, hhφ, heq⟩ := (mem_eigenspace_hessianJet_iff e hA).1 hh
    set i : M → PairSpace := fun x => componentMap imaginaryComponent (φ x)
    set r : M → PairSpace := fun x => componentMap realComponent (φ x)
    have hi : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ i := (componentMap imaginaryComponent).contMDiff.comp hφ
    have hr : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ r := (componentMap realComponent).contMDiff.comp hφ
    have hmem : ∀ p : PairSpace, componentMap imaginaryComponent p ∈ imaginaryValues := fun p k => by
      simp [imaginaryComponent]
    let v : PairFields e := FrameFields.mk e.isFrame
      (fun x => (componentMap imaginaryComponent).codRestrict imaginaryValues hmem (φ x))
      (((componentMap imaginaryComponent).codRestrict imaginaryValues hmem).contMDiff.comp hφ)
    have hv : v ∈ eigenspace ((extendedHessianEnd hA).toPMap ⊤) μ := by
      rw [mem_eigenspace_toPMap_iff]
      refine FrameFields.ext' (funext fun x => Subtype.ext ?_)
      rw [coe_extendedHessianEnd e hA]
      show fullHessian e A i x = μ • i x
      rw [fullHessian_componentMap e A _ (componentMap_imaginaryComponent_orderZeroAt e A) hφ, heq,
        map_smul]
    obtain ⟨w, hw⟩ : ∃ w, w = h - fieldsLp e v := ⟨_, rfl⟩
    rw [show h = fieldsLp e v + w by rw [hw, add_sub_cancel]]
    refine Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) ⟨?_, ?_⟩
    · refine (mem_eigenspace_hessianJet_iff e _).2 ⟨r, hr, ?_, fun x => ?_⟩
      · rw [hw]
        filter_upwards [Lp.coeFn_sub h (fieldsLp e v), hhφ, coeFn_fieldsLp e v] with x e1 e2 e3
        rw [e1, Pi.sub_apply, e2, e3]
        exact sub_eq_of_eq_add (componentMap_realComponent_add (φ x)).symm
      · rw [fullHessian_realComponent e _ hφ, ← fullHessian_realComponent e A hφ,
          fullHessian_componentMap e A _ (componentMap_realComponent_orderZeroAt e A) hφ, heq, map_smul]
    · show imaginaryOp e w = 0
      rw [hw, map_sub, imaginaryOp_fieldsLp, sub_eq_zero]
      refine Lp.ext ?_
      filter_upwards [coeFn_imaginaryOp e h, hhφ, coeFn_fieldsLp e v] with x e1 e2 e3
      rw [e1, e2, e3]
      rfl
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_toPMap_iff] at hv
    refine (mem_eigenspace_hessianJet_iff e hA).2 ⟨_, contMDiff_fieldValues e v, coeFn_fieldsLp e v,
      fun x => ?_⟩
    rw [← coe_extendedHessianEnd e hA, hv]
    rfl
  · rintro h ⟨h1, h2⟩
    obtain ⟨φ, hφ, hhφ, heq⟩ := (mem_eigenspace_hessianJet_iff e _).1 h1
    have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
    replace h2 : imaginaryOp e h = 0 := h2
    have hre : φ = fun x => componentMap realComponent (φ x) := by
      refine (Continuous.ae_eq_iff_eq (frameVolume e.toFun) hφ.continuous
        ((componentMap realComponent).continuous.comp hφ.continuous)).1 ?_
      filter_upwards [coeFn_imaginaryOp e h, hhφ, Lp.coeFn_zero PairSpace 2 (frameVolume e.toFun)]
        with x e1 e2 e3
      rw [h2, e3, e2] at e1
      conv_lhs => rw [← componentMap_realComponent_add (φ x), ← e1, Pi.zero_apply, add_zero]
      rfl
    refine (mem_eigenspace_hessianJet_iff e hA).2 ⟨φ, hφ, hhφ, fun x => ?_⟩
    rw [← heq x, hre, fullHessian_realComponent e A hφ, fullHessian_realComponent e 0 hφ]

variable {g : M → ℍ[ℝ]}

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Conjugation carries the field at the trivial connection less the term of the gauge field to
the field at the transform. -/
theorem hessianField_conjugate (hg : g ∈ gaugeGroup M) (x : M) (p : PairSpace) :
    let G : M → PairSpace →L[ℝ] PairSpace := fun y =>
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (star (star (g y))))
    let G' : M → PairSpace →L[ℝ] PairSpace := fun y =>
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (star (g y))) (star (g y)))
    let hd := halfDivergence e.isFrame hessianSymbol (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x
    (orderZeroAt e (gaugeTransform e g 0) x - hd) (G x p) =
      G x ((orderZeroAt e 0 x - hd) p -
        gaugeTermAt hessianSymbol e.toFun (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) G G' x p) := by
  intro G G' hd
  have hG : IsGaugeField (I := 𝓡 3) hessianSymbol G G' :=
    isGaugeField_conjugation (star_mem_gaugeGroup hg)
  have hGe : ∀ y, G y = componentMap
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (g y)) := fun y => by simp [G]
  have hc := fullHessian_conjugate e hg (φ := fun _ => p) contMDiff_const x
  simp only [← hGe, fullHessian_eq_diracFun] at hc
  rw [diracFun_gauge (A := fun _ : M => (1 : Matrix (Fin 3) (Fin 3) ℝ)) e.isFrame hG
    (φ := fun _ => p) contMDiff_const x, map_add, map_add, add_assoc] at hc
  rw [map_sub, eq_sub_iff_add_eq']
  exact add_left_cancel hc

omit [T2Space M] in
/-- Conjugation of the bounded parts. -/
theorem hessianTerm_conjugate (hg : g ∈ gaugeGroup M)
    (f : Lp PairSpace 2 (frameVolume e.toFun)) :
    hessianTerm e (isConnection_gaugeTransform e hg isConnection_trivial)
        (gaugeIsometry e.isFrame (isGaugeField_conjugation (star_mem_gaugeGroup hg)) f) =
      gaugeIsometry e.isFrame (isGaugeField_conjugation (star_mem_gaugeGroup hg))
        (hessianTerm e (isConnection_trivial (M := M)) f -
          gaugeTerm e.isFrame (isFrameChange_one (I := 𝓡 3) (M := M))
            (isGaugeField_conjugation (star_mem_gaugeGroup hg)) f) := by
  have hG := isGaugeField_conjugation (M := M) (star_mem_gaugeGroup hg)
  refine Lp.ext ?_
  filter_upwards [coeFn_hessianTerm e (isConnection_gaugeTransform e hg isConnection_trivial)
      (gaugeIsometry e.isFrame hG f), coeFn_gaugeIsometry e.isFrame hG f,
    coeFn_gaugeIsometry e.isFrame hG (hessianTerm e (isConnection_trivial (M := M)) f -
      gaugeTerm e.isFrame (isFrameChange_one (I := 𝓡 3) (M := M)) hG f),
    Lp.coeFn_sub (hessianTerm e (isConnection_trivial (M := M)) f)
      (gaugeTerm e.isFrame (isFrameChange_one (I := 𝓡 3) (M := M)) hG f),
    coeFn_hessianTerm e (isConnection_trivial (M := M)) f,
    coeFn_gaugeTerm e.isFrame (isFrameChange_one (I := 𝓡 3) (M := M)) hG f]
    with x e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, Pi.sub_apply, e5, e6]
  exact hessianField_conjugate e hg x (f x)

/-- **The flow from the trivial connection to its transform.** -/
theorem boundedFlow_hessianTerm (hg : g ∈ gaugeGroup M) :
    boundedFlow (jetIncl e) (jetDirac e) (hessianTerm e (isConnection_trivial (M := M)))
        (hessianTerm e (isConnection_gaugeTransform e hg isConnection_trivial)) =
      2 * leftFlow e (isFrameChange_one (I := 𝓡 3)) hg := by
  have := completeSpace_frameSobolevJets (V := PairSpace) e.isFrame
  have hG := isGaugeField_conjugation (M := M) (star_mem_gaugeGroup hg)
  have hA := isFrameChange_one (I := 𝓡 3) (M := M)
  have hσ := isCliffordSystem_hessianSymbol
  have key := boundedFlow_eq_neg_of_intertwines (compactResolvent_diracL hσ e.isFrame hA)
    (intertwines_fieldIsometry hσ e.isFrame hA hG)
    (hessianTerm_mem_symmOps e (isConnection_trivial (M := M)))
    (hessianTerm_mem_symmOps e (isConnection_gaugeTransform e hg isConnection_trivial)) ?_
  · rw [key, ← gaugeFlow, gaugeFlow_conjugation e hA (star_mem_gaugeGroup hg), leftFlow_star e hA hg]
    ring
  · refine ContinuousLinearMap.ext fun f => ?_
    rw [_root_.add_apply, conjOp_apply, hessianTerm_conjugate e hg,
      LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]

end FarTopology.InstantonClosed

end
