/-
Unique continuation and isomorphisms of bundles over isometries of four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreFields
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.CarriedSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Equation

/-!
# Unique continuation and maps of bundles

Let an isomorphism of two bundles of quaternion algebras be given over an isometry of orbifolds of
dimension four.  It carries the solutions of the adjoint of the linearised equation of
anti-self-duality to solutions of such an equation, whose terms see the corresponding sets.  So
unique continuation is carried over.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.hasContinuation`: unique continuation.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn)
open FurtherProofs.InstantonKnot (ImaginaryForm formMap imaginaryBracket imaginaryEquiv
  imaginaryPart imaginarySymbol toForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open ContinuousLinearMap (adjoint)

/-- A rotation and an automorphism of the quaternions give an isometry of the one-forms with
imaginary values. -/
private theorem exists_isometry {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ p q, U (p * q) = U p * U q) : ∃ P : ImaginaryForm 4 ≃ₗᵢ[ℝ] ImaginaryForm 4,
      ∀ a, toForm (P a) = formMap R (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a) := by
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).1
    (IsUnit.of_mul_eq_one _ ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hR))
  refine ⟨⟨(imaginaryEquiv hu hU).toLinearEquiv, fun a => ?_⟩, fun a =>
    InstantonKnot.toForm_imaginaryEquiv hu hU a⟩
  rw [← toForm.norm_map a, ← toForm.norm_map]
  refine (congrArg norm (InstantonKnot.toForm_imaginaryEquiv hu hU a)).trans
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [InstantonKnot.formMap_apply_eq, LinearIsometryEquiv.norm_map]
  exact PropertyP.sum_norm_sum_smul_sq hR _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]

omit [I.Boundaryless] in
/-- **Cut-offs** are carried along isometries. -/
private theorem isBoundedCutoff_comp {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
    {j : OpenPartialHomeomorph L M} (h : T'.IsIsometry T j) (hs : j.source = univ) {θ : M → ℝ}
    (hθ : T.IsBoundedCutoff θ) : T'.IsBoundedCutoff (θ ∘ j) := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hx (x : L) : x ∈ j.source := hs ▸ mem_univ x
  refine ⟨isSmoothFunction_iff.2 fun x => (h1.isSmoothFunctionAt_comp_iff (hx x)).2
    (isSmoothFunction_iff.1 hθ.contMDiff _), max C (n * C), fun x =>
      ⟨(hC _).1.trans (le_max_left _ _), fun i => le_trans ?_ (le_max_right _ _)⟩⟩
  rw [h1.frameDeriv_comp (hx x) i (hθ.contMDiff.isDiffFunctionAt _), frameDeriv_regauge]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
    fun l _ => ?_).trans_eq (by simp))
  rw [smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hS _)).1 i l)).trans ((hC _).2 l)

omit [I.Boundaryless] in
/-- The linearised equation on one-forms with imaginary values. -/
private theorem toForm_sum_imaginarySymbol {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A : M → FormSpace} {w : M → ImaginaryForm 4} {x : M} (hA : ∀ i, (A x i).re = 0)
    (hw : F.imaginaryForms.IsDiffAt w x) :
    toForm (∑ i, imaginarySymbol i (F.imaginaryForms.deriv i w x) +
      imaginaryBracket (imaginaryPart (A x)) (w x)) =
        F.deformation A (fun y => toForm (w y)) x := by
  rw [QuaternionBundle.deformation_eq, map_add, map_sum, InstantonKnot.toForm_imaginaryBracket,
    InstantonKnot.toForm_imaginaryPart hA]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [InstantonKnot.toForm_imaginarySymbol]
  exact congrArg _ (QuaternionBundle.isParallel_toForm.deriv hw i).symm

namespace QuaternionBundle.IsBundleMap

variable {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : L → Matrix (Fin 4) (Fin 4) ℝ} {b : L → FormSpace} (h : F'.IsBundleMap F j U B b)
  (hB : ∀ x, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hs : j.source = univ)
  {P Q : L → ImaginaryForm 4 ≃ₗᵢ[ℝ] ImaginaryForm 4}
  (hP : ∀ x a, toForm (P x a) =
    formMap (valueTurn (B x)) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a))
  (hQ : ∀ x a, toForm (Q x a) = formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a))
include h hs

omit [I.Boundaryless] in
/-- The difference of the reference connections. -/
private theorem isConnection_shift : F'.IsConnection b :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift (hs ▸ mem_univ x), h.re_eq_zero⟩

include hB hP hQ

/-- The linearised equations correspond. -/
private theorem sum_imaginarySymbol_eq {φ : M → ImaginaryForm 4}
    (hφ : F.imaginaryForms.IsSmooth φ) {ψ : L → ImaginaryForm 4} (hψ : F'.imaginaryForms.IsSmooth ψ)
    (e : ∀ x, ψ x = Q x (φ (j x))) (x : L) :
    ∑ i, imaginarySymbol i (F'.imaginaryForms.deriv i ψ x) +
      imaginaryBracket (imaginaryPart (b x)) (ψ x) =
        P x (∑ i, imaginarySymbol i (F.imaginaryForms.deriv i φ (j x))) := by
  refine toForm.injective ((toForm_sum_imaginarySymbol (h.re_eq_zero x) (hψ.isDiffAt x)).trans ?_)
  have h1 := h.deformation_eq (A := 0) (a := fun y => toForm (φ y)) (fun x _ => hB x)
    (hs ▸ mem_univ x) (MetricBundle.isSmooth_zero.isDiffAt _)
      ((isConnection_toForm hφ).1.isDiffAt _)
  have h2 := toForm_sum_imaginarySymbol (A := 0) (fun i => by simp) (hφ.isDiffAt (j x))
  simp only [Pi.zero_apply, map_zero, zero_add, zero_apply, add_zero] at h1 h2
  rw [hP, h2, ← h1]
  exact congrArg (fun a => F'.deformation b a x) (funext fun y => by rw [e, hQ])

/-- Smooth fields are carried over. -/
private theorem contMDiffOn_field (hj : T'.IsPositive T j)
    {Y : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, ImaginaryForm 4) ∞ (fun y => F.imaginaryForms.cover.turn k y
      (Y (proj y) ((F.imaginaryValues.cover.turn k y).symm p))) (T.cover.source k))
    (k : T'.cover.Index) (p : ImaginaryForm 4) : ContMDiffOn I' 𝓘(ℝ, ImaginaryForm 4) ∞
      (fun y => F'.imaginaryForms.cover.turn k y (Q (proj y) (Y (j (proj y)) ((P (proj y)).symm
        ((F'.imaginaryValues.cover.turn k y).symm p))))) (T'.cover.source k) := by
  have hP' (x : L) (v : ImaginaryForm 4) : imaginaryPart (formMap (valueTurn (B x)⁻¹)
      (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm v)) = (P x).symm v := by
    obtain ⟨w, rfl⟩ := (P x).surjective v
    rw [LinearIsometryEquiv.symm_apply_apply, hP, InstantonKnot.formMap_formMap,
      mul_eq_one_comm.1 (valueTurn_mul_valueTurn_inv (hB x))]
    simp
  refine MetricBundle.contMDiffOn_field (Y := fun x =>
    (Q x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) ∘L Y (j x) ∘L
      ((P x).symm : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) (fun x => ?_) k p
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift (hs ▸ mem_univ x)
  have h1 := ((he.symm (hj.cover he.toIsLift)).isFibreLift_values fun y _ =>
    inv_mem_specialOrthogonalGroup (hB _)).comp
    (R := imaginaryPart) (S := toForm.toContinuousLinearMap) (G₀ := F.imaginaryValues)
    (F₀ := F'.imaginaryValues)
    (MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values))
      isParallel_toForm_values
  have h2 := he.isFibreLift_forms.comp (R := imaginaryPart) (S := toForm.toContinuousLinearMap)
    (G₀ := F'.imaginaryForms) (F₀ := F.imaginaryForms) isParallel_imaginaryPart isParallel_toForm
  obtain ⟨θ, hθ, h3⟩ := h1.exists_field h2 hY
  refine ⟨θ, hθ, h3.mono fun y hy v => ?_⟩
  rw [← hy v]
  refine congrArg _ ?_
  show Q (proj y) (Y (j (proj y)) ((P (proj y)).symm v)) = imaginaryPart (formMap (B (proj y))
    ((U (proj y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (Y (j (proj y)) (imaginaryPart (formMap
      (valueTurn (B (j.symm (j (proj y))))⁻¹) (U (j.symm (j (proj y))) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (toForm v))))))
  rw [hP', ← hQ, InstantonKnot.imaginaryPart_toForm,
    j.left_inv (hs ▸ mem_univ (proj y) : proj y ∈ j.source)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [T2Space L]

omit h hB hP hQ [T2Space L] in
/-- The isometries of the fibres are measurable. -/
private theorem aestronglyMeasurable_isometry {G : MetricBundle T FormSpace}
    {G' : MetricBundle T' FormSpace} {K : L → FormSpace →L[ℝ] FormSpace} (hK : G'.IsFibreMap G j K)
    (hj : MeasurePreserving j T'.volume T.volume) (hP : ∀ x a, toForm (P x a) = K x (toForm a)) :
    AEStronglyMeasurable (fun x => (P x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) T'.volume := by
  have h1 : Continuous fun K : FormSpace →L[ℝ] FormSpace =>
      imaginaryPart ∘L K ∘L toForm.toContinuousLinearMap := by fun_prop
  refine (h1.comp_aestronglyMeasurable (hK.aestronglyMeasurable hs
    hj.quasiMeasurePreserving)).congr (ae_of_all _ fun x => ContinuousLinearMap.ext fun a => ?_)
  exact (congrArg imaginaryPart (hP x a).symm).trans (InstantonKnot.imaginaryPart_toForm _)

omit [T2Space L] in
/-- The isometries of the fibres carry the adjoint of the linearised equation over. -/
private theorem isCarried (hj : T'.IsIsometry T j) (ht : j.target = univ)
    (hb : ∃ C, ∀ x, ‖b x‖ ≤ C) :
    F'.imaginaryValues.IsCarried F'.imaginaryForms F.imaginaryValues F.imaginaryForms
      (fun i => -adjoint (imaginarySymbol i)) (j.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht) P Q
        fun x => -adjoint (imaginaryBracket (imaginaryPart (b x))) where
  measurePreserving := hj.measurePreserving hs ht
  isBoundedCutoff hθ := isBoundedCutoff_comp hj.symm ht hθ
  measurable_left := aestronglyMeasurable_isometry hs (h.isFibreMap_values fun x _ => hB x)
    (hj.measurePreserving hs ht) hP
  measurable_right := aestronglyMeasurable_isometry hs h.isFibreMap_forms
    (hj.measurePreserving hs ht) hQ
  measurable_field := by
    have h1 : Continuous fun a : FormSpace => -adjoint (imaginaryBracket (imaginaryPart a)) := by
      fun_prop
    exact h1.comp_aestronglyMeasurable
      (h.isConnection_shift hs).1.stronglyMeasurable.aestronglyMeasurable
  exists_norm_le := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨‖imaginaryBracket ∘L imaginaryPart‖ * C, fun x => ?_⟩
    rw [norm_neg, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le_of_le (imaginaryBracket ∘L imaginaryPart) le_rfl
      (hC x)
  exists_eq {ψ} hψ := by
    set φ : M → ImaginaryForm 4 := fun y => (Q (j.symm y)).symm (ψ (j.symm y))
    have hφ : F.imaginaryForms.IsSmooth φ := by
      have e (y : M) : toForm (φ y) = formMap (B (j.symm y))⁻¹
          ((U (j.symm y)).symm.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (ψ (j.symm y))) := by
        have hu : IsUnit (B (j.symm y)).det := by
          rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hB _)).2]
          exact isUnit_one
        rw [← (Q (j.symm y)).apply_symm_apply (ψ (j.symm y)), hQ, InstantonKnot.formMap_formMap,
          Matrix.nonsing_inv_mul _ hu]
        simp [φ]
      have h1 : F.IsConnection fun y => toForm (φ y) := by
        refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y => InstantonKnot.re_toForm _⟩
        simp only [e]
        exact (h.symm hj.isPositive).isSmoothAt_form (A := fun x => toForm (ψ x))
          (show y ∈ j.target from ht ▸ mem_univ y) ((isConnection_toForm hψ).1.isSmoothAt _)
      simpa only [InstantonKnot.imaginaryPart_toForm] using h1.isSmooth_imaginaryPart
    have h1 (x : L) : ψ x = Q x (φ (j x)) := by
      simp only [φ, j.left_inv (hs ▸ mem_univ x), LinearIsometryEquiv.apply_symm_apply]
    refine ⟨φ, hφ, fun x => ⟨h1 x, ?_⟩⟩
    have h2 := h.sum_imaginarySymbol_eq hB hs hP hQ hφ hψ h1 x
    simp only [map_neg, neg_apply, Finset.sum_neg_distrib, ContinuousLinearMap.adjoint_adjoint]
    refine Eq.trans ?_ (sub_neg_eq_add _ _).symm
    refine Eq.trans ?_ (congrArg (-· + _) h2)
    abel
  contMDiffOn hY k p := by
    simp only [map_sub]
    refine (h.contMDiffOn_field hB hs hP hQ hj.isPositive hY k p).sub fun y hy => ?_
    have h1 : F'.imaginaryValues.cover.IsSmoothAt
        (fun z => (F'.imaginaryValues.cover.turn k z).symm p) y :=
      (InstantonKnot.MetricBundle.isSmoothAt_iff hy).2 (contMDiffAt_const.congr_of_eventuallyEq
        (.of_forall fun z => (F'.imaginaryValues.cover.turn k z).apply_symm_apply p))
    have h2 := InstantonKnot.MetricBundle.isSmoothAt_adjoint (F := F'.imaginaryForms.cover)
      (Y := fun z => imaginaryBracket (imaginaryPart (b (proj z))))
      (fun u hu => InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F'.onCover)
        (isConnection_comp_proj_iff.2 (h.isConnection_shift hs)) hu) h1
    refine ((((InstantonKnot.MetricBundle.isSmoothAt_iff hy).1 h2).neg).congr_of_eventuallyEq
      (.of_forall fun z => ?_)).contMDiffWithinAt
    exact map_neg (F'.imaginaryForms.cover.turn k z) _

omit hB hP hQ in
/-- **Unique continuation** is carried along maps of bundles over isometries. -/
theorem hasContinuation (hj : T'.IsIsometry T j) (ht : j.target = univ)
    (hb : ∃ C, ∀ x, ‖b x‖ ≤ C) {Z : M → Set M} {S : Set M}
    (hZ : F'.HasContinuation (fun x => j ⁻¹' Z (j x)) (j ⁻¹' S)) : F.HasContinuation Z S := by
  intro f g hfg h0
  have hB (x : L) := h.mem_specialOrthogonalGroup hj (hs ▸ mem_univ x)
  have hU (x : L) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  choose P hP using fun x => exists_isometry ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2
    (InstantonKnot.valueTurn_mul_transpose (hB x))) (hU x)
  choose Q hQ using fun x =>
    exists_isometry (Matrix.mem_specialOrthogonalGroup_iff.1 (hB x)).1 (hU x)
  obtain ⟨f', g', h1, h2⟩ := (h.isCarried hB hs hP hQ hj ht hb).exists_isSolutionAlong
    isParallelSymbol_imaginarySymbol.adjoint isParallelSymbol_imaginarySymbol.adjoint
      InstantonKnot.isDiracSymbol_imaginarySymbol.adjoint hfg (Lp.memLp f)
  have h3 : ∀ᵐ x ∂T'.volume, f (j x) = 0 := by
    have h3 := (hj.measurePreserving hs ht).quasiMeasurePreserving.ae h0
    filter_upwards [h2, hZ f' g' h1 (by
      filter_upwards [h2, h3] with x hx hx' hxS
      exact hx.trans ((congrArg (P x) (hx' hxS)).trans (map_zero _)))] with x hx hx'
    exact (P x).injective (hx.symm.trans (hx'.trans (map_zero _).symm))
  filter_upwards [(hj.symm.measurePreserving ht hs).quasiMeasurePreserving.ae h3] with y hy
  rwa [j.right_inv (ht ▸ mem_univ y)] at hy

end QuaternionBundle.IsBundleMap

end FurtherProofs.Orbifold
