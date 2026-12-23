/-
Unique continuation for the cokernel of the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TestForms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Global
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# Unique continuation for the cokernel

On the necks of a framed four-manifold the perturbations depend on the connection along the slices,
and elsewhere the equation is local.  So a form orthogonal to the range of the linearised equation
is zero if it vanishes on an open set.

## Main definitions

* `FurtherProofs.PropertyP.IsSliceFunction G t N φ`: invariant functions which are constant on the
  slices of the necks.
* `FurtherProofs.PropertyP.Perturbation.IsQuietOn P Ω`: perturbations which do not see `Ω`.
* `FurtherProofs.PropertyP.Perturbation.IsSliced P Ω t N`: perturbations along the slices.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsQuietOn.ae_eq_zero`: local unique continuation.
* `FurtherProofs.PropertyP.Perturbation.IsSliced.eq_zero`: unique continuation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {κ : Type*} {t : κ → M → ℝ} {N : κ → Set M}

variable (I G) in
/-- The function is smooth, invariant and constant on the slices of the necks. -/
structure IsSliceFunction (t : κ → M → ℝ) (N : κ → Set M) (φ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  smul (g : G) (x : M) : φ (g • x) = φ x
  eq_of_mem (k : κ) (x y : M) : x ∈ N k → y ∈ N k → t k x = t k y → φ x = φ y

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The adjoint of a smooth field of linear maps is smooth. -/
private theorem contMDiff_adjoint {F : M → V →L[ℝ] W} (hF : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ F) :
    ContMDiff I 𝓘(ℝ, W →L[ℝ] V) ∞ fun x => ContinuousLinearMap.adjoint (F x) :=
  (LinearMap.toContinuousLinearMap ({ toFun := ContinuousLinearMap.adjoint
                                      map_add' := map_add _
                                      map_smul' := fun c L => by simp } :
    (V →L[ℝ] W) →ₗ[ℝ] W →L[ℝ] V)).contDiff.comp_contMDiff hF

end Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {q : G → ℍ[ℝ]}

/-- The part of order zero of the deformation operator is smooth. -/
private theorem contMDiff_deformationPotential (he : IsLocalFrameOn I E ∞ e univ)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (deformationPotential he A) := by
  have hl : ∀ i (v : ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅A i x, v⁆ := fun i v =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip v -
      ContinuousLinearMap.mul ℝ ℍ[ℝ] v).contDiff.comp_contMDiff (hA i)
  have hc : ∀ j l k (v : ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
      structureFunction he j l k x • v :=
    fun j l k v => (contMDiff_structureFunction he j l k).smul contMDiff_const
  refine contMDiff_clm_of_apply fun a =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
        ∑ k, (frameDivergence he k x • a k + ⁅A k x, a k⁆) :=
      ContMDiff.sum fun k _ => ((contMDiff_frameDivergence he k).smul contMDiff_const).add (hl k _)
    exact h1
  · exact (((hl _ _).sub (hl _ _)).sub (ContMDiff.sum fun k _ => hc _ _ k _)).add
      (((hl _ _).sub (hl _ _)).sub (ContMDiff.sum fun k _ => hc _ _ k _))

/-- The potential of the adjoint equation. -/
private def adjointPotential (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    FormSpace →L[ℝ] FormSpace :=
  ContinuousLinearMap.adjoint (deformationPotential he A x) - ∑ i, frameDivergence he i x •
    ContinuousLinearMap.adjoint (deformationSymbol i)

private theorem contMDiffOn_adjointPotential (he : IsLocalFrameOn I E ∞ e univ)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (Ω : Set M) :
    ContMDiffOn I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (adjointPotential he A) Ω :=
  ((contMDiff_adjoint (contMDiff_deformationPotential he fun i => (hA i).1)).sub
    (ContMDiff.sum fun i _ => (contMDiff_frameDivergence he i).smul contMDiff_const)).contMDiffOn

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The derivative of the perturbation only depends on the values off the set `Ω`. -/
def Perturbation.IsQuietOn (P : Perturbation (I := I) e q) (Ω : Set M) : Prop :=
  ∀ ⦃A a : Fin 4 → M → ℍ[ℝ]⦄, IsConnection I q A → IsConnection I q a →
    (∀ i, ∀ x ∉ Ω, a i x = 0) → P.deriv A a = 0

/-- The derivative of the perturbation only depends on the values off the set `Ω`, and it commutes
with functions which are constant on the slices of the necks. -/
structure Perturbation.IsSliced (P : Perturbation (I := I) e q) (Ω : Set M) (t : κ → M → ℝ)
    (N : κ → Set M) : Prop where
  deriv_eq_zero {A a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    (∀ i, ∀ x ∉ Ω, a i x = 0) → P.deriv A a = 0
  deriv_smul {A a : Fin 4 → M → ℍ[ℝ]} {φ : M → ℝ} : IsConnection I q A → IsConnection I q a →
    IsSliceFunction I G t N φ →
      P.deriv A (fun i x => φ x • a i x) = fun i x => φ x • P.deriv A a i x

theorem Perturbation.IsSliced.isQuietOn {P : Perturbation (I := I) e q} {Ω : Set M}
    (hP : P.IsSliced Ω t N) : P.IsQuietOn Ω := fun _ _ hA ha h => hP.deriv_eq_zero hA ha h

section Smul

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
  (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x)

theorem adjoint_twistedSmul : ContinuousLinearMap.adjoint
    (twistedSmul hθ hθG : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] _) = twistedSmul hθ hθG :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => inner_lpSmul hθ f.1 g.1).symm

/-- Fields of linear maps commute with invariant functions. -/
theorem commute_twistedField {A : M → V →L[ℝ] V} (hA : MemLp A ∞ (frameVolume e))
    (h : IsTwistedField A r V₀ r V₀) :
    Commute (twistedField (frameVolume e) A hA h) (twistedSmul hθ hθG) := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
  have h1 : (twistedField (frameVolume e) A hA h (twistedSmul hθ hθG f)).1 =
      fieldMulL (frameVolume e) A hA (lpSmul V hθ f.1) := rfl
  have h2 : (twistedSmul hθ hθG (twistedField (frameVolume e) A hA h f)).1 =
      lpSmul V hθ (fieldMulL (frameVolume e) A hA f.1) := rfl
  show (twistedField (frameVolume e) A hA h (twistedSmul hθ hθG f)).1 =ᵐ[frameVolume e]
    (twistedSmul hθ hθG (twistedField (frameVolume e) A hA h f)).1
  rw [h1, h2]
  filter_upwards [coeFn_fieldMulL hA (lpSmul V hθ f.1), coeFn_lpSmul hθ f.1, coeFn_fieldMulL hA f.1,
    coeFn_lpSmul hθ (fieldMulL (frameVolume e) A hA f.1)] with x h3 h4 h5 h6
  rw [h3, h4, map_smul]
  exact ((h6.trans (congrArg _ h5))).symm

end Smul

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} {Ω : Set M} {T : κ → Set ℝ} {ht : IsTwist e q} {hA : IsConnection I q A}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)} {hC : IsEmbedded he q C}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- The derivative of the perturbation commutes with functions constant on the slices. -/
private theorem commute_perturbationDeriv (hP : P.IsSliced Ω t N)
    (hB : ∀ J, B (twistedValue (twistForm q) imaginaryForms he J) =
      perturbationDeriv P hA hC ht hd 0 J) {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθS : IsSliceFunction I G t N θ) : Commute B (twistedSmul hθ hθS.smul) := by
  have hr := ht.isIsometricAction_twistForm
  have hv : Continuous (twistedValue (twistForm q) imaginaryForms he) :=
    (twistedValue (twistForm q) imaginaryForms he).continuous
  refine ContinuousLinearMap.ext fun f => ((denseRange_twistedValue (he := he) ht hr).comp hd
    hv).induction_on (p := fun f => B (twistedSmul hθ hθS.smul f) = twistedSmul hθ hθS.smul (B f)) f
    (isClosed_eq (B.continuous.comp (twistedSmul hθ hθS.smul).continuous)
      ((twistedSmul hθ hθS.smul).continuous.comp B.continuous)) fun w => ?_
  have hw := isSmoothJet_smoothJet w
  set J := smoothJet (twistForm q) imaginaryForms he w
  have h1 : twistedSmul hθ hθS.smul (twistedValue (twistForm q) imaginaryForms he J) =
      twistedValue (twistForm q) imaginaryForms he (twistedJetSmul ht hr he hθ hθS.smul J) :=
    Subtype.ext (jetValue_jetSmul hθ J.1).symm
  have h2 := hw.twistedJetSmul ht hr hθ hθS.smul
  rw [Function.comp_apply, h1, hB, hB]
  refine Subtype.ext (Lp.ext ?_)
  have h3 := coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) hw
  have h4 := coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) h2
  have h5 : (twistedSmul hθ hθS.smul (perturbationDeriv P hA hC ht hd 0 J)).1 =
      lpSmul FormSpace hθ (perturbationDeriv P hA hC ht hd 0 J).1 := rfl
  show (perturbationDeriv P hA hC ht hd 0 (twistedJetSmul ht hr he hθ hθS.smul J)).1
    =ᵐ[frameVolume e] (twistedSmul hθ hθS.smul (perturbationDeriv P hA hC ht hd 0 J)).1
  rw [h5]
  filter_upwards [h3, h4, coeFn_lpSmul hθ (perturbationDeriv P hA hC ht hd 0 J).1] with x h6 h7 h8
  rw [h7, h8, h6]
  have h9 := hP.deriv_smul (A := A + components (0 : M → FormSpace))
    (hA.add (IsSmoothJet.zero (twistForm q) imaginaryForms he).isConnection) hw.isConnection hθS
  rw [variationDeriv, variationDeriv]
  refine (congrArg (selfDualForm · x) h9).trans ?_
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (smul_zero (θ x)).symm
  · rfl

/-- The adjoint of the derivative of the perturbation vanishes on the set `Ω`. -/
private theorem ae_adjoint_eq_zero (hP : P.IsQuietOn Ω) (hΩ : IsOpen Ω)
    (hΩG : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω)
    (hB : ∀ J, B (twistedValue (twistForm q) imaginaryForms he J) =
      perturbationDeriv P hA hC ht hd 0 J)
    (w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω → (ContinuousLinearMap.adjoint B w).1 x = 0 := by
  have hr := ht.isIsometricAction_twistForm
  obtain ⟨f, hf, hf'⟩ := (ContinuousLinearMap.adjoint B w).2
  have h1 := ae_eq_zero_of_integral_twisted ht he hr hΩ hΩG hf'
    ((Lp.memLp (ContinuousLinearMap.adjoint B w).1).ae_eq hf) fun v hv hvc hv0 hvr => ?_
  · filter_upwards [h1, hf] with x h2 h3 hx using h3.trans (h2 hx)
  · obtain ⟨J, hJ⟩ := exists_isSmoothJet (he := he) ht hv hvc hvr
    have h2 : perturbationDeriv P hA hC ht hd 0 J = 0 := by
      refine Subtype.ext (Lp.ext ?_)
      have h3 := coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) hJ
      have h4 := hP (A := A + components (0 : M → FormSpace))
        (hA.add (IsSmoothJet.zero (twistForm q) imaginaryForms he).isConnection) hJ.isConnection
        fun i x hx => congrArg (fun a : FormSpace => a i) (hv0 x hx)
      filter_upwards [h3, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h5 h6
      refine h5.trans (Eq.trans ?_ h6.symm)
      exact (congrArg (selfDualForm · x) h4).trans (selfDualForm_zero x)
    have h3 : ⟪(ContinuousLinearMap.adjoint B w), twistedValue (twistForm q) imaginaryForms he J⟫ =
        0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, hB, h2, inner_zero_right]
    rw [← h3]
    refine Eq.trans ?_ (L2.inner_def (𝕜 := ℝ) (ContinuousLinearMap.adjoint B w).1
      (twistedValue (twistForm q) imaginaryForms he J).1).symm
    refine integral_congr_ae ?_
    filter_upwards [hf, hJ.ae_eq, coeFn_jetValue he J.1] with x h4 h5 h6
    have h7 : (twistedValue (twistForm q) imaginaryForms he J).1 x = v x :=
      h6.trans (congrArg Prod.fst h5)
    rw [h7, h4]

/-- Where there is no perturbation, the elements of the kernel of the adjoint solve an equation of
Dirac type. -/
private theorem ae_sum_add_eq_zero (hP : P.IsQuietOn Ω) (hΩ : IsOpen Ω)
    (hΩG : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω)
    (hB : ∀ J, B (twistedValue (twistForm q) imaginaryForms he J) =
      perturbationDeriv P hA hC ht hd 0 J) {R : ℝ}
    (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    {K : TwistedJets (twistForm q) imaginaryForms he}
    (hK : twistedAdjoint ht ht.isTwistedSymbol_deformationSymbol hR
      (twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA) + B) K = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω →
      ∑ i, -ContinuousLinearMap.adjoint (deformationSymbol i) ((K.1.1 x).2 i) +
        adjointPotential he A x (K.1.1 x).1 = 0 := by
  have hγ := ht.isTwistedSymbol_deformationSymbol
  set F := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA)
  set D := twistedField (frameVolume e) _ (memLp_top_divergence hR deformationSymbol)
    (isTwistedField_divergence ht hγ he)
  set f := twistedValue (twistForm q) imaginaryForms he K
  have hK0 : (twistedAdjoint ht hγ hR (F + B) K).1 = 0 := congrArg Subtype.val hK
  have h1 : (twistedAdjoint ht hγ hR F K).1 + (ContinuousLinearMap.adjoint B f).1 = 0 := by
    have h2 : ContinuousLinearMap.adjoint (F + B) - D =
        ContinuousLinearMap.adjoint F - D + ContinuousLinearMap.adjoint B := by
      rw [map_add]
      abel
    have h3 : (twistedAdjoint ht hγ hR F K).1 = _ :=
      coe_twistedOperator (b := ContinuousLinearMap.adjoint F - D) ht hγ.adjoint K
    have h4 : (twistedAdjoint ht hγ hR (F + B) K).1 = _ :=
      coe_twistedOperator (b := ContinuousLinearMap.adjoint (F + B) - D) ht hγ.adjoint K
    rw [h3, ← hK0, h4, h2]
    exact add_assoc _ _ _
  filter_upwards [ae_adjoint_eq_zero hP hΩ hΩG hB f,
    coeFn_twistedAdjoint ht hγ hR hm (ht.isTwistedField_deformationPotential hA)
      adjoint_deformationPotential_mem K, Lp.eq_zero_iff_ae_eq_zero.1 h1,
    Lp.coeFn_add (twistedAdjoint ht hγ hR F K).1 (ContinuousLinearMap.adjoint B f).1]
    with x h3 h4 h5 h6 hx
  have h7 := h6.symm.trans h5
  rw [Pi.add_apply, h3 hx, add_zero] at h7
  exact h4.symm.trans h7

/-- Forms orthogonal to the range of the linearised equation. -/
private theorem exists_jet {τ : M → ℝ} (hτ : IsExhaustion e τ) {R : ℝ}
    (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) :
    ∃ B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      (∀ J, B (twistedValue (twistForm q) imaginaryForms he J) =
        perturbationDeriv P hA hC ht hd 0 J) ∧
      ∃ K, twistedAdjoint ht ht.isTwistedSymbol_deformationSymbol hR (twistedField (frameVolume e) _
        hm (ht.isTwistedField_deformationPotential hA) + B) K = 0 ∧ twistedValue _ _ he K = w := by
  obtain ⟨B, hB, hB'⟩ := exists_twistedOperator_eq (P := P) ht hA hm hC hd
  refine ⟨B, hB, (mem_orthogonal_range_twistedOperator (he := he) hτ ht
    ht.isTwistedSymbol_deformationSymbol hR w).1 ((Submodule.mem_orthogonal' _ w).2 ?_)⟩
  rintro _ ⟨K, rfl⟩
  have h1 := hw K
  rwa [hB'] at h1

/-- **Local unique continuation for the cokernel** in an open set, connected modulo the group, where
there is no perturbation. -/
theorem Perturbation.IsQuietOn.ae_eq_zero (hP : P.IsQuietOn Ω) (hΩ : IsOpen Ω)
    (hΩG : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω)
    (hΩc : IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' Ω)) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {R : ℝ} (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) {O : Set M} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → w.1 x = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω → w.1 x = 0 := by
  obtain ⟨B, hB, K, hK, rfl⟩ := exists_jet hτ hR hw
  have h1 := ht.isTwistedSymbol_deformationSymbol.adjoint.isDiracSymbol
    |>.ae_eq_zero_of_isPreconnected_image ht K.2 hΩ hΩc (contMDiffOn_adjointPotential he hA Ω)
    (ae_sum_add_eq_zero hP hΩ hΩG hB hR hK) hO hne (by
      filter_upwards [h0, coeFn_jetValue he K.1] with x h3 h4 hx using h4.symm.trans (h3 hx))
  filter_upwards [h1, coeFn_jetValue he K.1] with x h3 h4 hx using h4.trans (h3 hx)

/-- **Unique continuation for the cokernel** of the linearised equation, from an open set which
meets every component modulo the group. -/
theorem Perturbation.IsSliced.eq_zero_of_forall_exists (hP : P.IsSliced Ω t N)
    (hS : IsNeckSystem G he Ω t N T) (htG : ∀ (k : κ) (g : G), ∀ x ∈ N k, t k (g • x) = t k x)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {R : ℝ}
    (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) {O : Set M} (hO : IsOpen O)
    (hne : ∀ x, ∃ y ∈ Ω ∩ O,
      Quotient.mk (MulAction.orbitRel G M) y ∈ connectedComponent (Quotient.mk _ x))
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → w.1 x = 0) : w = 0 := by
  have hr := ht.isIsometricAction_twistForm
  have hγ := ht.isTwistedSymbol_deformationSymbol
  obtain ⟨B, hB, K, hK, rfl⟩ := exists_jet hτ hR hw
  set F := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA)
  set D := twistedField (frameVolume e) _ (memLp_top_divergence hR deformationSymbol)
    (isTwistedField_divergence ht hγ he)
  set f := twistedValue (twistForm q) imaginaryForms he K
  have hK0 : (twistedAdjoint ht hγ hR (F + B) K).1 = 0 := congrArg Subtype.val hK
  -- the necks
  have h2 : ∀ k, ∃ C, IsTimeBounded (t k) (N k)
      (fun i => -ContinuousLinearMap.adjoint (deformationSymbol i)) K.1 C := fun k => by
    refine ⟨_, isTimeBounded_of_commute
      (B := extendTwisted (ContinuousLinearMap.adjoint (F + B) - D)) ?_ fun χ hχ => ?_⟩
    · filter_upwards [Lp.eq_zero_iff_ae_eq_zero.1 hK0] with x hx _ using hx
    · have hφ : IsSliceFunction I G t N ((N k).indicator fun x => χ (t k x)) := by
        refine ⟨hχ.contMDiff, fun g x => ?_, fun l x y hx hy hxy => ?_⟩
        · by_cases hx : x ∈ N k
          · rw [indicator_of_mem hx, indicator_of_mem (hS.smul_mem_neck k g x hx), htG k g x hx]
          · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (by
              simpa using hS.smul_mem_neck k g⁻¹ _ h)]
        · obtain rfl | hkl := eq_or_ne k l
          · rw [indicator_of_mem hx, indicator_of_mem hy, hxy]
          · rw [indicator_of_notMem fun h => hkl (hS.eq_of_mem k l x h hx),
              indicator_of_notMem fun h => hkl (hS.eq_of_mem k l y h hy)]
      have h3 : (ContinuousLinearMap.adjoint (F + B) - D) (twistedSmul hχ hφ.smul f) =
          twistedSmul hχ hφ.smul ((ContinuousLinearMap.adjoint (F + B) - D) f) := by
        have h4 := commute_twistedField hχ hφ.smul hm (ht.isTwistedField_deformationPotential hA)
        have h5 := commute_twistedField hχ hφ.smul (memLp_top_divergence hR deformationSymbol)
          (isTwistedField_divergence ht hγ he)
        have h6 := (h4.add_left (commute_perturbationDeriv hP hB hχ hφ)).star_star
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          adjoint_twistedSmul] at h6
        exact congrArg (fun L => L f) (h6.sub_left h5).eq
      have h4 : extendTwisted (ContinuousLinearMap.adjoint (F + B) - D) f.1 = _ :=
        extendTwisted_apply f
      have h5 : extendTwisted (ContinuousLinearMap.adjoint (F + B) - D)
        (twistedSmul hχ hφ.smul f).1 = _ := extendTwisted_apply _
      exact h5.trans ((congrArg Subtype.val h3).trans (congrArg (lpSmul FormSpace hχ) h4.symm))
  have h3 : K.1 = 0 :=
    hS.eq_zero ht hγ.adjoint.isDiracSymbol K.2 (contMDiffOn_adjointPotential he hA Ω)
      (ae_sum_add_eq_zero hP.isQuietOn hS.isOpen hS.smul_mem hB hR hK) h2 hO hne (by
        filter_upwards [h0, coeFn_jetValue he K.1] with x h3 h4 hx using h4.symm.trans (h3 hx))
  exact (congrArg (twistedValue (twistForm q) imaginaryForms he)
    (Subtype.ext h3)).trans (map_zero _)

/-- **Unique continuation for the cokernel** on a manifold which is connected modulo the group. -/
theorem Perturbation.IsSliced.eq_zero [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    (hP : P.IsSliced Ω t N) (hS : IsNeckSystem G he Ω t N T)
    (htG : ∀ (k : κ) (g : G), ∀ x ∈ N k, t k (g • x) = t k x) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {R : ℝ} (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) {O : Set M} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → w.1 x = 0) : w = 0 :=
  hP.eq_zero_of_forall_exists hS htG hτ hR hw hO (fun x =>
    let ⟨y, hy⟩ := hne
    ⟨y, hy, by
      have h := PreconnectedSpace.connectedComponent_eq_univ
        (Quotient.mk (MulAction.orbitRel G M) x : MulAction.orbitRel.Quotient G M)
      exact h.superset (mem_univ _)⟩) h0

end FurtherProofs.PropertyP
