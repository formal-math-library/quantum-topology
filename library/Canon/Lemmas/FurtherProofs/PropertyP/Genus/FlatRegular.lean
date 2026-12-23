/-
Flat connections on products of a torus and a surface are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusField
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTurn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfIndex

/-!
# Flat connections on products of a torus and a surface are regular

On the product of a torus and a framed surface the deformation operator of the trivial connection is
bijective, as the translations of the torus are an odd torus if the frame does not turn, and the
products for other frames of the torus are isometric to this one.  All flat connections are
equivalent to the trivial one up to sign.

## Main result

* `FurtherProofs.PropertyP.isRegularInsertion_torusHalf`: flat connections are regular.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory
open Manifold.FlatTorus (torusPhase)

noncomputable section

namespace FurtherProofs.PropertyP

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {A : Fin 4 → M → ℍ[ℝ]}

/-- Without insertions a solution is regular if the linearised equation is an isomorphism. -/
theorem IsLinearization.isRegularInsertion [IsEmpty ι] [SigmaCompactSpace M] [T2Space M]
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he P A D) (hb : Function.Bijective D) (C : Insertions e G ι κ Φ)
    (x : ι → M) : IsRegularInsertion he P C A x :=
  ⟨(D, 0), ⟨hD, fun _ _ => Subsingleton.elim _ _⟩,
    (ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2)).prodCongr (.equivOfInverse 0 0
        (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _),
    ContinuousLinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

end Empty

section Piece

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)
  [MeasurableSpace (torusPiece 0 hv)] [BorelSpace (torusPiece 0 hv)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [IsEmpty ι]

/-- The trivial connection is regular if the frame does not turn. -/
theorem isRegularInsertion_torusPiece_zero (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) {τ : torusPiece 0 hv → ℝ}
    (hτ : IsExhaustion (torusPiece 0 hv).frame τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction (torusPiece 0 hv).isLocalFrameOn i j k x| ≤ N)
    (C : Insertions (torusPiece 0 hv).frame (Fin 2 → ℤˣ) ι κ Φ) (x : ι → torusPiece 0 hv) :
    IsRegularInsertion (q := pairTwist) (torusPiece 0 hv).isLocalFrameOn 0 C 0 x := by
  have hm := memLp_top_deformationPotential (he := (torusPiece 0 hv).isLocalFrameOn)
    (A := 0) (fun _ => continuous_const) hN (K := 0) fun i x => by simp
  have hb := (isOddTorus_torusPiece hv hφ hφ').bijective_deformationOperator hτ
    (torusPiece 0 hv).isTwist hN (isConnection_zero _) hm
  refine IsLinearization.isRegularInsertion (fun J w h => ?_) hb C x
  filter_upwards [coeFn_deformationOperator (torusPiece 0 hv).isTwist (isConnection_zero _) hm J,
    h.ae_eq] with x h1 h2
  have h3 : (0 : Perturbation (I := 𝓡 4) (torusPiece 0 hv).frame pairTwist).deriv 0
    (components w) = 0 := rfl
  rw [h1, h2, h3, selfDualForm_zero, add_zero]

variable [MeasurableSpace (torusPiece n hv)] [BorelSpace (torusPiece n hv)]

/-- **The trivial connection is regular.** -/
theorem isRegularInsertion_torusPiece (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) {τ : torusPiece 0 hv → ℝ}
    (hτ : IsExhaustion (torusPiece 0 hv).frame τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction (torusPiece 0 hv).isLocalFrameOn i j k x| ≤ N)
    {C : Insertions (torusPiece n hv).frame (Fin 2 → ℤˣ) ι κ Φ}
    (hC : C.IsAdmissible (0 : Perturbation (I := 𝓡 4) (torusPiece n hv).frame pairTwist))
    (x : ι → torusPiece n hv) :
    IsRegularInsertion (q := pairTwist) (torusPiece n hv).isLocalFrameOn 0 C 0 x := by
  have h := isIsometry_torusPieceMap n hv
  have he' := isLocalFrameOn_steadyFrame n hv
  have ht := (torusPiece n hv).isTwist
  have htf := (torusPiece 0 hv).isTwist
  have ht' := h.isTwist htf
  have hR : ∀ i j, IsBoundedFunction (torusPiece n hv).frame fun x =>
      frameMatrix (torusPiece n hv).isLocalFrameOn (steadyFrame n hv) x i j := fun i j => by
    simp only [frameMatrix_steadyFrame]
    refine isBoundedFunction_torusBase n hv (g := fun q => lastTurn (torusPhase n q) i j) ?_
    have h2 := Complex.reCLM.contDiff.contMDiff.comp (contMDiff_torusPhase n)
    have h3 := Complex.imCLM.contDiff.contMDiff.comp (contMDiff_torusPhase n)
    fin_cases i <;> fin_cases j <;> first
      | exact contMDiff_const | exact h2 | exact h3 | exact h3.neg
  obtain ⟨T, hT⟩ := h.exists_pushJets he' ht ht' (torusPiece 0 hv).isLocalFrameOn hR
  obtain ⟨S, hS⟩ := h.exists_pushLp ht ht'
    (isBoundedFunction_valueTurn (torusPiece n hv).isLocalFrameOn hR)
  have hP : IsPushedTerm (torusPiece n hv).isLocalFrameOn (steadyFrame n hv) (torusPieceMap n hv)
      (0 : Perturbation (I := 𝓡 4) (torusPiece n hv).frame pairTwist)
      (0 : Perturbation (I := 𝓡 4) (torusPiece 0 hv).frame pairTwist) :=
    ⟨fun i x _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm,
      fun i x _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm⟩
  refine (h.isRegularInsertion_push_iff he' hT hS hP ht htf hC (isConnection_zero _)).1 ?_
  have h0 : pushForm (torusPiece n hv).isLocalFrameOn (steadyFrame n hv) (torusPieceMap n hv) 0 =
      0 := by
    funext i y
    simp [pushForm, formIn]
  rw [h0]
  exact isRegularInsertion_torusPiece_zero hv hφ hφ' hτ hN _ _

end Piece

variable {k : ℕ} [NeZero k] (Z : PuncturedPlane k) (n : Fin 2 → ℤ)
  [MeasurableSpace (torusHalf Z n).toPiece] [BorelSpace (torusHalf Z n).toPiece]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]

/-- **Flat connections on the half are regular**, and they have the same sign. -/
theorem isRegularInsertion_torusHalf [IsEmpty ι] [FiniteDimensional ℂ Φ]
    {C : Insertions (torusHalf Z n).toPiece.frame (Fin 2 → ℤˣ) ι κ Φ}
    (hC : C.IsAdmissible
      (0 : Perturbation (I := 𝓡 4) (torusHalf Z n).toPiece.frame pairTwist))
    {B : Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]} (hB : IsConnection (𝓡 4) pairTwist B)
    (hB' : ∃ K, ∀ i x, ‖B i x‖ ≤ K)
    (hF : ∀ i j x, curvature (torusHalf Z n).toPiece.isLocalFrameOn B i j x = 0)
    (x : ι → (torusHalf Z n).toPiece) {s : (torusHalf Z n).toPiece → ℍ[ℝ]}
    (hs : IsComplexField (torusHalf Z n).toPiece.isLocalFrameOn (Fin 2 → ℤˣ) s) :
    IsRegularInsertion (q := pairTwist) (torusHalf Z n).toPiece.isLocalFrameOn 0 C B x ∧
      insertionSign 0 C B x (torusHalf Z n).toPiece.isTwist hs =
        insertionSign 0 C 0 x (torusHalf Z n).toPiece.isTwist hs := by
  have hτ := (torusHalf Z n).isExhaustion
  obtain ⟨N, hN⟩ := (torusHalf Z n).exists_structureFunction_le
  obtain ⟨N₀, hN₀⟩ := (torusHalf Z 0).exists_structureFunction_le
  obtain ⟨K, hK⟩ := (torusHalf Z n).exists_isSobolevPiece_univ
  have ht := (torusHalf Z n).toPiece.isTwist
  obtain ⟨w, hw⟩ : ∃ w, IsDoubleGauge (torusHalf Z n).toPiece.frame pairTwist w B 0 :=
    exists_isDoubleGauge_zero (hv := Z.isLocalFrameOn_frame) hB hF
  borelize (torusPiece 0 Z.isLocalFrameOn_frame).carrier
  let : MeasurableSpace (torusPiece n Z.isLocalFrameOn_frame) :=
    ‹MeasurableSpace (torusHalf Z n).toPiece›
  have : BorelSpace (torusPiece n Z.isLocalFrameOn_frame) :=
    ‹BorelSpace (torusHalf Z n).toPiece›
  have h1 : IsRegularInsertion (q := pairTwist) (torusHalf Z n).toPiece.isLocalFrameOn 0 C 0 x :=
    isRegularInsertion_torusPiece n Z.isLocalFrameOn_frame (φ := RootSpace.proj)
      RootSpace.contMDiff_proj (fun p => ((RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞
        p).mfderivToContinuousLinearEquiv (by simp)).injective) (torusHalf Z 0).isExhaustion hN₀
          hC x
  exact h1.doubleGauge ht (hτ.isEmbedded (torusHalf Z n).toPiece.isLocalFrameOn hK pairTwist)
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ) hC hC hs
    Perturbation.hasCompactDomain_zero hτ hN (isConnection_zero _) hB ⟨0, fun i x => by simp⟩ hB'
    hw.inv (fun a _ i x => (by rw [mul_zero, zero_mul] : (0 : ℍ[ℝ]) = _ * 0 * _))
    isEmptyElim isEmptyElim (Subsingleton.elim _ _)

end FurtherProofs.PropertyP
