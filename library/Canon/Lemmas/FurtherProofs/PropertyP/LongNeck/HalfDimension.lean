/-
The expected dimension of the solutions on a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfConvergence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearLimit

/-!
# The expected dimension on a half

The index of the linearised equation at a solution on a half of a twisted space is given by the
charge and by the level of the limit on the end.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.HasIndexFormula L S x m a`: the index is twice the charge
  and the level of the limit, less `a`.
* `FurtherProofs.PropertyP.TwistedHalf.expectedDim L hf x m a B`: this number.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.hasIndexFormula`: the formula for the levels of the slices.
* `FurtherProofs.PropertyP.TwistedHalf.expectedDim_eq_of_inClass`: the dimension of a class.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*}
  (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

/-- **The index formula** on a half: the index of the linearised equation at a solution which tends
to `x k` on the end is twice the charge and the level `m k`, less `a`. -/
def HasIndexFormula (S : SliceTerm hf pairTwist) (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a : ℝ) :
    Prop :=
  ∀ ⦃b P B k D⦄, L.IsLateEndTerm S b P → IsSolution L.toPiece.isLocalFrameOn P B →
    (∃ K, ∀ i y, ‖B i y‖ ≤ K) → IsAsymptotic pairTwist hf A L.neck B (x k) →
      IsLinearization L.toPiece.isLocalFrameOn P B D →
        IsFredholm D ∧ (D.toLinearMap.index : ℝ) = 2 * charge L.toPiece.isLocalFrameOn B + m k - a

variable (hf) in
/-- **The expected dimension** of the solutions in the class of `B`: twice the charge and the level
of the limit on the end, less `a`. -/
def expectedDim (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a : ℝ) (B : Fin 4 → L.toPiece → ℍ[ℝ]) : ℤ :=
  ⌊2 * charge L.toPiece.isLocalFrameOn B +
    (⨆ k : {k // IsAsymptotic pairTwist hf A L.neck B (x k)}, m k) - a⌋

variable {L} {S : SliceTerm hf pairTwist} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
  {B B' : Fin 4 → L.toPiece → ℍ[ℝ]} {P P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {b b' : ℝ≥0} {k : κ}

omit [T2Space N] in
/-- **Solutions have a limit** on the end. -/
theorem IsLateEndTerm.exists_isAsymptotic (h : L.IsLateEndTerm S b P) (ht : IsTwist f pairTwist)
    (hS : S.IsQuietSystem x) (hB : IsSolution L.toPiece.isLocalFrameOn P B) :
    ∃ k, IsAsymptotic pairTwist hf A L.neck B (x k) := by
  obtain ⟨k, hk⟩ := hS.exists_isNearSlice (L.later b).isProductEnd L.toPiece.isTwist ht
    (L.later b).continuous_neckTime.measurable h.isEndTerm hB.isConnection hB.integrable (c := 0)
      fun y _ i => hB.selfDualCurvature_add i y
  exact ⟨k, (isAsymptotic_later hB.isConnection b).1 hk⟩

variable (ht : IsTwist f pairTwist) (hS : S.IsQuietSystem x)
  (hm : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → m k = m k')
include ht hS hm

omit [Nonempty N] in
/-- The level of the limit on the end. -/
private theorem iSup_level_eq (hB : IsConnection (𝓡 4) pairTwist B)
    (hB' : IsConnection (𝓡 4) pairTwist B') (hn : IsNear L.toPiece.frame B' B)
    (hk : IsAsymptotic pairTwist hf A L.neck B (x k))
    (hB'x : ∃ k, IsAsymptotic pairTwist hf A L.neck B' (x k)) :
    ⨆ k : {k // IsAsymptotic pairTwist hf A L.neck B' (x k)}, m k = m k := by
  have : Nonempty {k // IsAsymptotic pairTwist hf A L.neck B' (x k)} :=
    hB'x.elim fun k hk => ⟨k, hk⟩
  exact (iSup_congr fun k' => hm _ _ (L.isProductEnd.isGaugeEquivalent_of_isNear hf
    L.toPiece.isLocalFrameOn L.toPiece.isTwist ht L.continuous_neckTime.measurable hB' hB hn
      (hS.isCritical _).1 (hS.isCritical _).1 k'.2 hk)).trans ciSup_const

/-- **The expected dimension** is the index of the linearised equation. -/
theorem HasIndexFormula.expectedDim_eq (hi : L.HasIndexFormula S x m a) {C : ℝ≥0}
    (hC : IsEmbedded L.toPiece.isLocalFrameOn pairTwist C)
    (hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn))
    (h : L.IsLateEndTerm S b P) (hB : IsSolution L.toPiece.isLocalFrameOn P B)
    (hb : ∃ K, ∀ i y, ‖B i y‖ ≤ K) (hk : IsAsymptotic pairTwist hf A L.neck B (x k)) :
    (L.expectedDim hf x m a B : ℝ) = 2 * charge L.toPiece.isLocalFrameOn B + m k - a := by
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  obtain ⟨-, h1⟩ := hi h hB hb hk (isLinearization_sliceDeriv L.toPiece.isTwist hB.isConnection
    (memLp_top_deformationPotential (fun i => (hB.isConnection i).1.continuous) hN₀ hb.choose_spec)
      hC hd)
  rw [expectedDim, iSup_level_eq ht hS hm hB.isConnection hB.isConnection (.refl B) hk ⟨k, hk⟩,
    ← h1, Int.floor_intCast]

/-- **Solutions in one class** have the same expected dimension. -/
theorem expectedDim_eq_of_inClass (h : L.IsLateEndTerm S b P) (h' : L.IsLateEndTerm S b' P')
    (hB : IsSolution L.toPiece.isLocalFrameOn P B) (hB' : IsSolution L.toPiece.isLocalFrameOn P' B')
    (hBB' : InClass L.toPiece.frame pairTwist B' B) :
    L.expectedDim hf x m a B = L.expectedDim hf x m a B' := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  obtain ⟨u, hu, hn⟩ := hBB'
  have hBu := hB.gaugeTransform hu ht'
  obtain ⟨k, hk⟩ := h.exists_isAsymptotic ht hS hB
  obtain ⟨k', hk'⟩ := h'.exists_isAsymptotic ht hS hB'
  have hku := hk.gaugeTransform L.isProductEnd he ht' hB.isConnection hu
  have h1 := hn.charge_eq L.isExhaustion hBu.isConnection hB'.isConnection hBu.integrable
    hB'.integrable
  rw [charge_gaugeTransform hu hB.isConnection] at h1
  rw [expectedDim, expectedDim, h1,
    iSup_level_eq ht hS hm hB.isConnection hB.isConnection (.refl B) hk ⟨k, hk⟩,
    iSup_level_eq ht hS hm hBu.isConnection hB'.isConnection hn.symm hku ⟨k', hk'⟩]

end General

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} (L : TwistedHalf f.toFun R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {ht : IsTwist f.toFun pairTwist} {δ : ℝ} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
  {S : SliceTerm f.isFrame pairTwist}

/-- **The index formula** holds for the levels of the slices and the degree of the half. -/
theorem hasIndexFormula (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist)
      imaginaryForms f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : S.IsQuietSystem x) (hker : ∀ k, S.HasNoKernel ht (hS.isCritical k).1) :
    L.HasIndexFormula S x (fun k => S.level ht (δ • ContinuousLinearMap.id ℝ _) (hS.isCritical k).1)
      (-L.degree δ) := fun b P B k D h hB hb hk hD => by
  obtain ⟨h1, h2⟩ := (L.later b).index_eq_degree_add hδ hS h.isEndTerm h.hasDomain h.support_subset
    hB hb ((isAsymptotic_later hB.isConnection b).2 hk) (hker k) hD
  refine ⟨h1, h2.trans ?_⟩
  rw [L.degree_later hδ]
  ring

end FurtherProofs.PropertyP.TwistedHalf
