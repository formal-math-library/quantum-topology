/-
The term of the neck of genus two on both ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.OppositeGradient
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckColumn
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ClosedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Regular

/-!
# The term of the neck of genus two on both ends

The function of the holonomies round the loops of the neck of genus two is largest at the flat
connections whose holonomies round all loops are the sign opposite to that of the weights.  On the
product with the line its gradient holds both ends at these connections.  The frame of the product
need not be that of the neck.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isPeak_term`: the maxima.
* `FurtherProofs.PropertyP.IsFramedNeck.moved_term_const_mul`: multiples of the weights.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_isHeldTerm`: the perturbation.
* `FurtherProofs.PropertyP.IsFramedNeck.isHeldEnd`,
  `FurtherProofs.PropertyP.IsFramedNeck.exists_isHeldEnd_neg`: both ends are held.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold
open FarTopology.InstantonClosed (perturbed matForm_smul matForm_transition_symm)
open InstantonFloer.Closed (OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {o o' : Manifold.Orientation (𝓡 3) N} {f f₁ : OrientedFrame o} {f' : OrientedFrame o'}

/-- **Regular connections** have no kernel. -/
theorem SliceTerm.IsHolonomyGradient.injective {G : Type*} [Group G] [Fintype G] [MulAction G N]
    {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q} (hS : S.IsHolonomyGradient) (ht : IsTwist f.toFun q)
    {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection (𝓡 3) q A) (hreg : S.IsRegular A) :
    Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hA + S.operator hA)) := by
  obtain ⟨P, π, hP⟩ := hS.exists_gradient_eq
  exact SliceTerm.injective_of_isRegular ht hA
    (fun b hb => SliceTerm.gradientDeriv_eq hP hA hb) hreg

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ} {γ : Fin 3 → N → ℍ[ℝ]} {c ε : ℝ}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)

/-- The term is the gradient of a function of the holonomies. -/
theorem isHolonomyGradient_term : (hN.term f.isFrame hκ).IsHolonomyGradient :=
  have hL : ∀ k, ((hN.layer f.isFrame hκ k).sliceTerm hN.isTwist).IsHolonomyGradient := fun k =>
    (hN.layer f.isFrame hκ k).isHolonomyGradient_sliceTerm hN.isTwist fun _ hx =>
      (hN.layer f.isFrame hκ k).flow_one_of_pairTwist hx
  (hL 0).add (hL 1)

/-- The terms vanish at the connections with the holonomies `c`. -/
theorem term_eq_zero (hγ : IsFlatFamily (hN.layer f.isFrame hκ) c γ ε) (i : Fin 3) (x : N) :
    (hN.term f.isFrame hκ).toFun γ i x = 0 := by
  have h1 : ∀ k, (hN.layer f.isFrame hκ k).term γ i x = 0 := fun k => by
    rw [LoopLayer.term]
    by_cases hx : x ∈ (hN.layer f.isFrame hκ k).region
    · rw [hγ.holonomy_eq k x hx, Quaternion.im_coe, smul_zero, ite_self]
    · rw [(hN.layer f.isFrame hκ k).weight_eq_zero hx, zero_smul, ite_self]
  exact (congrArg₂ (· + ·) (h1 0) (h1 1)).trans (add_zero 0)

/-- **The function is largest** at the connections with the holonomies `c`. -/
theorem isPeak_term (hγ : IsFlatFamily (hN.layer f.isFrame hκ) c γ ε) :
    (hN.term f.isFrame hκ).IsPeak γ (2 * Fintype.card (Fin 2) * ε) :=
  hγ.isPeak hN.isTwist fun A =>
    (Fin.sum_univ_two fun k => (hN.layer f.isFrame hκ k).term A).symm

/-- **The term for a multiple of the weights.** -/
theorem term_const_mul (r : ℝ) : (∀ A, (hN.term f.isFrame (hκ.const_mul fun _ => r)).toFun A =
      r • (hN.term f.isFrame hκ).toFun A) ∧
    ∀ A a, (hN.term f.isFrame (hκ.const_mul fun _ => r)).deriv A a =
      r • (hN.term f.isFrame hκ).deriv A a := by
  have h1 : ∀ k x, (hN.layer f.isFrame (hκ.const_mul fun _ => r) k).weight x =
      r * (hN.layer f.isFrame hκ k).weight x := fun k x => by
    show coordinateWeight _ up (loopPart k) (profileWeight _ k) x =
      r * coordinateWeight _ up (loopPart k) (profileWeight κ k) x
    unfold coordinateWeight
    split_ifs
    exacts [rfl, (mul_zero _).symm]
  have h2 : ∀ k x i (w : ℍ[ℝ]), (if i = loopDirection k then
      (hN.layer f.isFrame (hκ.const_mul fun _ => r) k).weight x • w else 0) =
        r • if i = loopDirection k then (hN.layer f.isFrame hκ k).weight x • w else 0 :=
    fun k x i w => by
      rw [h1]
      split_ifs
      exacts [mul_smul _ _ _, (smul_zero _).symm]
  exact ⟨fun A => funext₂ fun i x => (congrArg₂ (· + ·) (h2 0 x i _) (h2 1 x i _)).trans
    (smul_add _ _ _).symm, fun A a => funext₂ fun i x =>
      (congrArg₂ (· + ·) (h2 0 x i _) (h2 1 x i _)).trans (smul_add _ _ _).symm⟩

/-- **The term for a multiple of the weights** in another frame. -/
theorem moved_term_const_mul (ht₁ : IsTwist f₁.toFun pairTwist) (r : ℝ) :
    (∀ A, ((hN.term f.isFrame (hκ.const_mul fun _ => r)).moved hN.isTwist ht₁).toFun A =
      r • ((hN.term f.isFrame hκ).moved hN.isTwist ht₁).toFun A) ∧
    ∀ A a, ((hN.term f.isFrame (hκ.const_mul fun _ => r)).moved hN.isTwist ht₁).deriv A a =
      r • ((hN.term f.isFrame hκ).moved hN.isTwist ht₁).deriv A a := by
  obtain ⟨h1, h2⟩ := hN.term_const_mul (hκ := hκ) r
  exact ⟨fun A => by rw [SliceTerm.moved_toFun, SliceTerm.moved_toFun, ← matForm_smul, h1],
    fun A a => by rw [SliceTerm.moved_deriv, SliceTerm.moved_deriv, ← matForm_smul, h2]⟩

/-- Flat connections at which the term vanishes are regular in every frame. -/
private theorem isRegular_moved (hκ' : IsSmallProfile κ) (ht₁ : IsTwist f₁.toFun pairTwist)
    (hγ : (hN.term f.isFrame hκ).IsCritical (matForm (f₁.transition f) γ)) :
    ((hN.term f.isFrame hκ).moved hN.isTwist ht₁).IsRegular γ := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := ⟨⟨up 0⟩⟩
  have h := (hN.isRegular (fun _ _ => mul_comm _ _) hκ' hγ).moved hN.isHolonomyGradient_term hγ
    hN.isTwist ht₁
  rwa [matForm_transition_symm] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {ρ : ℝ → ℝ} {b : ℝ}

/-- **The term of the neck on both ends** in another frame. -/
theorem exists_isHeldTerm [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {j : OpenPartialHomeomorph (ℝ × N) M} (hκ : IsLoopProfile κ)
    (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e pairTwist) (ht₁ : IsTwist f₁.toFun pairTwist) (b : ℝ) :
    ∃ P : Perturbation (I := I) e pairTwist,
      P.IsHeldTerm ((hN.term f.isFrame (hκ.const_mul fun _ => -1)).moved hN.isTwist ht₁) τ R j
        (fun t => startCut (t - b)) b ∧
      P.IsProductTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht₁) R j fun t =>
        startCut (-t - b) - startCut (t - b) := by
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨P, hP⟩ := h.exists_isHeldTerm he ht ((hN.isLoopSum f.isFrame
    (hκ.const_mul fun _ => -1)).moved ht₁) b
  obtain ⟨h2, h3⟩ := hN.moved_term_const_mul (hκ := hκ) ht₁ (-1)
  have h4 : ∀ t (x : ℍ[ℝ]), (startCut (t - b) - startCut (-t - b)) • (-1 : ℝ) • x =
      (startCut (-t - b) - startCut (t - b)) • x := fun t x => by
    rw [neg_one_smul, smul_neg, ← neg_smul, neg_sub]
  exact ⟨P, hP, fun t i y hA => by rw [hP.isProductTerm.toFun_eq t i y hA, h2, ← h4]; rfl,
    fun t i y hA ha => by rw [hP.isProductTerm.deriv_eq t i y hA ha, h3, ← h4]; rfl⟩

variable {P : Perturbation (I := I) e pairTwist} {j : ℝ × N → M}
  {ht₁ : IsTwist f₁.toFun pairTwist}

/-- Multiples of the term of the neck. -/
theorem isProductTerm_smul
    (hP : P.IsProductTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht₁) R j ρ) (c : ℝ) :
    (c • P).IsProductTerm ((hN.term f.isFrame (hκ.const_mul fun _ => c)).moved hN.isTwist ht₁) R j
      ρ := by
  obtain ⟨h1, h2⟩ := hN.moved_term_const_mul (hκ := hκ) ht₁ c
  refine ⟨fun {A} t i y hA => ?_, fun {A a} t i y hA ha => ?_⟩
  · rw [(hP.smul c).toFun_eq t i y hA, h1, mul_comm, mul_smul]
    rfl
  · rw [(hP.smul c).deriv_eq t i y hA ha, h2, mul_comm, mul_smul]
    rfl

variable (hP : P.IsHeldTerm ((hN.term f.isFrame hκ).moved hN.isTwist ht₁) τ R j ρ b) (hb : 0 ≤ b)
  (hκ' : IsSmallProfile κ)
include hP hb hκ'

/-- **The end is held** by the maxima. -/
theorem isHeldEnd (hγ : IsConnection (𝓡 3) pairTwist γ)
    (hF : IsFlatFamily (hN.layer f.isFrame hκ) c (matForm (f₁.transition f) γ) ε) :
    ((hN.term f.isFrame hκ).moved hN.isTwist ht₁).IsRegular γ ∧
    ∀ A₀ : Fin 4 → M → ℍ[ℝ], (∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) →
      IsHeldEnd P R j ((hN.term f.isFrame hκ).moved hN.isTwist ht₁) ρ A₀ γ b := by
  have h1 := (hN.isHolonomyGradient_term (hκ := hκ)).moved hN.isTwist ht₁
  obtain ⟨C, hC⟩ := SliceTerm.exists_isPeak_moved hN.isTwist ht₁
  have h2 := hC _ _ _ (hN.isPeak_term hF)
  rw [matForm_transition_symm] at h2
  exact ⟨hN.isRegular_moved hκ' ht₁ ⟨hF.isConnection, fun i x => by
    rw [hF.curvature_eq_zero, hN.term_eq_zero hF, add_zero]⟩, fun A₀ => hP.isHeldEnd hb h1 hγ h2⟩

/-- **The other end is held**, too, in the opposite frame. -/
theorem exists_isHeldEnd_neg (hf' : f'.toFun = fun i y => -f₁.toFun i y) {j' : ℝ × N → M}
    (hj : ∀ t y, j' (t, y) = j (-t, y)) : ∃ S : SliceTerm f'.isFrame pairTwist,
      P.IsHeldTerm S (fun x => -τ x) (fun y => -R y) j' ρ b ∧
      ∀ (γ : Fin 3 → N → ℍ[ℝ]) (c ε : ℝ), IsConnection (𝓡 3) pairTwist γ →
        IsFlatFamily (hN.layer f.isFrame hκ) c (matForm (f₁.transition f) γ) ε →
        S.IsRegular (-γ) ∧ ∀ A₀ : Fin 4 → M → ℍ[ℝ], (∀ᶠ t in atBot, IsConstantAt R j A₀ γ t) →
          IsHeldEnd P (fun y => -R y) j' S ρ A₀ (-γ) b := by
  have h1 := (hN.isHolonomyGradient_term (hκ := hκ)).moved hN.isTwist ht₁
  obtain ⟨C, hC⟩ := SliceTerm.exists_isPeak_moved hN.isTwist ht₁
  obtain ⟨S, h2, h3, h4, h5⟩ := SliceTerm.exists_opposite hf'
    ((hN.term f.isFrame hκ).moved hN.isTwist ht₁)
  have h6 := hP.neg h2 h3 hj
  refine ⟨S, h6, fun γ c ε hγ hF => ⟨h4 hγ ?_, fun A₀ hA₀ => ?_⟩⟩
  · have h7 := hN.isRegular_moved (hκ := hκ.const_mul fun _ => -1) (hκ'.const_mul fun _ => by simp)
      ht₁ ⟨hF.isConnection, fun i x => by
        rw [hF.curvature_eq_zero, (hN.term_const_mul (hκ := hκ) (-1)).1, Pi.smul_apply,
          Pi.smul_apply, hN.term_eq_zero hF, smul_zero, add_zero]⟩
    exact fun φ a a1 a2 a3 a4 a5 a6 => h7 φ a a1 a2 a3 a4 a5 fun i x => by
      rw [(hN.moved_term_const_mul ht₁ (-1)).2]
      exact a6 i x
  · have h7 := hC _ _ _ (hN.isPeak_term hF)
    rw [matForm_transition_symm] at h7
    refine h6.isHeldEnd hb (h5 h1) hγ.neg (h7.neg hf' h2)
      ((tendsto_neg_atTop_atBot.eventually hA₀).mono fun t h8 y => ?_)
    have h9 : ∀ i, productForm (fun y => -R y) j' A₀ i (t, y) = -productForm R j A₀ i (-t, y) :=
      fun i => by
        simp only [productForm, hj, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
    exact ⟨by rw [h9, (h8 y).1, neg_zero], fun i => by rw [h9, (h8 y).2]; rfl⟩

end IsFramedNeck

end FurtherProofs.PropertyP
