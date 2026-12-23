/-
The equation of anti-self-duality with an exponential weight, near a connection whose ends vary.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.QuadraticMap
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathEquation

/-!
# The weighted equation with varying ends

Let `A` be a connection and `a k` finitely many forms which do not decay, such that the self-dual
curvatures of `A` and of `A + ∑ k, y k • a k` are equal up to forms which decay faster than
`exp (-(δ τ))`.  Then the equation of anti-self-duality with gauge fixing for
`A + ∑ k, y k • a k + exp (-(δ τ)) J`, multiplied by `exp (δ τ)`, is a polynomial of degree two in
the twisted form `J` of class `L²_1` and in the numbers `y k`.

## Main definitions

* `FurtherProofs.PropertyP.IsEndFamily he q τ δ A a`: the conditions on the forms `a k`.
* `FurtherProofs.PropertyP.IsEndFamily.equation`: the equation.

## Main results

* `FurtherProofs.PropertyP.IsEndFamily.coeFn_equation`: its values.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {τ : M → ℝ} {δ : ℝ} {A : Fin 4 → M → ℍ[ℝ]} {κ : Type*} [Fintype κ] {a : κ → M → FormSpace}

/-- **A family of ends** at the connection `A`: bounded twisted forms `a k`, which need not decay,
such that the self-dual curvature of `A + ∑ k, y k • a k`, minus that of `A`, multiplied by
`exp (δ τ)`, is square integrable. -/
structure IsEndFamily (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (τ : M → ℝ) (δ : ℝ)
    (A : Fin 4 → M → ℍ[ℝ]) (a : κ → M → FormSpace) : Prop where
  contMDiff (k : κ) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (a k)
  isCarried (k : κ) : IsCarried (twistForm q) imaginaryForms (a k)
  exists_bound (k : κ) : ∃ K, ∀ x, ‖a k x‖ ≤ K
  memLp_deriv (k : κ) : MemLp (fun x => Real.exp (δ * τ x) •
    selfDualPart (deformationAt he A (a k) x)) 2 (frameVolume e)
  memLp_bracket (k l : κ) : MemLp (fun x => Real.exp (δ * τ x) •
    selfDualPart (formBracket (a k x) (a l x))) 2 (frameVolume e)

namespace IsEndFamily

variable (h : IsEndFamily he q τ δ A a) (ht : IsTwist e q) (hA : IsConnection I q A)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

omit [Fintype κ] in
include h in
theorem isConnection (k : κ) : IsConnection I q (components (a k)) := fun i =>
  ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff (h.contMDiff k),
    fun x => (h.isCarried k).mem x i, fun g x => congrArg (fun v : FormSpace => v i)
      ((h.isCarried k).smul g x)⟩

/-- The derivative of the self-dual curvature in the direction `a k`. -/
def derivTerm (k : κ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  ⟨(h.memLp_deriv k).toLp _, _, (h.memLp_deriv k).coeFn_toLp, fun x =>
    imaginaryForms.smul_mem _ (Fin.cases rfl fun i =>
      (isCarried_deformationAt ht hA (h.contMDiff k) (h.isCarried k)).mem x i.succ), fun g x => by
    rw [hτG, (isCarried_deformationAt ht hA (h.contMDiff k) (h.isCarried k)).smul,
      selfDualPart_twistForm, map_smul]⟩

/-- The second derivatives of the self-dual curvature. -/
def bracketTerm (k l : κ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  ⟨(h.memLp_bracket k l).toLp _, _, (h.memLp_bracket k l).coeFn_toLp, fun x =>
    imaginaryForms.smul_mem _ (Fin.cases rfl fun i => formBracket_mem_imaginaryForms _ _ i.succ),
    fun g x => by
      rw [hτG, (h.isCarried k).smul, (h.isCarried l).smul, formBracket_twistForm (ht.ne_zero g),
        selfDualPart_twistForm, map_smul]⟩

/-- The derivative of the deformation operator in the direction `a k`. -/
def fieldTerm (k : κ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) (fun x => formBracket (a k x)) (by
    obtain ⟨K, hK⟩ := h.exists_bound k
    exact memLp_top_of_bound (formBracket.continuous.comp
      (h.contMDiff k).continuous).aestronglyMeasurable (32 * K) (ae_of_all _ fun x =>
        ContinuousLinearMap.opNorm_le_bound _ (by linarith [(norm_nonneg _).trans (hK x)])
          fun v => (norm_formBracket_le _ v).trans (by
            rw [mul_assoc]
            gcongr
            exact hK x)))
    ⟨fun x v _ => formBracket_mem_imaginaryForms _ v, fun g x v => by
      rw [(h.isCarried k).smul, formBracket_twistForm (ht.ne_zero g)]⟩

omit [Fintype κ] in
/-- The values of the derivative of the deformation operator. -/
theorem coeFn_fieldTerm (k : κ) (F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    (h.fieldTerm ht k F).1 =ᵐ[frameVolume e] fun x => formBracket (a k x) (F.1 x) :=
  coeFn_twistedField _ _ F

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ) (hδ : 0 ≤ δ)
  {C : ℝ≥0} (hC : IsEmbedded he q C)

/-- **The weighted equation with varying ends.** -/
def equation : TwistedJets (twistForm q) imaginaryForms he × (κ → ℝ) →
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  quadraticMap
    (parameterLinear (weightedDeformation ht hA hm hτ hτG δ) (h.derivTerm ht hA hτG))
    (parameterBilinear (ContinuousLinearMap.compL ℝ (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
        (expLp q hτ hτG hδ) ∘L bracketMap hC ht)
      (fun k => h.fieldTerm ht k ∘L twistedValue (twistForm q) imaginaryForms he)
      (h.bracketTerm ht hτG))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
include h in
/-- The sum `∑ k, y k • a k` is smooth. -/
theorem contMDiff_sum (y : κ → ℝ) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (∑ k, y k • a k) := by
  have h1 : ∑ k, y k • a k = fun x => ∑ k, y k • a k x := by
    funext x
    simp
  rw [h1]
  exact ContMDiff.sum fun k _ =>
    (y k • ContinuousLinearMap.id ℝ FormSpace).contDiff.comp_contMDiff (h.contMDiff k)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
include h in
/-- The values of the weighted equation at a point. -/
private theorem value_eq (hτ : IsExhaustion e τ) (hA : IsConnection I q A)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) (y : κ → ℝ) (x : M) (v : FormSpace)
    (p : Fin 4 → FormSpace) : Real.exp (-(δ * τ x)) •
      (∑ k, deformationSymbol k (p k) + deformationPotential he A x v +
        -δ • symbolAt e deformationSymbol τ x v +
        ∑ k, y k • Real.exp (δ * τ x) • selfDualPart (deformationAt he A (a k) x) +
        (1 / 2 : ℝ) • (Real.exp (-(δ * τ x)) • formBracket v v +
          (2 : ℝ) • ∑ k, y k • formBracket (a k x) v +
          ∑ p : κ × κ, (y p.1 * y p.2) • Real.exp (δ * τ x) •
            selfDualPart (formBracket (a p.1 x) (a p.2 x)))) =
      ∑ k, deformationSymbol k (Real.exp (-(δ * τ x)) • p k +
          frameDeriv e k (fun x => Real.exp (-(δ * τ x))) x • v) +
        (deformationPotential he A x (Real.exp (-(δ * τ x)) • v) +
          formBracket ((∑ k, y k • a k) x) (Real.exp (-(δ * τ x)) • v)) +
        (1 / 2 : ℝ) • formBracket (Real.exp (-(δ * τ x)) • v) (Real.exp (-(δ * τ x)) • v) +
        selfDualForm (selfDualCurvature he (A + components (∑ k, y k • a k))) x := by
  set θ : M → ℝ := fun x => Real.exp (-(δ * τ x))
  have hθ0 : Real.exp (-(δ * τ x)) * Real.exp (δ * τ x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set α := ∑ k, y k • a k with hα
  have g5 : α x = ∑ k, y k • a k x := by simp [hα]
  rw [selfDualForm_selfDualCurvature_add hA (h.contMDiff_sum y)]
  have c1 : ∑ k, y k • Real.exp (δ * τ x) • selfDualPart (deformationAt he A (a k) x) =
      Real.exp (δ * τ x) • ∑ k, y k • selfDualPart (deformationAt he A (a k) x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have c2 : ∑ p : κ × κ, (y p.1 * y p.2) • Real.exp (δ * τ x) •
      selfDualPart (formBracket (a p.1 x) (a p.2 x)) = Real.exp (δ * τ x) •
        ∑ p : κ × κ, (y p.1 * y p.2) • selfDualPart (formBracket (a p.1 x) (a p.2 x)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have c3 : ∑ k, deformationSymbol k (θ x • p k + frameDeriv e k θ x • v) =
      θ x • ∑ k, deformationSymbol k (p k) - (θ x * δ) • symbolAt e deformationSymbol τ x v := by
    have h1 : symbolAt e deformationSymbol τ x v =
        ∑ k, frameDeriv e k τ x • deformationSymbol k v := by simp [symbolAt]
    rw [h1, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_smul, map_smul, hτ.frameDeriv_exp, neg_smul, ← sub_eq_add_neg, smul_smul,
      mul_assoc]
  have c4 : selfDualPart (deformationAt he A α x + (1 / 2 : ℝ) • formBracket (α x) (α x)) =
      ∑ k, y k • selfDualPart (deformationAt he A (a k) x) + (1 / 2 : ℝ) •
        ∑ p : κ × κ, (y p.1 * y p.2) • selfDualPart (formBracket (a p.1 x) (a p.2 x)) := by
    rw [hα, deformationAt_sum_smul h.contMDiff, ← hα, g5, map_add, map_smul, map_sum, map_sum]
    simp only [map_smul, map_sum, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      Fintype.sum_prod_type, mul_smul, Finset.smul_sum]
    refine congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_))
    rw [smul_comm (y l)]
  have c5 : selfDualForm (selfDualCurvature he A) x = 0 := by
    ext i : 1
    exact Fin.cases rfl (fun i => hF i x) i
  have c6 : formBracket (α x) (θ x • v) = θ x • ∑ k, y k • formBracket (a k x) v := by
    rw [g5, map_smul, map_sum]
    simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply]
  rw [c1, c2, c3, c4, c5, c6]
  simp only [map_smul, _root_.smul_apply]
  generalize ∑ k, y k • selfDualPart (deformationAt he A (a k) x) = E4
  generalize ∑ p : κ × κ, (y p.1 * y p.2) • selfDualPart (formBracket (a p.1 x) (a p.2 x)) = E7
  match_scalars <;> first | ring1 | linear_combination hθ0 | linear_combination (1 / 2 : ℝ) * hθ0

/-- **The values of the weighted equation.** -/
theorem coeFn_equation (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (J : TwistedJets (twistForm q) imaginaryForms he) (y : κ → ℝ)
    (hA' : IsConnection I q (A + components (∑ k, y k • a k)))
    (hm' : MemLp (deformationPotential he (A + components (∑ k, y k • a k))) ∞ (frameVolume e))
    (hF : ∀ i x, selfDualCurvature he A i x = 0) :
    ∀ᵐ x ∂frameVolume e, Real.exp (-(δ * τ x)) •
      (h.equation ht hA hτG hm hτ hδ hC (J, y)).1 x =
      (sliceMap 0 ht hA' hm' hC hd (expJets ht he hτ hτG hδ J)).1 x +
        selfDualForm (selfDualCurvature he (A + components (∑ k, y k • a k))) x := by
  set α := ∑ k, y k • a k with hα
  have hαc : ContMDiff I 𝓘(ℝ, FormSpace) ∞ α := by
    have h1 : α = fun x => ∑ k, y k • a k x := by
      funext x
      simp [hα]
    rw [h1]
    exact ContMDiff.sum fun k _ =>
      (y k • ContinuousLinearMap.id ℝ FormSpace).contDiff.comp_contMDiff (h.contMDiff k)
  set θ : M → ℝ := fun x => Real.exp (-(δ * τ x))
  set J' := expJets ht he hτ hτG hδ J
  set T := weightedDeformation ht hA hm hτ hτG δ J
  set W := weightTerm ht he hτ hτG (-δ) (twistedValue (twistForm q) imaginaryForms he J)
  set Q := expLp q hτ hτG hδ (bracketMap hC ht J J)
  set S := ∑ k, y k • h.fieldTerm ht k (twistedValue (twistForm q) imaginaryForms he J)
  set D := ∑ k, y k • h.derivTerm ht hA hτG k
  set B := ∑ p : κ × κ, (y p.1 * y p.2) • h.bracketTerm ht hτG p.1 p.2
  have h0 : h.equation ht hA hτG hm hτ hδ hC (J, y) =
      T + D + (1 / 2 : ℝ) • (Q + (2 : ℝ) • S + B) := by
    rw [equation, quadraticMap, parameterLinear_apply, parameterBilinear_apply]
    rfl
  rw [h0, sliceMap_zero_eq]
  have hT : T.1 = (deformationOperator ht hA hm J).1 + W.1 := rfl
  have hθ0 : ∀ x, θ x * Real.exp (δ * τ x) = 1 := fun x => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  filter_upwards [Lp.coeFn_add (T.1 + D.1) ((1 / 2 : ℝ) • (Q.1 + (2 : ℝ) • S.1 + B.1)),
    Lp.coeFn_add T.1 D.1, Lp.coeFn_smul (1 / 2 : ℝ) (Q.1 + (2 : ℝ) • S.1 + B.1),
    Lp.coeFn_add (Q.1 + (2 : ℝ) • S.1) B.1, Lp.coeFn_add Q.1 ((2 : ℝ) • S.1),
    Lp.coeFn_smul (2 : ℝ) S.1, Lp.coeFn_add (deformationOperator ht hA hm J).1 W.1,
    coeFn_deformationOperator ht hA hm J,
    coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
      (hτ.isTwistedField_weight ht hτG (-δ)) (twistedValue (twistForm q) imaginaryForms he J),
    coeFn_jetValue he J.1, coeFn_lpSmul (hτ.isBoundedCutoff_exp hδ) (bracketMap hC ht J J).1,
    coeFn_bracketMap hC ht J J,
    coeFn_sum_smul y fun k => h.fieldTerm ht k (twistedValue (twistForm q) imaginaryForms he J),
    ae_all_iff.2 fun k =>
      h.coeFn_fieldTerm ht k (twistedValue (twistForm q) imaginaryForms he J),
    coeFn_sum_smul y (h.derivTerm ht hA hτG), ae_all_iff.2 fun k => (h.memLp_deriv k).coeFn_toLp,
    coeFn_sum_smul (fun p : κ × κ => y p.1 * y p.2) fun p => h.bracketTerm ht hτG p.1 p.2,
    ae_all_iff.2 fun p : κ × κ => (h.memLp_bracket p.1 p.2).coeFn_toLp,
    coeFn_deformationOperator ht hA' hm' J', coeFn_bracketMap hC ht J' J',
    coeFn_jetSmul he (hτ.isBoundedCutoff_exp hδ) J.1, Lp.coeFn_add
      (deformationOperator ht hA' hm' J').1 ((1 / 2 : ℝ) • (bracketMap hC ht J' J').1),
    Lp.coeFn_smul (1 / 2 : ℝ) (bracketMap hC ht J' J').1] with x
    f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 r1 r2 r3 r4 r5
  have g1 : (T + D + (1 / 2 : ℝ) • (Q + (2 : ℝ) • S + B)).1 x = T.1 x + D.1 x +
      (1 / 2 : ℝ) • (Q.1 x + (2 : ℝ) • S.1 x + B.1 x) := by
    refine f1.trans ?_
    rw [Pi.add_apply, f2, Pi.add_apply, f3, Pi.smul_apply, f4, Pi.add_apply, f5, Pi.add_apply, f6,
      Pi.smul_apply]
  have g2 : (deformationOperator ht hA' hm' J' + (1 / 2 : ℝ) • bracketMap hC ht J' J').1 x =
      (deformationOperator ht hA' hm' J').1 x + (1 / 2 : ℝ) • (bracketMap hC ht J' J').1 x := by
    refine r4.trans ?_
    rw [Pi.add_apply, r5, Pi.smul_apply]
  have g3 : J'.1.1 x = _ := r3
  have g4 : ∀ v, deformationPotential he (A + components α) x v =
      deformationPotential he A x v + formBracket (α x) v := fun v => by
    have h1 : (WithLp.toLp 2 fun i => (A + components α) i x : FormSpace) =
        WithLp.toLp 2 (fun i => A i x) + α x := rfl
    rw [deformationPotential_eq, deformationPotential_eq he A, h1, map_add, ← add_assoc]
    rfl
  have g5 : α x = ∑ k, y k • a k x := by simp [hα]
  set v := (J.1.1 x).1
  set p := (J.1.1 x).2
  have g6 : W.1 x = -δ • symbolAt e deformationSymbol τ x v := by
    refine f9.trans ?_
    rw [_root_.smul_apply]
    exact congrArg (fun u => -δ • symbolAt e deformationSymbol τ x u) f10
  have g7 : Q.1 x = θ x • formBracket v v := by
    refine f11.trans ?_
    rw [f12]
  have g8 : S.1 x = ∑ k, y k • formBracket (a k x) v := by
    refine f13.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [f14 k]
    exact congrArg (fun u => y k • formBracket (a k x) u) f10
  have g9 : D.1 x = ∑ k, y k • Real.exp (δ * τ x) • selfDualPart (deformationAt he A (a k) x) :=
    f15.trans (Finset.sum_congr rfl fun k _ => congrArg (y k • ·) (f16 k))
  have g10 : B.1 x = ∑ p : κ × κ, (y p.1 * y p.2) • Real.exp (δ * τ x) •
      selfDualPart (formBracket (a p.1 x) (a p.2 x)) :=
    f17.trans (Finset.sum_congr rfl fun p _ => congrArg ((y p.1 * y p.2) • ·) (f18 p))
  rw [g1, hT, f7, Pi.add_apply, f8, g2, r1, r2, g3, g4, g6, g7, g8, g9, g10]
  exact h.value_eq hτ hA hF y x v p

end IsEndFamily

end FurtherProofs.PropertyP
