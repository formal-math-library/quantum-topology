/-
Relative signs of linearised equations which have a lower bound with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.ComplexLinear

/-!
# Relative signs and increasing weights

Let the complex structure on the values of forms have no torsion.  With the weight `exp (δ τ)` the
deformation operators are complex linear, and they may have one lower bound which is large in
comparison with the derivative of the perturbation, a term of the slices.  Then the linearised
equations without the weight are invertible as well, and their relative signs are `1`.

## Main results

* `FurtherProofs.PropertyP.relSign_eq_one_of_weight`: complex linear operators with a weight.
* `FurtherProofs.PropertyP.injective_sliceDeriv_of_weight`,
  `FurtherProofs.PropertyP.relSign_sliceDeriv_eq_one`: the linearised equations.
-/

open Function Set Filter Topology

namespace FurtherProofs.PropertyP

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An injective operator is invertible if it differs from an invertible one by a limit of operators
of finite rank. -/
theorem isInvertible_of_injective [CompleteSpace E] {S T : E →L[ℝ] F} (hS : S.IsInvertible)
    (h : T - S ∈ approximable E F) (hT : Injective T) : T.IsInvertible := by
  have h1 := isInvertible_id_add_of_injective (comp_mem_approximable S.inverse h) fun x hx => by
    have h2 := DFunLike.congr_fun (id_add_inverse_comp hS T) x
    have h3 : S (S.inverse (T x)) = 0 := by
      rw [show S.inverse (T x) = 0 from h2.symm.trans hx, map_zero]
    rw [hS.self_apply_inverse] at h3
    exact (injective_iff_map_eq_zero T).1 hT x h3
  rw [id_add_inverse_comp hS] at h1
  have h2 := hS.comp h1
  rwa [← ContinuousLinearMap.comp_assoc, hS.self_comp_inverse, ContinuousLinearMap.id_comp] at h2

/-- **Small perturbations** of operators with one lower bound. -/
theorem isInvertible_add_smul [CompleteSpace E] [CompleteSpace F] {j : E →L[ℝ] V} (hj : Injective j)
    {S₀ S P₀ P : E →L[ℝ] F} (hS₀ : S₀.IsInvertible) {C θ : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ)
    (hθ : C * θ < 1) (h₀ : ∀ x, ‖j x‖ ≤ C * ‖S₀ x‖) (h : ∀ x, ‖j x‖ ≤ C * ‖S x‖)
    (hP₀ : ∀ x, ‖P₀ x‖ ≤ θ * ‖j x‖) (hP : ∀ x, ‖P x‖ ≤ θ * ‖j x‖)
    (hSS : S - S₀ ∈ approximable E F) (hPP : P - P₀ ∈ approximable E F) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (S + t • P).IsInvertible := by
  have key : ∀ {S P : E →L[ℝ] F}, (∀ x, ‖j x‖ ≤ C * ‖S x‖) → (∀ x, ‖P x‖ ≤ θ * ‖j x‖) →
      ∀ x, ‖(t • P) x‖ ≤ C * θ * ‖S x‖ := fun {S P} h hP x => by
    rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖P x‖ ≤ ‖P x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ ≤ θ * (C * ‖S x‖) := (hP x).trans (mul_le_mul_of_nonneg_left (h x) hθ0)
      _ = C * θ * ‖S x‖ := by ring
  have h1 : (S₀ + t • P₀).IsInvertible := by
    obtain ⟨T, rfl⟩ := hS₀
    have h2 : ‖-(t • P₀ ∘L (T.symm : F →L[ℝ] E))‖ < 1 := by
      rw [norm_neg]
      refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hθ0) fun y => ?_).trans_lt hθ
      simpa using key h₀ hP₀ (T.symm y)
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h2
    have h3 : (T : E →L[ℝ] F) + t • P₀ = (u : F →L[ℝ] F) ∘L T := by
      rw [hu]
      ext x
      simp
    rw [h3]
    exact .comp ⟨ContinuousLinearEquiv.unitsEquiv ℝ F u, rfl⟩ ⟨T, rfl⟩
  refine isInvertible_of_injective h1 ?_ ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  · have h2 : S + t • P - (S₀ + t • P₀) = (S - S₀) + t • (P - P₀) := by
      rw [smul_sub]
      abel
    exact h2 ▸ add_mem hSS (Submodule.smul_mem _ _ hPP)
  · have h2 := key h hP x
    have h4 : S x = -((t • P) x) := eq_neg_of_add_eq_zero_left hx
    rw [← norm_neg, ← h4] at h2
    have h3 : ‖S x‖ = 0 := by
      by_contra h3
      exact h2.not_gt (mul_lt_of_lt_one_left ((norm_nonneg _).lt_of_ne' h3) hθ)
    refine (injective_iff_map_eq_zero j).1 hj x (norm_le_zero_iff.1 ((h x).trans_eq ?_))
    rw [h3, mul_zero]

variable {j : E →L[ℝ] V} {S₀ S S' P₀ P P' W : E →L[ℝ] F} {v : E →L[ℝ] E} {u : F →L[ℝ] F}
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {C θ : ℝ}

/-- **Complex linear operators with a weight.**  Let the sums of complex linear operators and small
perturbations be the conjugates of operators with a weight.  Then these are invertible, and their
relative sign is `1`. -/
theorem relSign_eq_one_of_weight [CompleteSpace E] [CompleteSpace F] (hj : Injective j)
    (hv : Injective v) (hvd : DenseRange v) (hJ : J ∘L J = -.id ℝ E) (hS₀ : S₀.IsInvertible)
    (hD₀ : (S₀ + P₀ - W).IsInvertible) (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ : C * θ < 1)
    (h₀ : ∀ x, ‖j x‖ ≤ C * ‖S₀ x‖) (hP₀ : ∀ x, ‖P₀ x‖ ≤ θ * ‖j x‖)
    (h : ∀ x, ‖j x‖ ≤ C * ‖S x‖) (hP : ∀ x, ‖P x‖ ≤ θ * ‖j x‖) (hSJ : S ∘L J = J' ∘L S)
    (hSS : S - S₀ ∈ approximable E F) (hPP : P - P₀ ∈ approximable E F)
    (hu : ∀ x, (S + P) (v x) = u ((S + P - W) x))
    (h' : ∀ x, ‖j x‖ ≤ C * ‖S' x‖) (hP' : ∀ x, ‖P' x‖ ≤ θ * ‖j x‖) (hSJ' : S' ∘L J = J' ∘L S')
    (hSS' : S' - S₀ ∈ approximable E F) (hPP' : P' - P₀ ∈ approximable E F)
    (hu' : ∀ x, (S' + P') (v x) = u ((S' + P' - W) x)) :
    (S + P - W).IsInvertible ∧ relSign (S + P - W) (S' + P' - W) = 1 := by
  have key : ∀ {S P : E →L[ℝ] F}, S - S₀ ∈ approximable E F → P - P₀ ∈ approximable E F →
      (∀ x, (S + P) (v x) = u ((S + P - W) x)) → (S + P).IsInvertible → (S + P - W).IsInvertible :=
    fun {S P} hSS hPP hu h1 => by
      refine isInvertible_of_injective hD₀ ?_ ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
      · have h2 : S + P - W - (S₀ + P₀ - W) = (S - S₀) + (P - P₀) := by abel
        exact h2 ▸ add_mem hSS hPP
      · refine (injective_iff_map_eq_zero v).1 hv x ?_
        obtain ⟨T, hT⟩ := h1
        refine (injective_iff_map_eq_zero T).1 T.injective _ ?_
        have h2 := hu x
        rw [hx, map_zero, ← hT] at h2
        exact h2
  have h1 := fun t ht => isInvertible_add_smul hj hS₀ hC hθ0 hθ h₀ h hP₀ hP hSS hPP (t := t) ht
  have h1' := fun t ht => isInvertible_add_smul hj hS₀ hC hθ0 hθ h₀ h' hP₀ hP' hSS' hPP' (t := t) ht
  have hdS : S' - S ∈ approximable E F := by
    rw [← sub_sub_sub_cancel_right S' S S₀]
    exact sub_mem hSS' hSS
  have hdP : P' - P ∈ approximable E F := by
    rw [← sub_sub_sub_cancel_right P' P P₀]
    exact sub_mem hPP' hPP
  have h2 := relSign_eq_of_paths (T := fun t => S + t • P) (T' := fun t => S' + t • P')
    (by fun_prop) (by fun_prop) h1 h1' fun t => by
      have h3 : S' + t • P' - (S + t • P) = (S' - S) + t • (P' - P) := by
        rw [smul_sub]
        abel
      exact h3 ▸ add_mem hdS (Submodule.smul_mem _ _ hdP)
  have h3 := h1 0 (left_mem_Icc.2 zero_le_one)
  have h3' := h1' 0 (left_mem_Icc.2 zero_le_one)
  have h4 := h1 1 (right_mem_Icc.2 zero_le_one)
  have h4' := h1' 1 (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, add_zero, one_smul] at h2 h3 h3' h4 h4'
  have h5 := key hSS hPP hu h4
  refine ⟨h5, ?_⟩
  rw [relSign_eq_of_intertwined (v := v) (u := u) hv hvd hu hu' h4 h4' h5, ← h2,
    relSign_eq_one_of_complex hJ h3 h3' hdS hSJ hSJ']
  · have h6 : S' + P' - (S + P) = (S' - S) + (P' - P) := by abel
    exact h6 ▸ add_mem hdS hdP
  · have h6 : S' + P' - W - (S + P - W) = (S' - S) + (P' - P) := by abel
    exact h6 ▸ add_mem hdS hdP

section Geometry

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ} {P : Perturbation (I := I) e q}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {C K θ : ℝ≥0} {A : Fin 4 → M → ℍ[ℝ]} {s : M → ℍ[ℝ]} {δ : ℝ}
  (ht : IsTwist e q) (hs : IsComplexField he G s) (hs0 : ∀ x, leftCommutator he s x = 0)
  (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hP : P.IsTermOver τ) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
  (hδ : 0 ≤ δ) (hθ : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (J : TwistedJets (twistForm q) imaginaryForms he), ‖perturbationDeriv P hB hC ht hd 0 J‖ ≤
      θ * ‖twistedValue (twistForm q) imaginaryForms he J‖) (hK : K * θ < 1)

include hP in
/-- The linearised equation and the weight. -/
theorem add_weightTerm_expJets (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (x : TwistedJets (twistForm q) imaginaryForms he) :
    (sliceDeriv P ht hA hm hC hd 0 +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he)
        (expJets ht he hτ hτG hδ x) = expLp q hτ hτG hδ (sliceDeriv P ht hA hm hC hd 0 x) := by
  set f := twistedValue (twistForm q) imaginaryForms he x
  have h1 : twistedValue (twistForm q) imaginaryForms he (expJets ht he hτ hτG hδ x) =
      expLp q hτ hτG hδ f := Subtype.ext (jetValue_jetSmul (hτ.isBoundedCutoff_exp hδ) x.1)
  have h2 : weightTerm ht he hτ hτG δ (expLp q hτ hτG hδ f) =
      expLp q hτ hτG hδ (weightTerm ht he hτ hτG δ f) := twistedField_twistedSmul _ _
        (hτ.memLp_top_weight he deformationSymbol δ) (hτ.isTwistedField_weight ht hτG δ) f
  have h3 : weightTerm ht he hτ hτG (-δ) f = -weightTerm ht he hτ hτG δ f :=
    Subtype.ext (Lp.ext (by
      filter_upwards [coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol δ)
          (hτ.isTwistedField_weight ht hτG δ) f,
        coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
          (hτ.isTwistedField_weight ht hτG (-δ)) f,
        Lp.coeFn_neg (weightTerm ht he hτ hτG δ f).1] with x h3 h4 h5
      refine h4.trans (Eq.trans ?_ h5.symm)
      have h6 : (weightTerm ht he hτ hτG δ f).1 x = _ := h3
      rw [Pi.neg_apply, h6]
      exact DFunLike.congr_fun (neg_smul δ (symbolAt e deformationSymbol τ x)) _))
  have h4 := sliceDeriv_expJets ht hA hm hC hd hτ hτG hδ (fun i x hA ha =>
    hP.deriv_smul hA ha (φ := fun t => Real.exp (-(δ * t)))
      (hτ.isBoundedCutoff_exp hδ).contMDiff hτG i x) 0 x
  rw [add_apply, h4, ContinuousLinearMap.comp_apply, h1, h2, h3, ← map_add, neg_add_cancel_right]

include hP hδ hθ hK in
/-- **The linearised equation at a connection with a lower bound** for the weight `exp (δ τ)` is
injective. -/
theorem injective_sliceDeriv_of_weight (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (h : ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ K *
      ‖(deformationOperator ht hA hm +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖) :
    Injective (sliceDeriv P ht hA hm hC hd 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => injective_expJets ht hτ hτG hδ
    (Eq.trans ?_ (map_zero _).symm)
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  set y := expJets ht he hτ hτG hδ x
  have h1 := add_weightTerm_expJets ht hC hd hP hτ hτG hδ hA hm x
  rw [hx, map_zero, sliceDeriv, map_zero, h0, add_zero, smul_zero, add_zero, add_right_comm,
    add_apply] at h1
  have h2 := h y
  rw [eq_neg_of_add_eq_zero_left h1, norm_neg] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (hθ hA y) K.coe_nonneg)
  rw [← mul_assoc] at h3
  have hK' : (K : ℝ) * θ < 1 := by exact_mod_cast hK
  have h4 : ‖twistedValue (twistForm q) imaginaryForms he y‖ = 0 := by
    nlinarith [norm_nonneg (twistedValue (twistForm q) imaginaryForms he y)]
  exact Subtype.ext (injective_jetValue he (congrArg Subtype.val
    ((norm_eq_zero.1 h4).trans (map_zero (twistedValue (twistForm q) imaginaryForms he)).symm)))

include hs hs0 hP hδ hθ hK in
/-- **The linearised equations at connections with a lower bound** for the weight `exp (δ τ)` are
invertible, and their relative signs are `1`. -/
theorem relSign_sliceDeriv_eq_one (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hb : Bijective (deformationOperator ht hA hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he))
    (hA' : (sliceDeriv P ht hA hm hC hd 0).IsInvertible)
    (h : ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ K *
      ‖(deformationOperator ht hA hm +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖)
    {A₁ A₂ : Fin 4 → M → ℍ[ℝ]} (hA₁ : IsConnection I q A₁) (hA₂ : IsConnection I q A₂)
    (hn₁ : IsNear e A₁ A) (hn₂ : IsNear e A₂ A)
    (hm₁ : MemLp (deformationPotential he A₁) ∞ (frameVolume e))
    (hm₂ : MemLp (deformationPotential he A₂) ∞ (frameVolume e))
    (h₁ : ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ K *
      ‖(deformationOperator ht hA₁ hm₁ +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖)
    (h₂ : ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ K *
      ‖(deformationOperator ht hA₂ hm₂ +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖) :
    (sliceDeriv P ht hA₁ hm₁ hC hd 0).IsInvertible ∧
      relSign (sliceDeriv P ht hA₁ hm₁ hC hd 0) (sliceDeriv P ht hA₂ hm₂ hC hd 0) = 1 := by
  set W := weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  have hD : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
      (hm : MemLp (deformationPotential he B) ∞ (frameVolume e)), sliceDeriv P ht hB hm hC hd 0 =
        deformationOperator ht hB hm + W + perturbationDeriv P hB hC ht hd 0 - W := fun hB hm => by
    rw [sliceDeriv, map_zero, h0, add_zero, smul_zero, add_zero]
    abel
  have hW : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
      (hm : MemLp (deformationPotential he B) ∞ (frameVolume e)),
      (deformationOperator ht hB hm + W) ∘L leftJets ht hs =
        leftLp q hs ∘L (deformationOperator ht hB hm + W) := fun hB hm => by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      deformationOperator_comp_leftJets ht hs hs0 hB hm, add_right_inj,
      ContinuousLinearMap.comp_assoc, twistedValue_comp_leftJets, ← ContinuousLinearMap.comp_assoc,
      weightTerm_comp_leftLp]
    rfl
  rw [hD] at hA' ⊢
  rw [hD]
  have hS : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B) (hn : IsNear e B A)
      (hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)),
      deformationOperator ht hB hm' + W - (deformationOperator ht hA hm + W) ∈ approximable _ _ :=
    fun hB hn hm' => by
      rw [add_sub_add_right_eq_sub]
      exact hn.deformationOperator_sub_mem_approximable ht hB hA hm' hm hC
  have hPP : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B) (hn : IsNear e B A)
      (hm' : MemLp (deformationPotential he B) ∞ (frameVolume e)),
      perturbationDeriv P hB hC ht hd 0 - perturbationDeriv P hA hC ht hd 0 ∈ approximable _ _ :=
    fun hB hn hm' => by
      have h1 := sub_mem (hP.sliceDeriv_sub_mem_approximable hn ht hB hA hm' hm hC hd hτ hτG)
        (hS hB hn hm')
      rw [hD, hD] at h1
      exact (congrArg (· ∈ approximable _ _) (by abel)).mp h1
  have hu : ∀ {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
      (hm : MemLp (deformationPotential he B) ∞ (frameVolume e)) x,
      (deformationOperator ht hB hm + W + perturbationDeriv P hB hC ht hd 0)
          (expJets ht he hτ hτG hδ x) = expLp q hτ hτG hδ ((deformationOperator ht hB hm + W +
        perturbationDeriv P hB hC ht hd 0 - W) x) := fun hB hm x => by
    have h1 := add_weightTerm_expJets ht hC hd hP hτ hτG hδ hB hm x
    rwa [hD, sub_add_cancel] at h1
  exact relSign_eq_one_of_weight (j := twistedValue (twistForm q) imaginaryForms he)
    (fun x y hxy => Subtype.ext (injective_jetValue he (congrArg Subtype.val hxy)))
    (injective_expJets ht hτ hτG hδ) (denseRange_expJets ht hτ hτG hδ) (leftJets_comp_self ht hs)
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2), rfl⟩
    hA' K.coe_nonneg NNReal.zero_le_coe (by exact_mod_cast hK) h
    (hθ _) h₁ (hθ _) (hW _ _) (hS hA₁ hn₁ hm₁) (hPP hA₁ hn₁ hm₁) (hu _ _) h₂ (hθ _) (hW _ _)
    (hS hA₂ hn₂ hm₂) (hPP hA₂ hn₂ hm₂) (hu _ _)

end Geometry

end FurtherProofs.PropertyP
