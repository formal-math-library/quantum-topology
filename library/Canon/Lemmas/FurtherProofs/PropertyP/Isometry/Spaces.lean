/-
Twisted functions on isometric framed four-manifolds.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Sizes
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.FieldAlgebra
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms

/-!
# Twisted functions on isometric manifolds

An isometry of framed four-manifolds carries the spaces of twisted forms of class `L²` and `L²_1` to
each other.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.frameVolume_eq`: the volumes.
* `FurtherProofs.PropertyP.IsIsometry.exists_pushLp`: forms of class `L²`, as values of the
  deformation operator.
* `FurtherProofs.PropertyP.IsIsometry.exists_pushJets`: forms of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Composition

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {G : Type*} [Group G] [MulAction G X] [MulAction G Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

/-- Twisted functions are carried back along a map which preserves the measure. -/
theorem exists_pullLp {φ : X → Y} (hφ : MeasurePreserving φ μ ν)
    (hG : ∀ (g : G) x, φ (g • x) = g • φ x) :
    ∃ S : TwistedLp s W₀ 2 ν →L[ℝ] TwistedLp s W₀ 2 μ, ∀ F, (S F).1 =ᵐ[μ] F.1 ∘ φ := by
  set T := (Lp.compMeasurePreservingₗᵢ (E := W) (p := 2) ℝ φ hφ).toContinuousLinearMap
  have hT : ∀ F, T F =ᵐ[μ] F ∘ φ := fun F => Lp.coeFn_compMeasurePreserving F hφ
  refine ⟨(T.comp (Submodule.subtypeL _)).codRestrict _ fun F => ?_, fun F => hT F.1⟩
  obtain ⟨F, F', hF, hF'⟩ := F
  exact ⟨F' ∘ φ, (hT F).trans (hφ.quasiMeasurePreserving.ae hF), fun x => hF'.mem _, fun g x => by
    rw [Function.comp_apply, hG, hF'.smul]
    rfl⟩

end Composition

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {r : G → V →L[ℝ] V}
  {V₀ : Submodule ℝ V}

/-- Twisted functions of class `L²_1` are carried back along a diffeomorphism which preserves the
frame. -/
private theorem exists_pullJets {φ : M ≃ₘ^∞⟮I, I⟯ N} (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hφ : ∀ x i, mfderiv I I φ x (e i x) = f i (φ x))
    (hG : ∀ (g : G) x, φ (g • x) = g • φ x) :
    ∃ T : TwistedJets r V₀ hf →L[ℝ] TwistedJets r V₀ he,
      ∀ J, (T J).1.1 =ᵐ[frameVolume e] J.1.1 ∘ φ := by
  have hm := measurePreserving_of_diffeomorph hφ
  obtain ⟨T, hT⟩ : ∃ T : Lp (V × (Fin 4 → V)) 2 (frameVolume f) →L[ℝ]
      Lp (V × (Fin 4 → V)) 2 (frameVolume e), ∀ F, T F =ᵐ[frameVolume e] F ∘ φ :=
    ⟨(Lp.compMeasurePreservingₗᵢ ℝ φ hm).toContinuousLinearMap, fun F =>
      Lp.coeFn_compMeasurePreserving F hm⟩
  have h1 : ∀ J : ↥(frameSobolevJets V hf), T J.1 ∈ frameSobolevJets V he := fun J i => by
    refine (isWeakFrameDeriv_comp_diffeomorph (he' := he) hφ (J.2 i)).congr ?_ ?_
    all_goals
      filter_upwards [hT J.1] with x hx
      rw [hx]
      rfl
  have h2 : ∀ J : TwistedJets r V₀ hf, (⟨T J.1.1, h1 J.1⟩ : ↥(frameSobolevJets V he)) ∈
      twistedJets r V₀ he := by
    rintro ⟨J, J', hJ, hJ'⟩
    refine ⟨J' ∘ φ, ?_, fun x => hJ'.mem (φ x), fun g x => ?_⟩
    · filter_upwards [hT J.1, ae_comp_diffeomorph hφ hJ] with x h2 h3
      exact h2.trans h3
    · rw [Function.comp_apply, hG, hJ'.smul]
      rfl
  exact ⟨((T.comp ((Submodule.subtypeL _).comp (Submodule.subtypeL _))).codRestrict _
    fun J => h1 J.1).codRestrict _ h2, fun J => hT J.1.1⟩

/-- **Twisted functions of class `L²_1`** on manifolds with corresponding frames. -/
theorem exists_pushJets [SigmaCompactSpace N] {φ : M ≃ₘ^∞⟮I, I⟯ N}
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hφ : ∀ x i, mfderiv I I φ x (e i x) = f i (φ x)) (hG : ∀ (g : G) x, φ (g • x) = g • φ x) :
    ∃ T : TwistedJets r V₀ he ≃L[ℝ] TwistedJets r V₀ hf,
      ∀ J, ∀ᵐ x ∂frameVolume e, (T J).1.1 (φ x) = J.1.1 x := by
  have hG' : ∀ (g : G) y, φ.symm (g • y) = g • φ.symm y := fun g y => by
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [← hG, φ.symm_apply_apply, φ.symm_apply_apply]
  have hφ' := mfderiv_symm_of_diffeomorph hφ
  obtain ⟨T, hT⟩ := exists_pullJets (r := r) (V₀ := V₀) (φ := φ.symm) hf he hφ' hG'
  obtain ⟨S, hS⟩ := exists_pullJets (r := r) (V₀ := V₀) (φ := φ) he hf hφ hG
  have h1 : ∀ J, ∀ᵐ x ∂frameVolume e, (T J).1.1 (φ x) = J.1.1 x := fun J => by
    filter_upwards [ae_comp_diffeomorph hφ (hT J)] with x h1
    rw [h1, Function.comp_apply, φ.symm_apply_apply]
  refine ⟨.equivOfInverse T S (fun J => Subtype.ext (Subtype.ext (Lp.ext ?_)))
    fun J => Subtype.ext (Subtype.ext (Lp.ext ?_)), h1⟩
  · filter_upwards [hS (T J), h1 J] with x h2 h3
    rw [h2, Function.comp_apply, h3]
  · filter_upwards [hT (S J), ae_comp_diffeomorph hφ' (hS J)] with x h2 h3
    rw [h2, Function.comp_apply, h3, Function.comp_apply, φ.apply_symm_apply]

end Jets

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} [Finite ι]
  {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {R : M → Matrix (Fin 4) (Fin 4) ℝ}

/-- Bounded fields of matrices under a linear map. -/
private theorem exists_bound_linearMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] W) (hR : ∀ i j, IsBoundedFunction e fun x => R x i j) :
    ContMDiff I 𝓘(ℝ, W) ∞ (fun x => L (R x)) ∧
      ∃ C, ∀ x, ‖L (R x)‖ ≤ C ∧ ∀ k, ‖frameDeriv e k (fun x => L (R x)) x‖ ≤ C := by
  have h1 : ContMDiff I 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) ∞ fun x i j => R x i j :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => (hR i j).contMDiff
  set L' : (Fin 4 → Fin 4 → ℝ) →L[ℝ] W := L.toContinuousLinearMap
  have h2 : ∀ k x, frameDeriv e k (fun x => L (R x)) x =
      L' fun i j => frameDeriv e k (fun x => R x i j) x := fun k x => by
    have h3 : MDifferentiableAt I 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) (fun x i j => R x i j) x :=
      h1.mdifferentiableAt (by simp)
    refine (frameDeriv_clm_apply e k L' h3).trans (congrArg L' ?_)
    funext i j
    exact (frameDeriv_clm_apply e k (.proj (R := ℝ) j ∘L .proj (R := ℝ) i) h3).symm
  have h3 : ∀ l : List ι, ∃ C : ℝ≥0, ∀ x, ‖fun i j => l.foldr (frameDeriv e) (fun x => R x i j) x‖ ≤
      C := fun l => by
    choose C hC using fun i j => (hR i j).exists_le l
    refine ⟨∑ i, ∑ j, C i j, fun x => (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun j => ?_⟩
    exact (hC i j x).trans ((Finset.single_le_sum (f := fun j => C i j) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun _ _ => zero_le) (Finset.mem_univ i)))
  have := Fintype.ofFinite ι
  choose C hC using h3
  refine ⟨L'.contDiff.comp_contMDiff h1, ‖L'‖ * (C [] + ∑ k, C [k]), fun x =>
    ⟨(L'.le_opNorm _).trans ?_, fun k => ?_⟩⟩
  · gcongr
    exact (hC [] x).trans (le_add_of_nonneg_right (by positivity))
  · rw [h2]
    refine (L'.le_opNorm _).trans ?_
    gcongr
    exact (hC [k] x).trans (NNReal.coe_le_coe.2 ((Finset.single_le_sum (f := fun k => C [k])
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self))

/-- A bounded field of matrices is a bounded field of maps. -/
theorem isBoundedField_formTurn (hR : ∀ i j, IsBoundedFunction e fun x => R x i j) :
    IsBoundedField e fun x => formTurn (R x) :=
  have h := exists_bound_linearMap (W := FormSpace →L[ℝ] FormSpace)
    { toFun := fun R => formTurn (Matrix.of R)
      map_add' := fun R S => by
        ext a i : 2
        simp [formTurn_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c R => by
        ext a i : 2
        simp [formTurn_apply, mul_smul, Finset.smul_sum] } hR
  ⟨h.1, h.2⟩

omit [TopologicalSpace M] in
/-- An invariant field of matrices acts on twisted forms. -/
theorem isTwistedField_formTurn (q : G → ℍ[ℝ]) (hR : ∀ (g : G) x, R (g • x) = R x) :
    IsTwistedField (fun x => formTurn (R x)) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms where
  mem x v hv i := by
    have h1 : ∀ j, (v j).re = 0 := hv
    simp [formTurn_apply, Fin.sum_univ_four, h1]
  smul g x v := by
    ext i : 1
    simp [formTurn_apply, hR, Finset.mul_sum, Finset.sum_mul]

end Turn

/-- Matrices which preserve the norm of forms are inverted by their transposes. -/
theorem formTurn_transpose_apply {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : ∀ a, ‖formTurn S a‖ = ‖a‖)
    (a : FormSpace) : formTurn Sᵀ (formTurn S a) = a ∧ formTurn S (formTurn Sᵀ a) = a := by
  have h0 : ∀ a, formTurn Sᵀ (formTurn S a) = a := fun a => by
    have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (formTurn S)).1 hS
    rw [adjoint_formTurn] at h1
    exact DFunLike.congr_fun h1 a
  have h1 : Function.Injective (formTurn S).toLinearMap := fun a b hab => by
    rw [← h0 a, ← h0 b]
    exact congrArg (formTurn Sᵀ) hab
  obtain ⟨b, rfl⟩ := LinearMap.injective_iff_surjective.1 h1 a
  exact ⟨h0 _, congrArg (formTurn S) (h0 b)⟩

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ)

include h

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N] in
/-- Isometric frames have the same volume. -/
theorem IsIsometry.frameVolume_eq : frameVolume e' = frameVolume e := by
  have h1 := frameVolume_matrix_smul_of_abs_det_eq_one he (A := frameMatrix he e') fun x => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).2, abs_one]
  simp only [sum_frameMatrix_smul] at h1
  exact h1

omit [T2Space M] in
/-- **Twisted forms of class `L²` are carried over** by an isometry. -/
theorem IsIsometry.exists_pushLp (ht : IsTwist e q) (ht' : IsTwist e' q)
    (hR : ∀ i j, IsBoundedFunction e fun x => valueTurn (frameMatrix he e' x) i j) :
    ∃ S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f),
      ∀ F, ∀ᵐ x ∂frameVolume e,
        (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x) := by
  have hb := isBoundedField_formTurn hR
  have hRg := fun g x => ht.frameMatrix_smul ht' he g x
  have hRT : ∀ i j, IsBoundedFunction e fun x => (valueTurn (frameMatrix he e' x))ᵀ i j :=
    fun i j => hR j i
  have hO : ∀ x a, ‖formTurn (valueTurn (frameMatrix he e' x)) a‖ = ‖a‖ := fun x =>
    norm_formTurn_valueTurn (h.mem x)
  have hq : IsTwistedField (fun x => formTurn (valueTurn (frameMatrix he e' x))) (twistForm q)
      imaginaryForms (twistForm q) imaginaryForms :=
    isTwistedField_formTurn q fun g x => by rw [hRg]
  obtain ⟨S₁, hS₁⟩ := isInvertible_twistedField (μ := frameVolume e) hb.memLp_top hq
    (isBoundedField_formTurn hRT).memLp_top
      (isTwistedField_formTurn q fun g x => by rw [hRg])
      (fun x a => (formTurn_transpose_apply (hO x) a).2)
      fun x a => (formTurn_transpose_apply (hO x) a).1
  have hm := measurePreserving_of_diffeomorph h.mfderiv_eq
  have hm' := measurePreserving_of_diffeomorph (mfderiv_symm_of_diffeomorph h.mfderiv_eq)
  rw [h.frameVolume_eq] at hm hm'
  obtain ⟨S₂, hS₂⟩ := exists_pullLp (s := twistForm q) (W₀ := imaginaryForms) hm' h.symm_smul
  obtain ⟨S₃, hS₃⟩ := exists_pullLp (s := twistForm q) (W₀ := imaginaryForms) hm h.map_smul
  refine ⟨S₁.trans (.equivOfInverse S₂ S₃ (fun F => Subtype.ext (Lp.ext ?_))
    fun F => Subtype.ext (Lp.ext ?_)), fun F => ?_⟩
  · filter_upwards [hS₃ (S₂ F), hm.quasiMeasurePreserving.ae (hS₂ F)] with x h1 h2
    rw [h1, Function.comp_apply, h2, Function.comp_apply, φ.symm_apply_apply]
  · filter_upwards [hS₂ (S₃ F), hm'.quasiMeasurePreserving.ae (hS₃ F)] with x h1 h2
    rw [h1, Function.comp_apply, h2, Function.comp_apply, φ.apply_symm_apply]
  · filter_upwards [hm.quasiMeasurePreserving.ae (hS₂ (S₁ F)),
      coeFn_twistedField (μ := frameVolume e) hb.memLp_top hq F] with x h1 h2
    refine h1.trans ?_
    rw [Function.comp_apply, φ.symm_apply_apply, ← h2, ← hS₁]
    rfl

omit [SigmaCompactSpace M] [MulAction G N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [SigmaCompactSpace N] h in
/-- Rotations act on twisted forms of class `L²_1`. -/
private theorem exists_turnJets (ht : IsTwist e q) (ht' : IsTwist e' q)
    (hO : ∀ x a, ‖formTurn (frameMatrix he e' x) a‖ = ‖a‖)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he e' x i j) :
    ∃ T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
        TwistedJets (twistForm q) imaginaryForms he,
      ∀ J, ∀ᵐ x ∂frameVolume e,
        ((T J).1.1 x).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1 := by
  have hb := isBoundedField_formTurn hR
  have hRg := fun g x => ht.frameMatrix_smul ht' he g x
  have hRT : ∀ i j, IsBoundedFunction e fun x => (frameMatrix he e' x)ᵀ i j := fun i j => hR j i
  obtain ⟨T, hT⟩ := isInvertible_twistedJetMul he ht hb
    (isTwistedField_formTurn q hRg) (isBoundedField_formTurn hRT)
      (isTwistedField_formTurn q fun g x => by rw [hRg])
      (fun x a => (formTurn_transpose_apply (hO x) a).2)
      fun x a => (formTurn_transpose_apply (hO x) a).1
  refine ⟨T, fun J => ?_⟩
  have h1 : T J = twistedJetMul he ht hb (isTwistedField_formTurn q hRg) J :=
    DFunLike.congr_fun hT J
  rw [h1]
  filter_upwards [coeFn_twistedJetMul he ht hb (isTwistedField_formTurn q hRg) J] with x h2
  rw [h2]

/-- **Twisted forms of class `L²_1` are carried over** by an isometry. -/
theorem IsIsometry.exists_pushJets (he' : IsLocalFrameOn I E ∞ e' univ) (ht : IsTwist e q)
    (ht' : IsTwist e' q) (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he e' x i j) :
    ∃ T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
        TwistedJets (twistForm q) imaginaryForms hf,
      ∀ J, ∀ᵐ x ∂frameVolume e,
        ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1 := by
  have hO := fun x => (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1
  have h1 : ∀ x i j, |frameMatrix he e' x i j| ≤ 2 := fun x i j =>
    (entry_norm_bound_of_unitary (hO x) i j).trans one_le_two
  have h2 : ∀ x, frameMatrix he' e x = (frameMatrix he e' x)ᵀ := fun x => by
    rw [← mul_one (frameMatrix he' e x), ← (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (hO x),
      ← mul_assoc, frameMatrix_mul_symm he' he, one_mul]
  have hv : frameVolume e ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e := fun s => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 (by norm_num))
  obtain ⟨T₁, hT₁⟩ := exists_turnJets ht ht' (fun x => norm_formTurn (hO x)) hR
  obtain ⟨T₂, -, -, hT₂⟩ := exists_equivJets (r := twistForm q) (V₀ := imaginaryForms) ht ht' he he'
    (by rwa [h.frameVolume_eq]) (by rwa [h.frameVolume_eq]) h1 fun x i j => by
      rw [h2]
      exact h1 x j i
  obtain ⟨T₃, hT₃⟩ := PropertyP.exists_pushJets (r := twistForm q) (V₀ := imaginaryForms) he' hf
    h.mfderiv_eq h.map_smul
  refine ⟨(T₁.trans T₂).trans T₃, fun J => ?_⟩
  have hac : frameVolume e ≪ frameVolume e' := h.frameVolume_eq.ge.absolutelyContinuous
  have h3 : ((T₁.trans T₂).trans T₃) J = T₃ (T₂ (T₁ J)) := rfl
  rw [h3]
  filter_upwards [hT₁ J, hac.ae_le (hT₂ (T₁ J)), hac.ae_le (hT₃ (T₂ (T₁ J)))] with x h6 h7 h8
  rw [h8, h7, ← h6]
  rfl

end Isometry

end FurtherProofs.PropertyP
