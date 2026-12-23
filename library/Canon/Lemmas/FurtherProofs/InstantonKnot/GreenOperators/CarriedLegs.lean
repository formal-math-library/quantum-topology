/-
Ends of coupled operators which are carried along a path of isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPaths

/-!
# Carried ends

Isomorphisms of the values carry one operator to another one. So they carry the end of a coupled
operator to an end, together with the path on which its terms move first, and then the coupling is
switched on.

## Main definitions

* `FurtherProofs.InstantonKnot.TakesOperator`: an isomorphism takes an operator to another one.
* `FurtherProofs.InstantonKnot.CarriesEnd`: isomorphisms carry an end to another one.

## Main results

* `FurtherProofs.InstantonKnot.TakesOperator.exists_of_isTurn`: turns take operators to others.
* `FurtherProofs.InstantonKnot.CarriesEnd.path_comp_add`: **the paths of limits** correspond.
* `FurtherProofs.InstantonKnot.CarriesEnd.continuous_path`: they move strongly.
-/

open MeasureTheory Set WithLp
open ContinuousLinearMap (adjoint)
open private zero_compLpL id_compLpL from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedPaths

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

section Operators

variable {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
  {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R₃ : PathOperator H₃} {L : H₁ ≃L[ℝ] H₂}
  {L' : H₂ ≃L[ℝ] H₃} {b₁ : H₁ →L[ℝ] H₁} {b₂ : H₂ →L[ℝ] H₂} {b₃ : H₃ →L[ℝ] H₃}

variable (R₁ R₂ L b₁ b₂) in
/-- The isomorphism `L` of the values takes the operator `R₁⁻¹ + b₁` to `R₂⁻¹ + b₂`. -/
structure TakesOperator : Prop where
  hasCommutator : HasCommutator R₁ R₂ L (L ∘L b₁ - b₂ ∘L L)
  hasCommutator_symm : HasCommutator R₂ R₁ L.symm (L.symm ∘L b₂ - b₁ ∘L L.symm)

namespace TakesOperator

theorem symm (h : TakesOperator R₁ R₂ L b₁ b₂) : TakesOperator R₂ R₁ L.symm b₂ b₁ :=
  ⟨h.hasCommutator_symm, h.hasCommutator⟩

private theorem hasCommutator_comp {A : H₁ →L[ℝ] H₂} {A' : H₂ →L[ℝ] H₃}
    (h : HasCommutator R₁ R₂ A (A ∘L b₁ - b₂ ∘L A))
    (h' : HasCommutator R₂ R₃ A' (A' ∘L b₂ - b₃ ∘L A')) :
    HasCommutator R₁ R₃ (A' ∘L A) ((A' ∘L A) ∘L b₁ - b₃ ∘L A' ∘L A) := by
  refine (congrArg (HasCommutator R₁ R₃ (A' ∘L A)) ?_).mp (h'.comp h)
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, sub_add_sub_cancel']

theorem trans (h : TakesOperator R₁ R₂ L b₁ b₂) (h' : TakesOperator R₂ R₃ L' b₂ b₃) :
    TakesOperator R₁ R₃ (L.trans L') b₁ b₃ := by
  have h1 : (L.trans L' : H₁ →L[ℝ] H₃) = (L' : H₂ →L[ℝ] H₃) ∘L (L : H₁ →L[ℝ] H₂) := rfl
  have h2 : ((L.trans L').symm : H₃ →L[ℝ] H₁) =
    (L.symm : H₂ →L[ℝ] H₁) ∘L (L'.symm : H₃ →L[ℝ] H₂) := rfl
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hasCommutator_comp h.hasCommutator h'.hasCommutator
  · rw [h2]
    exact hasCommutator_comp h'.hasCommutator_symm h.hasCommutator_symm

/-- **Turns** take operators to others. -/
theorem exists_of_isTurn {R : PathOperator H₁} {U c b b' : H₁ →L[ℝ] H₁}
    (h : IsTurn R (.const ℝ U) (.const ℝ c)) (hc : c = U ∘L b - b' ∘L U) :
    ∃ L : H₁ ≃L[ℝ] H₁, (L : H₁ →L[ℝ] H₁) = U ∧ TakesOperator R R L b b' := by
  obtain ⟨h0, V, c', h1, h2, h3, h4⟩ := isTurn_const_iff.1 h
  have h5 : c' = V ∘L b' - b ∘L V := ContinuousLinearMap.ext fun x => by
    have h5 := congrArg V (DFunLike.congr_fun h3 x)
    have h6 (x : H₁) : U (V x) = x := DFunLike.congr_fun h1 x
    have h7 (x : H₁) : V (U x) = x := DFunLike.congr_fun h2 x
    simp only [hc, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, h6, h7,
      zero_apply, map_zero] at h5 ⊢
    linear_combination (norm := abel) h5
  refine ⟨.equivOfInverse U V (DFunLike.congr_fun h2) (DFunLike.congr_fun h1), rfl, ?_, ?_⟩
  · exact hc ▸ h0
  · exact h5 ▸ h4

end TakesOperator

end Operators

variable {H S S' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [CompleteSpace S'] {G : PathOperator S} {G' : PathOperator S'}
  {U : unitInterval → S ≃L[ℝ] S'} {s : MovedEnd H S} {t : MovedEnd H S'} {κ : ℝ}

variable (G G' U s t) in
/-- The isomorphisms `U θ` of the values of the second operator carry the end `s` to the end `t`,
and `G⁻¹` to `G'⁻¹` together with the terms. -/
structure CarriesEnd : Prop where
  β₁_eq : t.β₁ = s.β₁
  n_eq : t.n = U 1 ∘L s.n
  n'_eq : t.n' = U 1 ∘L s.n'
  norm_apply (x : S) : ‖U 1 x‖ = ‖x‖
  takesOperator (θ : unitInterval) :
    TakesOperator G G' (U θ) (adjoint (s.terms θ)) (adjoint (t.terms θ))

/-- The terms move during the first half of the path of limits. -/
private def termTime (z : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * z : ℝ)

/-- The coupling is switched on during the last half of the path of limits. -/
private def couplingTime (z : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (2 * z - 1 : ℝ)

private theorem continuous_termTime : Continuous termTime :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private theorem continuous_couplingTime : Continuous couplingTime :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private theorem termTime_eq_one_or (z : unitInterval) : termTime z = 1 ∨ couplingTime z = 0 := by
  rcases le_total (1 : ℝ) (2 * z) with h | h
  · exact .inl (projIcc_of_right_le zero_le_one h)
  · exact .inr (projIcc_of_le_left zero_le_one (sub_nonpos.2 h))

/-- The path of limits of an end. -/
private theorem MovedEnd.path_apply (s : MovedEnd H S) (κ : ℝ) (z : unitInterval)
    (x : WithLp 2 (H × S)) : s.path κ z x =
      toLp 2 (s.β₁ x.fst + (couplingTime z * κ : ℝ) • -adjoint s.n' x.snd,
        adjoint (s.terms (termTime z)) x.snd + (couplingTime z * κ : ℝ) • s.n x.fst) := by
  rw [MovedEnd.path, Path.trans_apply]
  split_ifs with hz
  · have h1 : couplingTime z = 0 := projIcc_of_le_left zero_le_one (by linarith)
    have h2 : termTime z = ⟨2 * z, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨z.2.1, hz⟩⟩ :=
      projIcc_of_mem _ _
    simp only [h1, h2, Icc.coe_zero, zero_mul, zero_smul, add_zero]
    rfl
  · have h1 : termTime z = 1 := projIcc_of_right_le zero_le_one (by linarith)
    have h2 : couplingTime z = ⟨2 * z - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 hz).le, z.2.2⟩⟩ := projIcc_of_mem _ _
    rw [h1, h2, s.terms.target]
    rfl

namespace CarriesEnd

/-- **The paths of limits** correspond to each other. -/
theorem path_comp_add (h : CarriesEnd G G' U s t) (κ : ℝ) (z : unitInterval) :
    let A := pairEquiv (.refl ℝ H) (U (termTime z))
    t.path κ z ∘L A + blockTerm 0 0 0 (U (termTime z) ∘L adjoint (s.terms (termTime z)) -
      adjoint (t.terms (termTime z)) ∘L U (termTime z)) = A ∘L s.path κ z := by
  intro A
  refine ContinuousLinearMap.ext fun x => ?_
  have h0 : A x = toLp 2 (x.fst, U (termTime z) x.snd) := rfl
  have h1 (y : WithLp 2 (H × S)) : A y = toLp 2 (y.fst, U (termTime z) y.snd) := rfl
  have h2 : (couplingTime z * κ : ℝ) • adjoint t.n' (U (termTime z) x.snd) =
      (couplingTime z * κ : ℝ) • adjoint s.n' x.snd := by
    rcases termTime_eq_one_or z with hz | hz
    · have h3 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (U 1 : S →L[ℝ] S')).1
        h.norm_apply
      rw [hz, h.n'_eq, ContinuousLinearMap.adjoint_comp]
      exact congrArg (fun x => _ • adjoint s.n' x) (DFunLike.congr_fun h3 x.snd)
    · simp only [hz, Icc.coe_zero, zero_mul, zero_smul]
  have h3 : (couplingTime z * κ : ℝ) • t.n x.fst =
      (couplingTime z * κ : ℝ) • U (termTime z) (s.n x.fst) := by
    rcases termTime_eq_one_or z with hz | hz
    · rw [hz, h.n_eq]
      rfl
    · simp only [hz, Icc.coe_zero, zero_mul, zero_smul]
  change t.path κ z (A x) + toLp 2 (0 + 0, 0 + (U (termTime z) (adjoint (s.terms (termTime z))
    x.snd) - adjoint (t.terms (termTime z)) (U (termTime z) x.snd))) = A (s.path κ z x)
  rw [h1, h1, MovedEnd.path_apply, MovedEnd.path_apply, h.β₁_eq]
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · change s.β₁ x.fst + (couplingTime z * κ : ℝ) • -adjoint t.n' (U (termTime z) x.snd) +
      (0 + 0) = s.β₁ x.fst + (couplingTime z * κ : ℝ) • -adjoint s.n' x.snd
    rw [smul_neg, smul_neg, h2, add_zero, add_zero]
  · change adjoint (t.terms (termTime z)) (U (termTime z) x.snd) +
      (couplingTime z * κ : ℝ) • t.n x.fst + (0 + (U (termTime z) (adjoint (s.terms (termTime z))
        x.snd) - adjoint (t.terms (termTime z)) (U (termTime z) x.snd))) =
      U (termTime z) (adjoint (s.terms (termTime z)) x.snd + (couplingTime z * κ : ℝ) • s.n x.fst)
    rw [map_add, map_smul, h3]
    abel

omit [CompleteSpace H] [CompleteSpace S] [CompleteSpace S'] in
private theorem hasCommutator_pairEquiv {R : PathOperator H} {A : S ≃L[ℝ] S'} {c : S →L[ℝ] S'}
    (h : HasCommutator G G' A c) : HasCommutator (greenSum R G) (greenSum R G')
      (pairEquiv (.refl ℝ H) A) (blockTerm 0 0 0 c) := by
  have h1 : (pairEquiv (.refl ℝ H) A : WithLp 2 (H × S) →L[ℝ] WithLp 2 (H × S')) =
      blockTerm (.id ℝ H) 0 0 A :=
    ContinuousLinearMap.ext fun x => congrArg (toLp 2) (Prod.ext (add_zero x.fst).symm
      (zero_add (A x.snd)).symm)
  rw [h1]
  refine .blockTerm (fun f => ?_) (fun f => ?_) (fun f => ?_) h
  · rw [id_compLpL, id_compLpL, zero_compLpL, map_zero, sub_self]
  all_goals rw [zero_compLpL, zero_compLpL, map_zero, sub_self]

end CarriesEnd

section Families

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {W : Type*}
  [TopologicalSpace W] {T : W → Type u} [∀ w, NormedAddCommGroup (T w)]
  [∀ w, InnerProductSpace ℝ (T w)] [∀ w, CompleteSpace (T w)] {A : ∀ w, T w ≃L[ℝ] K}
  {F : ∀ w, PathOperator (T w)} {V : ∀ w, unitInterval → S ≃L[ℝ] T w} {a : ∀ w, MovedEnd H (T w)}

/-- **The paths of limits move strongly** if this is so for the isometries. -/
theorem CarriesEnd.continuous_path (h : ∀ w, CarriesEnd G (F w) (V w) s (a w))
    (hV : ∀ x, Continuous fun w => A w (V w 1 x))
    (hV' : ∀ k, Continuous fun w => (V w 1).symm ((A w).symm k))
    (ha : Continuous fun y : W × unitInterval =>
      (A y.1).arrowCongr (A y.1) (adjoint ((a y.1).terms y.2))) (κ : ℝ) (k : WithLp 2 (H × K)) :
    Continuous fun y : W × unitInterval => (pairEquiv (.refl ℝ H) (A y.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A y.1)) ((a y.1).path κ y.2) k := by
  have h1 (w : W) (z : unitInterval) : (pairEquiv (.refl ℝ H) (A w)).arrowCongr
      (pairEquiv (.refl ℝ H) (A w)) ((a w).path κ z) k = toLp 2
        (s.β₁ k.fst + (couplingTime z * κ : ℝ) • -adjoint s.n' ((V w 1).symm ((A w).symm k.snd)),
          (A w).arrowCongr (A w) (adjoint ((a w).terms (termTime z))) k.snd +
            (couplingTime z * κ : ℝ) • A w (V w 1 (s.n k.fst))) := by
    have h2 : adjoint (a w).n' ((A w).symm k.snd) =
        adjoint s.n' ((V w 1).symm ((A w).symm k.snd)) := by
      have h3 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (V w 1 : S →L[ℝ] T w)).1
        (h w).norm_apply
      have h4 := DFunLike.congr_fun h3 ((V w 1).symm ((A w).symm k.snd))
      rw [(h w).n'_eq, ContinuousLinearMap.adjoint_comp]
      refine congrArg (adjoint s.n') (Eq.trans ?_ h4)
      exact congrArg (adjoint (V w 1 : S →L[ℝ] T w)) ((V w 1).apply_symm_apply _).symm
    have h3 : (pairEquiv (.refl ℝ H) (A w)).symm k = toLp 2 (k.fst, (A w).symm k.snd) := rfl
    change pairEquiv (.refl ℝ H) (A w) ((a w).path κ z ((pairEquiv (.refl ℝ H) (A w)).symm k)) = _
    rw [h3, MovedEnd.path_apply, (h w).β₁_eq]
    refine ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact congrArg (fun x => s.β₁ k.fst + (couplingTime z * κ : ℝ) • -x) h2
    · refine (map_add (A w) _ _).trans (congrArg₂ (· + ·) rfl ?_)
      rw [map_smul, (h w).n_eq]
      rfl
  have h2 : Continuous fun y : W × unitInterval => (couplingTime y.2 * κ : ℝ) :=
    (continuous_subtype_val.comp (continuous_couplingTime.comp continuous_snd)).mul_const κ
  simp only [h1]
  refine (prodContinuousLinearEquiv 2 ℝ H K).symm.continuous.comp (.prodMk ?_ ?_)
  · exact (h2.smul ((adjoint s.n').continuous.comp ((hV' _).comp continuous_fst)).neg).const_add _
  · exact ((ha.comp (continuous_fst.prodMk (continuous_termTime.comp continuous_snd))).clm_apply
      continuous_const).add (h2.smul ((hV _).comp continuous_fst))

end Families

end FurtherProofs.InstantonKnot
