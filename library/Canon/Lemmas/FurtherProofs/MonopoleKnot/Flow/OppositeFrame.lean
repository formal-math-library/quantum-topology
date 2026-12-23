/-
Operators of Dirac type for the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# Operators of Dirac type for the opposite frame

On a closed framed three-manifold let an isometry of the values commute with the symbol of an
operator of Dirac type.  It carries the operator for the frame to minus the operator for the
opposite frame.  If it also carries an operator on smooth sections with this symbol to minus another
one, then it carries the parts of order zero to each other, up to the sign.

## Main results

* `FurtherProofs.MonopoleKnot.exists_intertwines_turn`: the operators of Dirac type.
* `FurtherProofs.MonopoleKnot.IsZeroPart.apply_turn`: the parts of order zero.
* `FurtherProofs.MonopoleKnot.IsZeroPart.injective_perturbed`: surjective symmetric operators on
  smooth sections have no kernel on functions of class `L²_1`.
-/

open Set Filter MeasureTheory Manifold Module
open FarTopology.InstantonClosed SpectralFlow
open FurtherProofs.PropertyP (frameDeriv_neg_frame structureFunction_neg_frame
  frameVolume_neg_frame compactResolvent_neg)
open SeibergWitten (jetValue)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Abstract

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓗']
  [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'}

/-- An isometry which carries a core of one operator to a core of another and the first operator to
minus the second. -/
theorem intertwines_neg_of_hasCore [CompleteSpace 𝓗] (hT : CompactResolvent j T)
    (hT' : CompactResolvent j' T') {C C' : Type*} {c : C → X} {c' : C' → X'} (hc : HasCore j T c)
    (hc' : HasCore j' T' c') (f : C ≃ C')
    (h : ∀ i, j' (c' (f i)) = U (j (c i)) ∧ T' (c' (f i)) = -U (T (c i))) :
    Intertwines j (-T) j' T' U 0 := by
  refine intertwines_of_hasCore (compactResolvent_neg hT) hT' (c := c) (fun v w hvw => ?_) hc' U 0
    (fun i => ⟨c (f.symm i), ?_⟩) fun i => ⟨c' (f i), ?_⟩
  · obtain ⟨a, ha, ha'⟩ := hc v (-w) fun i => by
      rw [inner_neg_left, ← hvw, _root_.neg_apply, inner_neg_right, neg_neg]
    exact ⟨a, ha, by rw [_root_.neg_apply, ha', neg_neg]⟩
  · have h1 := h (f.symm i)
    rw [f.apply_symm_apply] at h1
    simp [h1.1, h1.2]
  · simp [(h i).1, (h i).2]

/-- The terms of order zero of operators which an isometry carries to each other, up to the sign. -/
theorem apply_eq_neg_of_intertwines (hj' : Function.Injective j')
    (hi : Intertwines j (-T) j' T' U 0) {K : 𝓗 →L[ℝ] 𝓗} {K' : 𝓗' →L[ℝ] 𝓗'} {a : X} {a' : X'}
    (ha : j' a' = U (j a)) (h : perturbed j' T' K' a' = -U (perturbed j T K a)) :
    K' (U (j a)) = -U (K (j a)) := by
  obtain ⟨b, h1, h2⟩ := hi.map a
  obtain rfl := hj' (h1.trans ha.symm)
  rw [perturbed_apply, perturbed_apply, h2, ha, _root_.neg_apply, _root_.zero_apply, add_zero,
    map_neg, map_add, neg_add] at h
  exact add_left_cancel h

end Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {σ : Fin 3 → F →L[ℝ] F}

/-- A surjective symmetric operator on smooth sections has no kernel on functions of class `L²_1`.
-/
theorem IsZeroPart.injective_perturbed (hσ : IsCliffordSystem σ)
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} {D : End ℝ (FrameFields he F)}
    (hZ : IsZeroPart σ Z D) (hD : D.IsSymmetric) (hs : Function.Surjective D) :
    Function.Injective (perturbed (jetValue he F) (diracL he σ _ isFrameChange_one) Z) := by
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := 𝓡 3) (M := M))
  refine (injective_iff_map_eq_zero _).2 fun a ha => (map_eq_zero_iff _ hcr.injective).1 <|
    eq_zero_of_forall_inner_toLp (he := he) fun v => ?_
  obtain ⟨w, rfl⟩ := hs v
  have h := hcr.symm a (smoothJet he ⟨w, w.contMDiff⟩)
  have h' := hZ.mem_symmOps hσ hD (jetValue he F a) (jetValue he F (smoothJet he ⟨w, w.contMDiff⟩))
  rw [← hZ w, perturbed_apply, inner_add_right, ← h, ← h', ← inner_add_left, ← perturbed_apply, ha,
    inner_zero_left]

section Turn

variable (W : F ≃ₗᵢ[ℝ] F) (h : e' = fun i y => -e i y)
include h

omit [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The operator of Dirac type for the opposite frame. -/
theorem diracFun_neg_frame (hW : ∀ k v, W (σ k v) = σ k (W v)) {φ : M → F}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ φ) (x : M) :
    diracFun he' σ (fun _ => 1) (fun y => W (φ y)) x = -W (diracFun he σ (fun _ => 1) φ x) := by
  subst h
  have h1 (i : Fin 3) : frameDeriv (fun i y => -e i y) i (fun y => W (φ y)) x =
      -W (frameDeriv e i φ x) := by
    rw [frameDeriv_neg_frame]
    exact congrArg Neg.neg (frameDeriv_clm_apply e i (W.toContinuousLinearEquiv : F →L[ℝ] F)
      (hφ.mdifferentiableAt (by simp)))
  simp only [diracFun, diracAt_apply, h1, halfDivergence, frameDivergence, frameDeriv_fun_const,
    structureFunction_neg_frame he he']
  simp [Matrix.one_apply, hW, add_comm]

variable (he he') in
/-- **The turned functions.** The isometry carries the operator of Dirac type to minus the one for
the opposite frame. -/
theorem exists_intertwines_turn (hσ : IsCliffordSystem σ) (hW : ∀ k v, W (σ k v) = σ k (W v)) :
    ∃ U : Lp F 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp F 2 (frameVolume e'),
      (∀ f, U f =ᵐ[frameVolume e] fun y => W (f y)) ∧
        Intertwines (jetValue he F) (-diracL he σ _ isFrameChange_one) (jetValue he' F)
          (diracL he' σ _ isFrameChange_one) U 0 := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have hv : frameVolume e' = frameVolume e := by rw [h, frameVolume_neg_frame he]
  have hv' : ae (frameVolume e') = ae (frameVolume e) := congrArg ae hv
  obtain ⟨U, hU⟩ : ∃ U : Lp F 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp F 2 (frameVolume e'),
      ∀ f, U f =ᵐ[frameVolume e] fun y => W (f y) := by
    rw [hv]
    exact ⟨fieldIsometry (frameVolume e) ⟨fun _ => W.toContinuousLinearEquiv, continuous_const⟩
      ⟨fun _ => W.symm.toContinuousLinearEquiv, continuous_const⟩ (fun _ => W.norm_map)
        fun _ => W.apply_symm_apply, coeFn_fieldOp _ _⟩
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := 𝓡 3) (M := M))
  have hcr' := compactResolvent_diracL hσ he' (isFrameChange_one (I := 𝓡 3) (M := M))
  let f : SmoothFun F (𝓡 3) M ≃ SmoothFun F (𝓡 3) M :=
    { toFun := fun φ => ⟨fun x => W (φ.1 x),
        (W.toContinuousLinearEquiv : F →L[ℝ] F).contMDiff.comp φ.2⟩
      invFun := fun φ => ⟨fun x => W.symm (φ.1 x),
        (W.symm.toContinuousLinearEquiv : F →L[ℝ] F).contMDiff.comp φ.2⟩
      left_inv := fun φ => by simp
      right_inv := fun φ => by simp }
  refine ⟨U, hU, intertwines_neg_of_hasCore hcr hcr' (hasCore_smoothJet hσ he isFrameChange_one)
    (hasCore_smoothJet hσ he' isFrameChange_one) f fun φ => ⟨Lp.ext ?_, Lp.ext ?_⟩⟩
  · have h1 := coeFn_smoothJet he' (f φ)
    rw [EventuallyEq, hv'] at h1 ⊢
    filter_upwards [h1, coeFn_smoothJet he φ, hU (jetValue he F (smoothJet he φ))] with x h1 h2 h3
    rw [h1, h3, h2]
    rfl
  · have h1 := coeFn_diracL_smoothJet (σ := σ) he' isFrameChange_one (f φ)
    have h2 := Lp.coeFn_neg (U (diracL he σ _ isFrameChange_one (smoothJet he φ)))
    rw [EventuallyEq, hv'] at h1 h2 ⊢
    filter_upwards [h1, h2, coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one φ,
      hU (diracL he σ _ isFrameChange_one (smoothJet he φ))] with x h1 h2 h3 h4
    rw [h1, h2, Pi.neg_apply, h4, h3]
    exact diracFun_neg_frame W h hW φ.2 x

variable {W} {U : Lp F 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp F 2 (frameVolume e')}
  (hU : ∀ f, U f =ᵐ[frameVolume e] fun y => W (f y))
include hU

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- Turned sections as square integrable functions. -/
theorem apply_toLp_turn {v : FrameFields he F} {w : FrameFields he' F}
    (hvw : ∀ y, w y = W (v y)) : U v.toLp = w.toLp := by
  have hv : ae (frameVolume e') = ae (frameVolume e) := by rw [h, frameVolume_neg_frame he]
  refine Lp.ext ?_
  have h1 := coeFn_toLp w
  rw [EventuallyEq, hv] at h1 ⊢
  filter_upwards [h1, hU v.toLp, coeFn_toLp v] with y h1 h2 h3
  rw [h1, h2, h3, hvw]

/-- The parts of order zero of operators which the isometry carries to each other, up to the sign.
-/
theorem IsZeroPart.apply_turn (hσ : IsCliffordSystem σ)
    (hi : Intertwines (jetValue he F) (-diracL he σ _ isFrameChange_one) (jetValue he' F)
      (diracL he' σ _ isFrameChange_one) U 0)
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    {Z' : Lp F 2 (frameVolume e') →L[ℝ] Lp F 2 (frameVolume e')} {D : End ℝ (FrameFields he F)}
    {D' : End ℝ (FrameFields he' F)} (hZ : IsZeroPart σ Z D) (hZ' : IsZeroPart σ Z' D')
    (hD : ∀ v w, (∀ y, w y = W (v y)) → ∀ y, D' w y = -W (D v y)) (f : Lp F 2 (frameVolume e)) :
    Z' (U f) = -U (Z f) := by
  refine (denseRange_toLpIsometry (he := he)).induction_on (p := fun f => Z' (U f) = -U (Z f)) f
    (isClosed_eq (Z'.continuous.comp U.continuous) (U.continuous.comp Z.continuous).neg) fun v => ?_
  show Z' (U v.toLp) = -U (Z v.toLp)
  let w : FrameFields he' F := .mk he' (fun y => W (v y))
    ((W.toContinuousLinearEquiv : F →L[ℝ] F).contMDiff.comp v.contMDiff)
  have hw : U v.toLp = w.toLp := apply_toLp_turn h hU fun _ => rfl
  have hDw : U (-(D v)).toLp = (D' w).toLp := apply_toLp_turn h hU fun y =>
    (hD v w (fun _ => rfl) y).trans (map_neg W _).symm
  have h5 : (-(D v)).toLp = -(D v).toLp := (toLpIsometry F he).map_neg (D v)
  rw [← jetValue_smoothJet]
  refine apply_eq_neg_of_intertwines (compactResolvent_diracL hσ he' isFrameChange_one).injective hi
    (a' := smoothJet he' ⟨w, w.contMDiff⟩) ?_ ?_
  · rw [jetValue_smoothJet, jetValue_smoothJet, hw]
  · rw [hZ', hZ, ← hDw, h5, map_neg]

end Turn

end FurtherProofs.MonopoleKnot
