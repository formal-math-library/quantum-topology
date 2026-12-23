/-
Complex structures on forms and isometries.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.BoundedFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Complex structures on forms and isometries

An isometry of framed four-manifolds carries complex structures on forms to such structures.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.isComplexField`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {φ : M ≃ₘ^∞⟮I, I⟯ N} {s : M → ℍ[ℝ]}

/-- **Complex structures are carried over** by an isometry. -/
theorem IsIsometry.isComplexField (h : IsIsometry G he e' f φ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist e' q) (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he e' x i j)
    (hs : IsComplexField he G s) : IsComplexField hf G fun y =>
      quaternionTurn (frameMatrix he e' (φ.symm y)) (s (φ.symm y)) := by
  set t : M → ℍ[ℝ] := fun x => quaternionTurn (frameMatrix he e' x) (s x)
  have ht1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t := contDiff_quaternionTurn.comp_contMDiff
    ((contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      (hR i j).contMDiff).prodMk_space hs.contMDiff)
  have ht2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => t (φ.symm y) := ht1.comp φ.symm.contMDiff
  have hj := h.isFrameIdentification
  have htφ : ∀ x, t (φ.symm (φ x)) = t x := fun x => by rw [φ.symm_apply_apply]
  refine ⟨ht2, fun y => ?_, fun g y => ?_, ?_, ?_⟩
  · rw [← quaternionTurn_mul (h.mem _), hs.mul_self, quaternionTurn_neg_one]
  · rw [h.symm_smul, ht.frameMatrix_smul ht' he, hs.smul]
  · obtain ⟨C, hC⟩ := hs.exists_bound
    obtain ⟨hV, D, hD⟩ := isBoundedField_formTurn fun i j => isBoundedFunction_valueTurn he hR i j
    set V := fun x => formTurn (valueTurn (frameMatrix he e' x))
    -- a form of norm `1` which is not turned
    let b : FormSpace := PiLp.single 2 0 1
    have hb : ∀ w, ‖formLeft w b‖ = ‖w‖ := fun w => by
      rw [norm_formLeft, (PiLp.norm_single 2 _ 0 1).trans norm_one, mul_one]
    have h1 : ∀ x, V x (formLeft (s x) b) = formLeft (t x) b := fun x => by
      refine (valueTurn_formLeft (h.mem x) (s x) b).trans (congrArg _ ?_)
      ext i : 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [formTurn_apply, valueTurn, b, Pi.single_apply]
    let L : ℍ[ℝ] →L[ℝ] FormSpace :=
      ContinuousLinearMap.apply ℝ FormSpace b ∘L isBoundedLinearMap_formLeft.toContinuousLinearMap
    have h2 : ∀ {w : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w → ∀ i x,
        frameDeriv e i (fun x => formLeft (w x) b) x = formLeft (frameDeriv e i w x) b :=
      fun hw i x => frameDeriv_clm_apply e i L ((hw x).mdifferentiableAt (by simp))
    have h3 : ∀ i x, ‖frameDeriv e i t x‖ ≤ D * 1 + D * C := fun i x => by
      have h4 := frameDeriv_fun_bilin e i (.id ℝ (FormSpace →L[ℝ] FormSpace))
        ((hV x).mdifferentiableAt (by simp))
        ((L.contMDiff.comp hs.contMDiff x).mdifferentiableAt (n := ∞) (by simp))
      refine (hb _).symm.trans_le ((congrArg norm ((h2 ht1 i x).symm.trans
        ((congrArg (fun w => frameDeriv e i w x) (funext h1).symm).trans h4))).trans_le ?_)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hD x).2 i) ?_
          (norm_nonneg _) ((norm_nonneg _).trans (hD x).1))
        exact (hb _).trans_le (hs.norm_eq_one x).le
      · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD x).1 ?_
          (norm_nonneg _) ((norm_nonneg _).trans (hD x).1))
        exact (congrArg norm (h2 hs.contMDiff i x)).trans_le ((hb _).trans_le (hC i x))
    refine ⟨∑ _j : Fin 4, (D * 1 + D * C), fun i y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    have h4 : frameDeriv f i (fun y => t (φ.symm y)) (φ x) = frameDeriv e' i t x :=
      (hj.frameDeriv_comp (x := x) (mem_univ x) i ((ht2 _).mdifferentiableAt (by simp))).symm.trans
        (congrArg (fun w => frameDeriv e' i w x) (funext htφ))
    refine (congrArg norm (h4.trans (frameDeriv_eq_sum_frameMatrix_smul he e' i t x))).trans_le
      (norm_sum_le_of_le _ fun j _ => ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1 i j)).trans (h3 j x)
  · refine HasCompactSupport.intro (hs.hasCompactSupport.isCompact.image φ.continuous)
      fun y hy => ?_
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    refine (leftCommutator_comp (he := hf) (he' := he') hj ht2 (fun x _ => htφ x)
      (mem_univ x)).trans ?_
    exact leftCommutator_turn_eq_zero h.mem (fun x i => (sum_frameMatrix_smul he e' i x).symm)
      hs.contMDiff ht1 (fun _ => rfl) (image_eq_zero_of_notMem_tsupport fun hx =>
        hy (mem_image_of_mem φ hx))

end FurtherProofs.PropertyP
