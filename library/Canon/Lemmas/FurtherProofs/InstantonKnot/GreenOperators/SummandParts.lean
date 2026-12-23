/-
The summands of the values of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums

/-!
# Summands are parts of the values

The values of a direct sum of operators over a line have two parts.  An operator with further
unknowns and equations beside one without them acts on one part.

## Main results

* `FurtherProofs.InstantonKnot.isGreenPart_lpInl`,
  `FurtherProofs.InstantonKnot.isGreenPart_lpInr`: summands are parts.
* `FurtherProofs.InstantonKnot.greenTogether_withoutBorder_right`,
  `FurtherProofs.InstantonKnot.BorderFunction.greenTogether_withoutBorder_left`: **operators on one
  summand** are operators on a part.
-/

open ContinuousLinearMap MeasureTheory WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' H₂ H₃ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] {R : PathOperator H} {R' : PathOperator H'} {R₂ : PathOperator H₂}
  {R₃ : PathOperator H₃} {ι : H₂ →L[ℝ] H} {π : H →L[ℝ] H₂} {ι' : H₃ →L[ℝ] H₂} {π' : H₂ →L[ℝ] H₃}

theorem compLpL_lpInl (f : SquarePaths H) :
    (lpInl H H').compLpL 2 volume f = (lpProd H H' volume).symm (f, 0) := by
  change _ = (lpInl H H').compLpL 2 volume f + (lpInr H H').compLpL 2 volume 0
  rw [map_zero, add_zero]

theorem compLpL_lpInr (f : SquarePaths H') :
    (lpInr H H').compLpL 2 volume f = (lpProd H H' volume).symm (0, f) := by
  change _ = (lpInl H H').compLpL 2 volume 0 + (lpInr H H').compLpL 2 volume f
  rw [map_zero, zero_add]

/-- The first summand is a part of the values. -/
theorem isGreenPart_lpInl : IsGreenPart (greenSum R R') R (lpInl H H') (fstL 2 ℝ H H') where
  comp_eq := rfl
  comp_inclusion f := by
    rw [compLpL_lpInl, compLpL_lpInl, ContinuousLinearEquiv.eq_symm_apply, lpProd_greenSum,
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl (map_zero R')
  comp_projection f := congrArg Prod.fst (lpProd_greenSum f)

/-- The second summand is a part of the values. -/
theorem isGreenPart_lpInr : IsGreenPart (greenSum R R') R' (lpInr H H') (sndL 2 ℝ H H') where
  comp_eq := rfl
  comp_inclusion f := by
    rw [compLpL_lpInr, compLpL_lpInr, ContinuousLinearEquiv.eq_symm_apply, lpProd_greenSum,
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (map_zero R) rfl
  comp_projection f := congrArg Prod.snd (lpProd_greenSum f)

/-- Parts of parts. -/
theorem IsGreenPart.trans (h : IsGreenPart R R₂ ι π) (h' : IsGreenPart R₂ R₃ ι' π') :
    IsGreenPart R R₃ (ι ∘L ι') (π' ∘L π) where
  comp_eq := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc π, h.comp_eq,
      ContinuousLinearMap.id_comp, h'.comp_eq]
  comp_inclusion f := by
    rw [← compLpL_compLpL, ← compLpL_compLpL, h.comp_inclusion, h'.comp_inclusion]
  comp_projection f := by
    rw [← compLpL_compLpL, ← compLpL_compLpL, h.comp_projection, h'.comp_projection]

theorem partMap_comp (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (ι' : H₃ →L[ℝ] H₂) (π' : H₂ →L[ℝ] H₃)
    (g : H₃ →L[ℝ] H₃) : partMap (ι ∘L ι') (π' ∘L π) g = partMap ι π (partMap ι' π' g) := by
  refine ContinuousLinearMap.ext fun x => congrArg (x + ι ·) ?_
  exact (add_sub_cancel_left _ _).symm

theorem partMap_lpInl (g : H →L[ℝ] H) : partMap (lpInl H H') (fstL 2 ℝ H H') g =
    termSum g (.id ℝ H') :=
  ContinuousLinearMap.ext fun _ => ofLp_injective 2 (Prod.ext (add_sub_cancel _ _) (add_zero _))

theorem partMap_lpInr (g : H' →L[ℝ] H') : partMap (lpInr H H') (sndL 2 ℝ H H') g =
    termSum (.id ℝ H) g :=
  ContinuousLinearMap.ext fun _ => ofLp_injective 2 (Prod.ext (add_zero _) (add_sub_cancel _ _))

theorem insertPart_apply (T : PathOperator H) (T₂ : PathOperator H₂) {p q : ℕ}
    (P : SquarePaths H₂ × (Fin p → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q → ℝ)) (x) :
    insertPart ι π T T₂ P x = (T x.1 + ι.compLpL 2 volume ((P (π.compLpL 2 volume x.1, x.2)).1 -
      T₂ (π.compLpL 2 volume x.1)), (P (π.compLpL 2 volume x.1, x.2)).2) := by
  refine Prod.ext rfl ?_
  change 0 + ((P (π.compLpL 2 volume x.1, x.2)).2 - 0) = (P (π.compLpL 2 volume x.1, x.2)).2
  rw [sub_zero, zero_add]

theorem insertPart_comp (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂) (ι' : H₃ →L[ℝ] H₂) (π' : H₂ →L[ℝ] H₃)
    (T : PathOperator H) (T₂ : PathOperator H₂) (T₃ : PathOperator H₃) {p q : ℕ}
    (P : SquarePaths H₃ × (Fin p → ℝ) →L[ℝ] SquarePaths H₃ × (Fin q → ℝ)) :
    insertPart (ι ∘L ι') (π' ∘L π) T T₃ P =
      insertPart ι π T T₂ (insertPart ι' π' T₂ T₃ P) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [insertPart_apply, ← compLpL_compLpL, add_sub_cancel_left]

/-- An operator beside one without further unknowns and equations. -/
theorem greenTogether_withoutBorder_right (T : PathOperator H) (T' : PathOperator H') {p q : ℕ}
    (P : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    greenTogether P (withoutBorder T') =
      insertPart (lpInl H H') (fstL 2 ℝ H H') (greenSum T T') T P := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (n : ℕ) (a : Fin n → ℝ) : append n 0 (a, 0) = a := Fin.append_right_nil a 0 rfl
  have h2 := together_apply (S₁ := P) (S₂ := withoutBorder T') (lpProd H H' volume x.1) x.2 0
  rw [h1] at h2
  rw [insertPart_apply]
  refine Prod.ext ?_ ?_
  · refine ((lpProd H H' volume).symm_apply_eq.2 ?_)
    refine (congrArg Prod.fst h2).trans ?_
    rw [map_add, lpProd_greenSum, compLpL_lpInl, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (add_sub_cancel _ _).symm (add_zero _).symm
  · refine (congrArg Prod.snd h2).trans ?_
    exact h1 _ _

/-- The number of an operator does not depend on the names of the further unknowns. -/
theorem BorderFunction.eq_of_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : BorderFunction E F) {m n m' n' : ℕ} (hm : m' = m)
    (hn : n' = n) {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    {S' : E × (Fin m' → ℝ) →L[ℝ] F × (Fin n' → ℝ)} (h : ∀ f a, S' (f, a ∘ Fin.cast hm) =
      ((S (f, a)).1, (S (f, a)).2 ∘ Fin.cast hn)) : σ S' = σ S := by
  subst hm hn
  exact congrArg (fun S => σ S) (ContinuousLinearMap.ext fun x => h x.1 x.2)

/-- An operator beside one without further unknowns and equations. -/
theorem BorderFunction.greenTogether_withoutBorder_left
    (σ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H'))))
    (T : PathOperator H) (T' : PathOperator H') {p q : ℕ}
    (P : SquarePaths H' × (Fin p → ℝ) →L[ℝ] SquarePaths H' × (Fin q → ℝ)) :
    σ (greenTogether (withoutBorder T) P) =
      σ (insertPart (lpInr H H') (sndL 2 ℝ H H') (greenSum T T') T' P) := by
  refine σ.eq_of_cast (zero_add p) (zero_add q) fun f a => ?_
  have h1 (n : ℕ) (a : Fin n → ℝ) : append 0 n (0, a) = a ∘ Fin.cast (zero_add n) :=
    Fin.append_left_nil 0 a rfl
  have h2 := together_apply (S₁ := withoutBorder T) (S₂ := P) (lpProd H H' volume f) 0 a
  rw [h1] at h2
  rw [insertPart_apply]
  refine Prod.ext ?_ ?_
  · refine ((lpProd H H' volume).symm_apply_eq.2 ?_)
    refine (congrArg Prod.fst h2).trans ?_
    rw [map_add, lpProd_greenSum, compLpL_lpInr, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
  · refine (congrArg Prod.snd h2).trans ?_
    exact h1 _ _

end FurtherProofs.InstantonKnot
