/-
Complex signs of direct sums of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Complex signs of direct sums

Complex structures of the values of two operators over a line give one for the values of their
direct sum.  The complex sign of a direct sum is the product of the complex signs.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexFor.sum`: the direct sum of two complex structures.
* `FurtherProofs.InstantonKnot.complexSigns_greenTogether`: **the complex signs of direct sums.**
-/

open ContinuousLinearMap MeasureTheory Set
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Coordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {p q : ℕ}
  {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- Complex linear operators with further unknowns and equations. -/
theorem isAlmostComplex_corner (h : S ∘L J.prodMap (pairI p) = J'.prodMap (pairI q) ∘L S) :
    IsAlmostComplex J J' (corner S) := by
  have h1 : corner S ∘L J = J' ∘L corner S := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 := congrArg Prod.fst (DFunLike.congr_fun h (x, 0))
    change (S (J x, pairI p 0)).1 = J' (S (x, 0)).1 at h1
    rwa [map_zero] at h1
  rw [IsAlmostComplex, h1, sub_self]
  exact zero_mem _

/-- The complex sign of an operator in other coordinates. -/
private theorem complexSigns_carried_apply {G K : Type*} [CompleteSpace E] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K] (A : E ≃L[ℝ] G) (B : F ≃L[ℝ] K) (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hS : S.IsInvertible) (h : IsAlmostComplex J J' (corner S)) :
    complexSigns (A.toContinuousLinearMap ∘L J ∘L A.symm.toContinuousLinearMap)
      (B.toContinuousLinearMap ∘L J' ∘L B.symm.toContinuousLinearMap) (carried A B S) =
        complexSigns J J' S := by
  have h1 := complexSigns_carried A B hJ hJ' (𝒟 := {corner (carried A B S)}) (fun T hT => by
    have h2 := (corner_carried (a := A.symm) (b := B.symm) (carried A B S)).symm
    rw [carried_symm_carried] at h2
    rw [mem_singleton_iff.1 hT]
    exact h2 ▸ h) (carried A B S) (mem_singleton _) (isInvertible_carried hS)
  rw [one_mul] at h1
  exact h1.trans (congrArg (complexSigns J J' ·) (carried_symm_carried S))

end Coordinates

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R : PathOperator H} {R₂ : PathOperator H₂} {J C : H →L[ℝ] H}
  {I C₂ : H₂ →L[ℝ] H₂}

/-- The direct sum of two complex structures. -/
theorem IsComplexFor.sum (hJ : IsComplexFor R J C) (hI : IsComplexFor R₂ I C₂) :
    IsComplexFor (greenSum R R₂) (termSum J I) (termSum C C₂) where
  comp_self := ContinuousLinearMap.ext fun x => (WithLp.equiv 2 (H × H₂)).injective
    (Prod.ext (DFunLike.congr_fun hJ.comp_self x.fst) (DFunLike.congr_fun hI.comp_self x.snd))
  comp_comm := ContinuousLinearMap.ext fun x => (WithLp.equiv 2 (H × H₂)).injective
    (Prod.ext (DFunLike.congr_fun hJ.comp_comm x.fst) (DFunLike.congr_fun hI.comp_comm x.snd))
  comm f := (lpProd H H₂ volume).injective <| by
    rw [map_sub, lpProd_compLpL_termSum, lpProd_greenSum, lpProd_greenSum, lpProd_compLpL_termSum,
      lpProd_greenSum, lpProd_compLpL_termSum, lpProd_greenSum]
    exact Prod.ext (hJ.comm _) (hI.comm _)

theorem conjugateTerm_termSum (J C β : H →L[ℝ] H) (I C₂ b : H₂ →L[ℝ] H₂) :
    conjugateTerm (termSum J I) (termSum C C₂) (termSum β b) =
      termSum (conjugateTerm J C β) (conjugateTerm I C₂ b) := rfl

private theorem lpProd_onUnknowns (f : SquarePaths (WithLp 2 (H × H₂))) :
    lpProd H H₂ volume (onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂) f) =
      (onUnknowns R J C).prodMap (onUnknowns R₂ I C₂) (lpProd H H₂ volume f) := by
  have h1 := lpProd_compLpL_termSum C C₂ (greenSum R R₂ f)
  rw [lpProd_greenSum] at h1
  exact (map_add (lpProd H H₂ volume) ((termSum J I).compLpL 2 volume f) _).trans
    (congrArg₂ (· + ·) (lpProd_compLpL_termSum J I f) h1)

/-- Static operators with complex linear terms are complex linear. -/
theorem IsComplexFor.withoutBorder_comp {β : H →L[ℝ] H} (hJ : IsComplexFor R J C)
    (hβ : conjugateTerm J C β = β) : withoutBorder (greenOperator R (.const ℝ β)) ∘L
      (onUnknowns R J C).prodMap (pairI 0) = (J.compLpL 2 volume).prodMap (pairI 0) ∘L
        withoutBorder (greenOperator R (.const ℝ β)) := by
  refine ContinuousLinearMap.ext fun f => Prod.ext (neg_injective ?_) (Subsingleton.elim _ _)
  have h1 := congrArg (J.compLpL 2 volume) (DFunLike.congr_fun (hJ.comp_greenOperator_comp
    (b := .const ℝ β) (b' := .const ℝ β) fun _ => hβ.symm) f.1)
  change J.compLpL 2 volume (J.compLpL 2 volume _) = J.compLpL 2 volume (-_) at h1
  rw [hJ.apply_apply, map_neg] at h1
  exact h1

variable [CompleteSpace H] [CompleteSpace H₂] {p q p' q' : ℕ}
  {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
  {T : SquarePaths H₂ × (Fin p' → ℝ) →L[ℝ] SquarePaths H₂ × (Fin q' → ℝ)}
  (hJ : IsComplexFor R J C) (hI : IsComplexFor R₂ I C₂) (hS : S.IsInvertible) (hT : T.IsInvertible)
include hJ hI hS hT

/-- **The complex signs of direct sums.** -/
theorem complexSigns_greenTogether
    (h : IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) (corner S))
    (h' : IsAlmostComplex (onUnknowns R₂ I C₂) (I.compLpL 2 volume) (corner T)) :
    complexSigns (onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂))
      ((termSum J I).compLpL 2 volume) (greenTogether S T) =
        complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S *
          complexSigns (onUnknowns R₂ I C₂) (I.compLpL 2 volume) T := by
  have h1 : onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂) =
      (lpProd H H₂ volume).symm.toContinuousLinearMap ∘L
        (onUnknowns R J C).prodMap (onUnknowns R₂ I C₂) ∘L
          (lpProd H H₂ volume).symm.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f => (lpProd H H₂ volume).eq_symm_apply.2 (lpProd_onUnknowns f)
  have h2 : (termSum J I).compLpL 2 volume = (lpProd H H₂ volume).symm.toContinuousLinearMap ∘L
      (J.compLpL 2 volume).prodMap (I.compLpL 2 volume) ∘L
        (lpProd H H₂ volume).symm.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f =>
      (lpProd H H₂ volume).eq_symm_apply.2 (lpProd_compLpL_termSum J I f)
  have h3 : onUnknowns R J C ∘L onUnknowns R J C = -.id ℝ _ :=
    ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns
  have h4 : J.compLpL 2 volume ∘L J.compLpL 2 volume = -.id ℝ (SquarePaths H) :=
    ContinuousLinearMap.ext hJ.apply_apply
  have h5 : onUnknowns R₂ I C₂ ∘L onUnknowns R₂ I C₂ = -.id ℝ _ :=
    ContinuousLinearMap.ext hI.onUnknowns_onUnknowns
  have h6 : I.compLpL 2 volume ∘L I.compLpL 2 volume = -.id ℝ (SquarePaths H₂) :=
    ContinuousLinearMap.ext hI.apply_apply
  have h7 : IsAlmostComplex ((onUnknowns R J C).prodMap (onUnknowns R₂ I C₂))
      ((J.compLpL 2 volume).prodMap (I.compLpL 2 volume))
      (corner (E := SquarePaths H × SquarePaths H₂) (F := SquarePaths H × SquarePaths H₂)
        (together S T)) := by
    rw [corner_together]
    exact h.prodMap h'
  rw [h1, h2]
  exact (complexSigns_carried_apply _ _ (prodMap_comp_self h3 h5) (prodMap_comp_self h4 h6)
    (isInvertible_together hS hT) h7).trans (complexSign_padded_together h3 h4 h5 h6 hS hT h h')

/-- Direct sums of complex linear operators have the complex sign one. -/
theorem complexSigns_greenTogether_eq_one (hp : Even p) (hq : Even q) (hp' : Even p')
    (hq' : Even q')
    (h : S ∘L (onUnknowns R J C).prodMap (pairI p) = (J.compLpL 2 volume).prodMap (pairI q) ∘L S)
    (h' : T ∘L (onUnknowns R₂ I C₂).prodMap (pairI p') =
      (I.compLpL 2 volume).prodMap (pairI q') ∘L T) :
    complexSigns (onUnknowns (greenSum R R₂) (termSum J I) (termSum C C₂))
      ((termSum J I).compLpL 2 volume) (greenTogether S T) = 1 := by
  rw [complexSigns_greenTogether hJ hI hS hT (isAlmostComplex_corner h) (isAlmostComplex_corner h'),
    complexSigns_eq_one (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) hp hq h hS,
    complexSigns_eq_one (ContinuousLinearMap.ext hI.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hI.apply_apply) hp' hq' h' hT]
  rfl

end FurtherProofs.InstantonKnot
