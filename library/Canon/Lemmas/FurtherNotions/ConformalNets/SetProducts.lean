/-
Tensor products of the nets, defects and sectors of finite sets.
-/
import Canon.ConformalNet.SectorTensor
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteSets

/-!
# Products of finite sets as tensor products

Finite sets give conformal nets, defects and sectors; their products give the tensor products.

## Main definitions

* `FurtherNotions.ConformalNets.setProduct`: functions on a product, as a tensor product of nets.
* `FurtherNotions.ConformalNets.setDefectProduct`: the same for defects.

## Main results

* `FurtherNotions.ConformalNets.isTensor_setSector`: the same for sectors.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor GroupVonNeumann EllTwo ConformalNet
open FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Values

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- An element corresponds to one of the first factor exactly when it has its values. -/
theorem productEquiv_symm_eq_left {z : (SubsetNet.alg (ι × κ)).Elements}
    {x : (SubsetNet.alg ι).Elements} : (productEquiv ι κ).symm z = leftFactor _ x ↔
      ∀ r : ι × κ, SubsetNet.value r z = SubsetNet.value r.1 x :=
  (productEquiv ι κ).symm_apply_eq.trans
    ⟨fun h r => by rw [h, value_leftFactor],
      fun h => isCoordinates_value.ext fun r => (h r).trans (value_leftFactor x r).symm⟩

/-- An element corresponds to one of the second factor exactly when it has its values. -/
theorem productEquiv_symm_eq_right {z : (SubsetNet.alg (ι × κ)).Elements}
    {y : (SubsetNet.alg κ).Elements} : (productEquiv ι κ).symm z = rightFactor _ y ↔
      ∀ r : ι × κ, SubsetNet.value r z = SubsetNet.value r.2 y :=
  (productEquiv ι κ).symm_apply_eq.trans
    ⟨fun h r => by rw [h, value_rightFactor],
      fun h => isCoordinates_value.ext fun r => (h r).trans (value_rightFactor y r).symm⟩

end Values

section Families

variable {W W' : Type} {M N : VonNeumannAlgCat.{0}}

/-- On `ℓ²(W × W')` a function of the first component acts on the first factor. -/
theorem splitting_symm_multiply_fst {χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)} {x : M.Elements}
    {ψ : W × W' → (N.Elements →⋆ₐ[ℂ] ℂ)} {z : N.Elements} (h : ∀ r, ψ r z = χ r.1 x)
    (v : GroupL2 (W × W')) : (splitting (Equiv.refl (W × W'))).symm (multiply ψ z v) =
      leftAmp (multiply χ x) ((splitting (Equiv.refl _)).symm v) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 (DFunLike.congr_fun (ext_delta (x := multiply ψ z)
    (y := (splitting (Equiv.refl _)).conjStarAlgEquiv (leftAmp (multiply χ x))) fun r => ?_) v)
  rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h,
    show (delta r : GroupL2 (W × W')) = _ from (pairing_delta (Equiv.refl _) r.1 r.2).symm,
    ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, leftAmp_tensorVector,
    multiply_delta, smul_tensorVector, map_smul]

/-- A function of the second component acts on the second factor. -/
theorem splitting_symm_multiply_snd {χ : W' → (M.Elements →⋆ₐ[ℂ] ℂ)} {y : M.Elements}
    {ψ : W × W' → (N.Elements →⋆ₐ[ℂ] ℂ)} {z : N.Elements} (h : ∀ r, ψ r z = χ r.2 y)
    (v : GroupL2 (W × W')) : (splitting (Equiv.refl (W × W'))).symm (multiply ψ z v) =
      rightAmp (multiply χ y) ((splitting (Equiv.refl _)).symm v) := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 (DFunLike.congr_fun (ext_delta (x := multiply ψ z)
    (y := (splitting (Equiv.refl _)).conjStarAlgEquiv (rightAmp (multiply χ y))) fun r => ?_) v)
  rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h,
    show (delta r : GroupL2 (W × W')) = _ from (pairing_delta (Equiv.refl _) r.1 r.2).symm,
    ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, rightAmp_tensorVector,
    multiply_delta, tensorVector_smul, map_smul]

end Families

variable {X X' Y Y' S S' T T' : Type} [DecidableEq X] [Finite X] [DecidableEq X'] [Finite X']
  [DecidableEq Y] [Finite Y] [DecidableEq Y'] [Finite Y'] [DecidableEq S] [Finite S]
  [DecidableEq S'] [Finite S'] [DecidableEq T] [Finite T] [DecidableEq T'] [Finite T']

/-- Functions on a product of finite sets are a tensor product of nets. -/
def setProduct (X X' : Type) [DecidableEq X] [Finite X] [DecidableEq X'] [Finite X'] :
    Net.TensorProduct (setNet X).net (setNet X').net (setNet (X × X')).net where
  iso _ := .ofEquiv (productEquiv X X').symm
  bijective _ := (productEquiv X X').symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h

/-- Functions on a product of finite sets, over products, are a tensor product of defects. -/
def setDefectProduct (w : S → X) (k : S → Y) (w' : S' → X') (k' : S' → Y') :
    BicolouredNet.TensorProduct (setProduct X X') (setProduct Y Y') (setDefect w k).net
      (setDefect w' k').net (setDefect (Prod.map w w') (Prod.map k k')).net where
  iso _ := .ofEquiv (productEquiv S S').symm
  bijective _ := (productEquiv S S').symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h
  white_left {K _} _ z x h := productEquiv_symm_eq_left.2 fun r => (value_restrict _ K z r).trans
    ((productEquiv_symm_eq_left.1 h (w r.1, w' r.2)).trans
      (value_restrict (fun s => constantPoint (w s)) K x r.1).symm)
  white_right {K _} _ z y h := productEquiv_symm_eq_right.2 fun r => (value_restrict _ K z r).trans
    ((productEquiv_symm_eq_right.1 h (w r.1, w' r.2)).trans
      (value_restrict (fun s => constantPoint (w' s)) K y r.2).symm)
  black_left {K _} _ z x h := productEquiv_symm_eq_left.2 fun r => (value_restrict _ K z r).trans
    ((productEquiv_symm_eq_left.1 h (k r.1, k' r.2)).trans
      (value_restrict (fun s => constantPoint (k s)) K x r.1).symm)
  black_right {K _} _ z y h := productEquiv_symm_eq_right.2 fun r => (value_restrict _ K z r).trans
    ((productEquiv_symm_eq_right.1 h (k r.1, k' r.2)).trans
      (value_restrict (fun s => constantPoint (k' s)) K y r.2).symm)

/-- Functions on a product of finite sets, over products, are a tensor product of sectors. -/
theorem isTensor_setSector {W W' : Type} [Finite W] [Finite W'] {w : S → X} {k : S → Y}
    {v : T → X} {l : T → Y} {w' : S' → X'} {k' : S' → Y'} {v' : T' → X'} {l' : T' → Y'} {p : W → S}
    {q : W → T} {p' : W' → S'} {q' : W' → T'} (hw : ∀ i, w (p i) = v (q i))
    (hk : ∀ i, k (p i) = l (q i)) (hw' : ∀ i, w' (p' i) = v' (q' i))
    (hk' : ∀ i, k' (p' i) = l' (q' i)) :
    Sector.IsTensor (setDefectProduct w k w' k') (setDefectProduct v l v' l')
      (setSector p q hw hk).sector (setSector p' q' hw' hk').sector
      (setSector (w := Prod.map w w') (k := Prod.map k k') (w' := Prod.map v v')
        (k' := Prod.map l l') (Prod.map p p') (Prod.map q q')
        (fun r => Prod.ext (hw r.1) (hw' r.2)) fun r => Prod.ext (hk r.1) (hk' r.2)).sector
      (splitting (Equiv.refl (W × W'))).symm :=
  ⟨fun _ _ _ a =>
      ⟨fun _ h => splitting_symm_multiply_fst (fun r => productEquiv_symm_eq_left.1 h
          (w (p r.1), w' (p' r.2))) a,
        fun _ h => splitting_symm_multiply_snd (fun r => productEquiv_symm_eq_right.1 h
          (w (p r.1), w' (p' r.2))) a⟩,
    fun _ _ _ a =>
      ⟨fun _ h => splitting_symm_multiply_fst (fun r => productEquiv_symm_eq_left.1 h
          (k (p r.1), k' (p' r.2))) a,
        fun _ h => splitting_symm_multiply_snd (fun r => productEquiv_symm_eq_right.1 h
          (k (p r.1), k' (p' r.2))) a⟩,
    fun _ _ _ a =>
      ⟨fun _ h => splitting_symm_multiply_fst (fun r => productEquiv_symm_eq_left.1 h
          (p r.1, p' r.2)) a,
        fun _ h => splitting_symm_multiply_snd (fun r => productEquiv_symm_eq_right.1 h
          (p r.1, p' r.2)) a⟩,
    fun _ _ _ a =>
      ⟨fun _ h => splitting_symm_multiply_fst (fun r => productEquiv_symm_eq_left.1 h
          (q r.1, q' r.2)) a,
        fun _ h => splitting_symm_multiply_snd (fun r => productEquiv_symm_eq_right.1 h
          (q r.1, q' r.2)) a⟩⟩

end FurtherNotions.ConformalNets
