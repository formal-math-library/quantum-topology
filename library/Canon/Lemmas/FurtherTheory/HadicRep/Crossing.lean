/-
The crossings of weight representations in the category of all representations.
-/
import Canon.Lemmas.CoendAlgebra.LevelBraiding
import Canon.Lemmas.FurtherTheory.HadicRep.Braiding
import Canon.Lemmas.FurtherTheory.HadicRep.Dual

/-!
# Crossings of weight representations

The representations of the h-adic quantum group are a braided category by the braiding of the weight
representations of finite rank. The braids of the coend algebra and the crossings of pairs of
strands have the same underlying linear maps for weight representations in both categories.

## Main results

* `FurtherTheory.HadicRep.coendBraid_ofRep`, `FurtherTheory.HadicRep.pairCrossing_ofRep`
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherTheory.HadicRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] (X X' Y Y' : HadicWeightRep Λ B α)

omit [BraidedCategory (HadicWeightRep Λ B α)] in
variable {X Y} in
theorem map_id_id (z : X.M ⊗[ℂ⟦X⟧] Y.M) : TensorProduct.map LinearMap.id LinearMap.id z = z :=
  LinearMap.congr_fun TensorProduct.map_id z

/-- The underlying linear map of a morphism on a tensor product of weight representations. -/
abbrev homMap {X Y X' Y' : HadicWeightRep Λ B α} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    X.M ⊗[ℂ⟦X⟧] Y.M →ₗ[ℂ⟦X⟧] X'.M ⊗[ℂ⟦X⟧] Y'.M :=
  f.hom

/-- The braiding of two weight representations is theirs. -/
theorem swap_ofRep : swap (ofRep X) (ofRep Y) = homMap (β_ X Y).hom :=
  LinearMap.ext fun z => (congrArg (swap (ofRep X) (ofRep Y)) (map_id_id z).symm).trans
    ((swap_map (M := ofRep X) (N := ofRep Y) (u := LinearMap.id) (v := LinearMap.id)
      (fun _ => rfl) (fun _ => rfl) z).trans (map_id_id _))

theorem unswap_ofRep : unswap (ofRep X) (ofRep Y) = homMap (β_ X Y).inv := by
  refine LinearMap.ext fun z => ?_
  have h := unswap_map (M := ofRep X) (N := ofRep Y) (U := X) (V := Y) (u := LinearMap.id)
    (v := LinearMap.id) (fun _ => rfl) (fun _ => rfl) z
  exact (congrArg (unswap (ofRep X) (ofRep Y)) (map_id_id (X := Y) (Y := X) z).symm).trans
    (h.trans (map_id_id (X := X) (Y := Y) _))

theorem swap_ofRep_tensor : swap (ofRep X ⊗ ofRep X') (ofRep Y) = homMap (β_ (X ⊗ X') Y).hom := by
  refine LinearMap.ext fun z => ?_
  have hu : IsEquivariant (ofRep X ⊗ ofRep X').op (X ⊗ X') LinearMap.id := fun g => by
    have h := tensorOp_ofRep X X' g 0 1
    rw [generatorMatrix_zero_one] at h
    exact h.symm
  have h := swap_map (M := ofRep X ⊗ ofRep X') (N := ofRep Y) (U := X ⊗ X') (V := Y) hu
    (v := LinearMap.id) (fun _ => rfl) z
  exact (congrArg (swap (ofRep X ⊗ ofRep X') (ofRep Y))
    (map_id_id (X := X ⊗ X') (Y := Y) z).symm).trans
      (h.trans (map_id_id (X := Y) (Y := X ⊗ X') _))

/-- The crossing of two strands at given levels. -/
theorem levelBraiding_ofRep {L : Type*} [LinearOrder L] (p q : L) :
    (levelBraiding p q (ofRep X) (ofRep Y)).hom.hom = homMap (levelBraiding p q X Y).hom := by
  unfold levelBraiding
  split_ifs
  · exact swap_ofRep X Y
  · exact unswap_ofRep Y X

/-- The braid of the coend algebra as a linear map, from the crossing in it. -/
def braidMap (b : (X.M ⊗[ℂ⟦X⟧] X'.M) ⊗[ℂ⟦X⟧] Y.M →ₗ[ℂ⟦X⟧] Y.M ⊗[ℂ⟦X⟧] (X.M ⊗[ℂ⟦X⟧] X'.M)) :
    (X.M ⊗[ℂ⟦X⟧] X'.M) ⊗[ℂ⟦X⟧] (Y.M ⊗[ℂ⟦X⟧] Y'.M) →ₗ[ℂ⟦X⟧]
      (Y.M ⊗[ℂ⟦X⟧] X.M) ⊗[ℂ⟦X⟧] (X'.M ⊗[ℂ⟦X⟧] Y'.M) :=
  ((((TensorProduct.assoc ℂ⟦X⟧ Y.M X.M (X'.M ⊗[ℂ⟦X⟧] Y'.M)).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.assoc ℂ⟦X⟧ X.M X'.M Y'.M).toLinearMap) ∘ₗ
      (TensorProduct.assoc ℂ⟦X⟧ Y.M (X.M ⊗[ℂ⟦X⟧] X'.M) Y'.M).toLinearMap) ∘ₗ
        TensorProduct.map b LinearMap.id) ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ (X.M ⊗[ℂ⟦X⟧] X'.M) Y.M Y'.M).symm.toLinearMap

theorem coendBraid_ofRep : (coendBraid (ofRep X) (ofRep X') (ofRep Y) (ofRep Y')).hom =
    homMap (coendBraid X X' Y Y') := by
  have h₁ : (coendBraid (ofRep X) (ofRep X') (ofRep Y) (ofRep Y')).hom =
    braidMap X X' Y Y' (swap (ofRep X ⊗ ofRep X') (ofRep Y)) := rfl
  have h₂ : (coendBraid X X' Y Y').hom = braidMap X X' Y Y' (β_ (X ⊗ X') Y).hom.hom := rfl
  exact h₁.trans ((congrArg (braidMap X X' Y Y') (swap_ofRep_tensor X X' Y)).trans h₂.symm)

section Crossings

variable {R : Type*} [CommSemiring R] {M M' N N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The crossing of a tensor product on the left, as a linear map. -/
def crossLeftMap (f : M ⊗[R] N →ₗ[R] N ⊗[R] M) (f' : M' ⊗[R] N →ₗ[R] N ⊗[R] M') :
    (M ⊗[R] M') ⊗[R] N →ₗ[R] N ⊗[R] (M ⊗[R] M') :=
  ((((TensorProduct.assoc R N M M').toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) ∘ₗ
    (TensorProduct.assoc R M N M').symm.toLinearMap) ∘ₗ TensorProduct.map LinearMap.id f') ∘ₗ
      (TensorProduct.assoc R M M' N).toLinearMap

/-- The crossing of a tensor product on the right, as a linear map. -/
def crossRightMap (g : M ⊗[R] N →ₗ[R] N ⊗[R] M) (g' : M ⊗[R] N' →ₗ[R] N' ⊗[R] M) :
    M ⊗[R] (N ⊗[R] N') →ₗ[R] (N ⊗[R] N') ⊗[R] M :=
  ((((TensorProduct.assoc R N N' M).symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id g') ∘ₗ
    (TensorProduct.assoc R N M N').toLinearMap) ∘ₗ TensorProduct.map g LinearMap.id) ∘ₗ
      (TensorProduct.assoc R M N N').symm.toLinearMap

end Crossings

theorem pairCrossing_ofRep {L : Type*} [LinearOrder L] (p q : L × L) :
    (pairCrossing p q (ofRep X) (ofRep X') (ofRep Y) (ofRep Y')).hom.hom =
      homMap (pairCrossing p q X X' Y Y').hom := by
  let b (k l : L) (U V : HadicWeightRep Λ B α) : U.M ⊗[ℂ⟦X⟧] V.M →ₗ[ℂ⟦X⟧] V.M ⊗[ℂ⟦X⟧] U.M :=
    (levelBraiding k l U V).hom.hom
  let b' (k l : L) (U V : HadicWeightRep Λ B α) : U.M ⊗[ℂ⟦X⟧] V.M →ₗ[ℂ⟦X⟧] V.M ⊗[ℂ⟦X⟧] U.M :=
    (levelBraiding k l (ofRep U) (ofRep V)).hom.hom
  have e : b' = b := by
    funext k l U V
    exact levelBraiding_ofRep U V k l
  have h₁ : (pairCrossing p q (ofRep X) (ofRep X') (ofRep Y) (ofRep Y')).hom.hom =
    crossLeftMap (crossRightMap (b' p.1 q.1 X Y) (b' p.1 q.2 X Y'))
      (crossRightMap (b' p.2 q.1 X' Y) (b' p.2 q.2 X' Y')) := rfl
  have h₂ : (pairCrossing p q X X' Y Y').hom.hom =
    crossLeftMap (crossRightMap (b p.1 q.1 X Y) (b p.1 q.2 X Y'))
      (crossRightMap (b p.2 q.1 X' Y) (b p.2 q.2 X' Y')) := rfl
  rw [e] at h₁
  exact h₁.trans h₂.symm

end FurtherTheory.HadicRep
