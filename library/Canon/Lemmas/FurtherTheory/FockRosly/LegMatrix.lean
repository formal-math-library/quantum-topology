/-
The generators of the h-adic quantum group on the legs of two entries, and crossings of legs.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.GeneratorMatrix
import Canon.Lemmas.FurtherTheory.FockRosly.MergedProduct

/-!
# Generators on the legs of a pair of entries

The entries of a holonomy have two legs, one at each end of the edge, and a product of two entries
has four. A crossing of a leg of the second entry over a leg of the first carries the matrices of
a generator on the two legs past each other, and commutes with those on the other legs.

## Main definitions

* `FurtherTheory.legMatrix U W g`: the matrices of a generator on the two legs of an entry.
* `FurtherTheory.crossLegs`: the crossing of two legs of a pair of entries.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The matrix of a generator on one leg of a pair of weight representations: on the first for
`true` and on the second for `false`. -/
def legMatrix (U W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    Bool → Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] W.M))
  | true => (Module.End.rTensorAlgHom ℂ⟦X⟧ U.M W.M).mapMatrix (generatorMatrix U g)
  | false => (Module.End.lTensorAlgHom ℂ⟦X⟧ W.M U.M).mapMatrix (generatorMatrix W g)

/-- The crossing of a leg of a second pair over a leg of a first pair, by operators `k X Y` that
cross `X` over `Y`. -/
def crossLegs (k : ∀ X Y : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M))
    (U W U' W' : HadicWeightRep Λ B α) :
    Bool → Bool → Module.End ℂ⟦X⟧ ((U.M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] (U'.M ⊗[ℂ⟦X⟧] W'.M))
  | true, true => onLeft (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ U.M W.M U'.M W'.M) (k U' U)
  | false, false => onRight (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ U.M W.M U'.M W'.M) (k W' W)
  | true, false => onLeft (TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] W.M))
      (TensorProduct.comm ℂ⟦X⟧ U'.M W'.M) ≪≫ₗ
        TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ U.M W.M W'.M U'.M) (k W' U)
  | false, true => onLeft (TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ U.M W.M)
      (LinearEquiv.refl ℂ⟦X⟧ (U'.M ⊗[ℂ⟦X⟧] W'.M)) ≪≫ₗ
        TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ W.M U.M U'.M W'.M) (k U' W)

/-- The matrix of a generator on a leg of the first of two pairs. -/
def firstLeg (U W U' W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (a : Bool) :
    Matrix (Fin 2) (Fin 2)
      (Module.End ℂ⟦X⟧ ((U.M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] (U'.M ⊗[ℂ⟦X⟧] W'.M))) :=
  (Module.End.rTensorAlgHom ℂ⟦X⟧ _ _).mapMatrix (legMatrix U W g a)

/-- The matrix of a generator on a leg of the second of two pairs. -/
def secondLeg (U W U' W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (b : Bool) :
    Matrix (Fin 2) (Fin 2)
      (Module.End ℂ⟦X⟧ ((U.M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] (U'.M ⊗[ℂ⟦X⟧] W'.M))) :=
  (Module.End.lTensorAlgHom ℂ⟦X⟧ _ _).mapMatrix (legMatrix U' W' g b)

variable {k : ∀ X Y : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M)}
  {U W U' W' : HadicWeightRep Λ B α} {g : 𝔥 ⊕ ι ⊕ ι}

/-- Operators that cross the legs of a pair cross them in any product that has these legs. -/
theorem intertwines_map_legs {T : Type*} [AddCommGroup T] [Module ℂ⟦X⟧ T]
    {Y X : HadicWeightRep Λ B α} {c : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M)}
    (hc : Intertwines c (legMatrix Y X g false * legMatrix Y X g true)
      (legMatrix Y X g true * legMatrix Y X g false))
    (l : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ T)
    {A A' : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ T)}
    (hA : ∀ i j, l (legMatrix Y X g true i j) = A i j)
    (hA' : ∀ i j, l (legMatrix Y X g false i j) = A' i j) :
    Intertwines (l c) (A' * A) (A * A') := by
  obtain rfl : l.mapMatrix (legMatrix Y X g true) = A := Matrix.ext hA
  obtain rfl : l.mapMatrix (legMatrix Y X g false) = A' := Matrix.ext hA'
  rw [← map_mul, ← map_mul]
  exact hc.map l

/-- The crossing of two legs exchanges the matrices of a generator on them. -/
theorem scalar_crossLegs_mul (hk : ∀ X Y, Intertwines (k X Y)
      (legMatrix Y X g false * legMatrix Y X g true) (legMatrix Y X g true * legMatrix Y X g false))
    (a b : Bool) :
    Matrix.scalar (Fin 2) (crossLegs k U W U' W' a b) *
        (secondLeg U W U' W' g b * firstLeg U W U' W' g a) =
      firstLeg U W U' W' g a * secondLeg U W U' W' g b *
        Matrix.scalar (Fin 2) (crossLegs k U W U' W' a b) := by
  refine Intertwines.iff_scalar_mul.1 ?_
  cases a <;> cases b <;> refine intertwines_map_legs (hk _ _) _ ?_ ?_ <;>
    exact fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

/-- A crossing commutes with a generator on the leg of the first entry that is not crossed. -/
theorem commute_scalar_crossLegs_firstLeg {a a' : Bool} (h : a' ≠ a) (b : Bool) :
    Commute (Matrix.scalar (Fin 2) (crossLegs k U W U' W' a b)) (firstLeg U W U' W' g a') := by
  cases a <;> cases a' <;> cases b <;> first | exact absurd rfl h | skip
  · exact commute_scalar_onRight _ _ (legMatrix U U' g true)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix U W' g true)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix W U' g true)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix W W' g true)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

/-- A crossing commutes with a generator on the leg of the second entry that does not cross. -/
theorem commute_scalar_crossLegs_secondLeg (a : Bool) {b b' : Bool} (h : b' ≠ b) :
    Commute (Matrix.scalar (Fin 2) (crossLegs k U W U' W' a b)) (secondLeg U W U' W' g b') := by
  cases a <;> cases b <;> cases b' <;> first | exact absurd rfl h | skip
  · exact commute_scalar_onRight _ _ (legMatrix U U' g false)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix U W' g false)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix W U' g false)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl
  · exact commute_scalar_onLeft _ _ (legMatrix W W' g false)
      fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

/-- The product of the matrices on the two legs is the matrix on the tensor product. -/
theorem legMatrix_true_mul_false (U W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    legMatrix U W g true * legMatrix U W g false = generatorMatrix (U ⊗ W) g :=
  Matrix.ext fun i j => TensorProduct.ext' fun v w => by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    exact (generatorMatrix_tensorObj U W g i j v w).symm

theorem intertwines_comm (X Y : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    Intertwines (TensorProduct.comm ℂ⟦X⟧ Y.M X.M).toLinearMap
      (legMatrix Y X g false * legMatrix Y X g true) (generatorMatrix (X ⊗ Y) g) :=
  fun i j => TensorProduct.ext' fun v w => by
    rw [Matrix.mul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact (generatorMatrix_tensorObj X Y g i j w v).symm

/-- A morphism from `X ⊗ Y` to `Y ⊗ X` carries the legs past each other. -/
theorem intertwines_crossing {X Y : HadicWeightRep Λ B α} (f : X ⊗ Y ⟶ Y ⊗ X) (g : 𝔥 ⊕ ι ⊕ ι) :
    Intertwines (f.hom ∘ₗ (TensorProduct.comm ℂ⟦X⟧ Y.M X.M).toLinearMap)
      (legMatrix Y X g false * legMatrix Y X g true)
      (legMatrix Y X g true * legMatrix Y X g false) := by
  rw [legMatrix_true_mul_false]
  exact (intertwines_hom f g).comp (intertwines_comm X Y g)

/-- Maps of the two factors of a pair carry the matrices on its legs to each other. -/
theorem intertwines_map_legMatrix {θ : U.M →ₗ[ℂ⟦X⟧] U'.M} {θ' : W.M →ₗ[ℂ⟦X⟧] W'.M}
    (h : Intertwines θ (generatorMatrix U g) (generatorMatrix U' g))
    (h' : Intertwines θ' (generatorMatrix W g) (generatorMatrix W' g)) (a : Bool) :
    Intertwines (TensorProduct.map θ θ') (legMatrix U W g a) (legMatrix U' W' g a) := fun i j => by
  refine TensorProduct.ext' fun u w => ?_
  cases a
  · exact congrArg (θ u ⊗ₜ[ℂ⟦X⟧] ·) (LinearMap.congr_fun (h' i j) w)
  · exact congrArg (· ⊗ₜ[ℂ⟦X⟧] θ' w) (LinearMap.congr_fun (h i j) u)

theorem intertwines_rTensor_legMatrix {U U' : HadicWeightRep Λ B α} (f : U ⟶ U')
    (W : HadicWeightRep Λ B α) (A : List Bool) :
    Intertwines (TensorProduct.map f.hom (LinearMap.id : W.M →ₗ[ℂ⟦X⟧] W.M))
      (A.map (legMatrix U W g)).prod (A.map (legMatrix U' W g)).prod :=
  Intertwines.prod (intertwines_map_legMatrix (intertwines_hom f g) (Intertwines.id _)) A

theorem intertwines_lTensor_legMatrix (U : HadicWeightRep Λ B α) {W W' : HadicWeightRep Λ B α}
    (f : W ⟶ W') (A : List Bool) :
    Intertwines (TensorProduct.map (LinearMap.id : U.M →ₗ[ℂ⟦X⟧] U.M) f.hom)
      (A.map (legMatrix U W g)).prod (A.map (legMatrix U W' g)).prod :=
  Intertwines.prod (intertwines_map_legMatrix (Intertwines.id _) (intertwines_hom f g)) A

theorem legMatrix_trivial (g : 𝔥 ⊕ ι ⊕ ι) (a : Bool) :
    legMatrix (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)) (HadicWeightRep.trivial Λ B α) g
      a = 1 := by
  cases a
  · rw [legMatrix, generatorMatrix_trivial, map_one]
  · rw [legMatrix, generatorMatrix_dual_trivial, map_one]

/-- The exchange of two pairs carries the legs of the first to those of the second. -/
theorem intertwines_comm_firstLeg (U W U' W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (a : Bool) :
    Intertwines (TensorProduct.comm ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] W.M) (U'.M ⊗[ℂ⟦X⟧] W'.M)).toLinearMap
      (firstLeg U W U' W' g a) (secondLeg U' W' U W g a) := by
  cases a <;> exact fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

/-- The exchange of two pairs carries the legs of the second to those of the first. -/
theorem intertwines_comm_secondLeg (U W U' W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (a : Bool) :
    Intertwines (TensorProduct.comm ℂ⟦X⟧ (U.M ⊗[ℂ⟦X⟧] W.M) (U'.M ⊗[ℂ⟦X⟧] W'.M)).toLinearMap
      (secondLeg U W U' W' g a) (firstLeg U' W' U W g a) := by
  cases a <;> exact fun _ _ => TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

/-- The pair of a form and a vector on a tensor product that is made from two such pairs. -/
def pairEntries (W W' : HadicWeightRep Λ B α) :
    ((HadicWeightRep.dual W).M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧]
      ((HadicWeightRep.dual W').M ⊗[ℂ⟦X⟧] W'.M) →ₗ[ℂ⟦X⟧]
      (HadicWeightRep.dual (W ⊗ W')).M ⊗[ℂ⟦X⟧] (W ⊗ W').M :=
  TensorProduct.map (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M
      (Module.Dual ℂ⟦X⟧ W'.M) W'.M).toLinearMap

/-- The legs of a pair made from two pairs: the vectors in their order, the forms in the opposite
order. -/
theorem intertwines_pairEntries (W W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (a : Bool) :
    Intertwines (pairEntries W W')
      (if a then secondLeg (HadicWeightRep.dual W) W (HadicWeightRep.dual W') W' g a *
          firstLeg (HadicWeightRep.dual W) W (HadicWeightRep.dual W') W' g a
        else firstLeg (HadicWeightRep.dual W) W (HadicWeightRep.dual W') W' g a *
          secondLeg (HadicWeightRep.dual W) W (HadicWeightRep.dual W') W' g a)
      (legMatrix (HadicWeightRep.dual (W ⊗ W')) (W ⊗ W') g a) := fun i j => by
  refine TensorProduct.ext_fourfold' fun φ v ψ w => ?_
  cases a
  · rw [if_neg Bool.false_ne_true, Matrix.mul_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      map_sum, Fin.sum_univ_two]
    have h := generatorMatrix_tensorObj W W' g i j v w
    rw [Fin.sum_univ_two] at h
    refine Eq.trans ?_ (congrArg (fun z : (W ⊗ W').M =>
      (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) : (HadicWeightRep.dual (W ⊗ W')).M)
        ⊗ₜ[ℂ⟦X⟧] z) h.symm)
    exact (TensorProduct.tmul_add (R := ℂ⟦X⟧) (M := (HadicWeightRep.dual (W ⊗ W')).M)
      (N := (W ⊗ W').M) _ _ _).symm
  · rw [if_pos rfl, Matrix.mul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      Fin.sum_univ_two]
    have h := generatorMatrix_dual_tensorObj W W' g i j φ ψ
    rw [Fin.sum_univ_two] at h
    refine Eq.trans ?_ (congrArg (fun z : (HadicWeightRep.dual (W ⊗ W')).M =>
      z ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w : (W ⊗ W').M)) h.symm)
    exact (TensorProduct.add_tmul (R := ℂ⟦X⟧) (M := (HadicWeightRep.dual (W ⊗ W')).M)
      (N := (W ⊗ W').M) _ _ _).symm

/-- A map that carries the factors of two lists to each other does so for the merged products. -/
theorem Intertwines.merge {R Z Z' α β : Type*} [CommRing R] [AddCommGroup Z] [Module R Z]
    [AddCommGroup Z'] [Module R Z'] {θ : Z →ₗ[R] Z'} (p : β → α → Prop)
    {M : α → Matrix (Fin 2) (Fin 2) (Module.End R Z)}
    {M' : α → Matrix (Fin 2) (Fin 2) (Module.End R Z')}
    {N : β → Matrix (Fin 2) (Fin 2) (Module.End R Z)}
    {N' : β → Matrix (Fin 2) (Fin 2) (Module.End R Z')} (hM : ∀ a, Intertwines θ (M a) (M' a))
    (hN : ∀ b, Intertwines θ (N b) (N' b)) (A : List α) (L : List β) :
    Intertwines θ (FockRosly.merge p M N A L) (FockRosly.merge p M' N' A L) := by
  induction A generalizing L with
  | nil => simpa only [FockRosly.merge] using Intertwines.prod hN L
  | cons a A ih =>
    induction L with
    | nil => simpa only [FockRosly.merge] using Intertwines.prod hM (a :: A)
    | cons b L ihL =>
      rw [FockRosly.merge, FockRosly.merge]
      split_ifs
      · exact (hN b).mul ihL
      · exact (hM a).mul (ih _)

end FurtherTheory
