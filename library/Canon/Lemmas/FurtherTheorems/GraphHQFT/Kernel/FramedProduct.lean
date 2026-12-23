/-
Tensor products of vector spaces given by frames.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Kernel.FramedSpace

/-!
# Tensor products of vector spaces given by frames

* `FurtherTheorems.GraphHQFT.FramedSpace.Product`: two frames of the factors give one of the product,
  whose states are pairs, and the changes of these frames are Kronecker products.
* `FramedSpace.Product.equiv`: the space of the product is the tensor product.
* `FramedSpace.IsUnit`, `FramedSpace.IsUnit.equiv`: if every frame has one state, the space is the
  field.
* `FramedSpace.Product.equiv_toLinear`, `equiv_swap`, `equiv_assoc`, `equiv_unit`: the isomorphisms
  are compatible with linear maps, the exchange and the regrouping of factors and the unit.
-/

open Matrix
open scoped Kronecker TensorProduct

universe w s t

noncomputable section

namespace FurtherTheorems.GraphHQFT.FramedSpace

open HQFT.StateSum

variable {K : Type w} [Field K]

/-- A tensor product of maps that rename coordinates renames the coordinates of tensors. -/
theorem coordProd_map_comp {A B A' B' α β α' β' : Type*} [AddCommMonoid A] [Module K A]
    [AddCommMonoid B] [Module K B] [AddCommMonoid A'] [Module K A'] [AddCommMonoid B'] [Module K B']
    {f : A →ₗ[K] (α → K)} {g : B →ₗ[K] (β → K)} {f' : A' →ₗ[K] (α' → K)} {g' : B' →ₗ[K] (β' → K)}
    {S : A →ₗ[K] A'} {T : B →ₗ[K] B'} {σ : α' → α} {τ : β' → β} (hS : ∀ a, f' (S a) = f a ∘ σ)
    (hT : ∀ b, g' (T b) = g b ∘ τ) (t : A ⊗[K] B) (i : α') (j : β') :
    coordProd f' g' (TensorProduct.map S T t) (i, j) = coordProd f g t (σ i, τ j) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
  | tmul a b => simp [hS, hT]

section Pair

variable (A B : FramedSpace.{w, s, t} K)

/-- The coordinates of a tensor in two frames, indexed by the pairs of states. -/
def pairCoord (a : A.Frame) (b : B.Frame) :
    A.space ⊗[K] B.space →ₗ[K] (A.State a × B.State b → K) :=
  coordProd (A.coord a) (B.coord b)

/-- The tensor with given coordinates. -/
def ofPairCoord (a : A.Frame) (b : B.Frame) :
    (A.State a × B.State b → K) →ₗ[K] A.space ⊗[K] B.space :=
  coordProdBack (A.ofCoord a) (B.ofCoord b)

/-- The coordinates in other frames of the tensor with given coordinates. -/
theorem pairCoord_ofPairCoord (a a' : A.Frame) (b b' : B.Frame) (v : A.State a × B.State b → K) :
    pairCoord A B a' b' (ofPairCoord A B a b v) = (A.change a a' ⊗ₖ B.change b b') *ᵥ v :=
  coordProd_coordProdBack _ _ _ _ _ _ (A.coord_ofCoord a a') (B.coord_ofCoord b b') v

/-- A tensor is the one with its coordinates. -/
theorem ofPairCoord_pairCoord (a : A.Frame) (b : B.Frame) (z : A.space ⊗[K] B.space) :
    ofPairCoord A B a b (pairCoord A B a b z) = z :=
  coordProdBack_coordProd _ _ _ _ (A.ofCoord_coord a) (B.ofCoord_coord b) z

/-- The coordinates determine a tensor. -/
theorem pairCoord_injective (a : A.Frame) (b : B.Frame) : Function.Injective (pairCoord A B a b) :=
  Function.LeftInverse.injective (ofPairCoord_pairCoord A B a b)

/-- The coordinates of a tensor in two frames give those in two others. -/
theorem change_mulVec_pairCoord (a a' : A.Frame) (b b' : B.Frame) (z : A.space ⊗[K] B.space) :
    (A.change a a' ⊗ₖ B.change b b') *ᵥ pairCoord A B a b z = pairCoord A B a' b' z := by
  rw [← pairCoord_ofPairCoord, ofPairCoord_pairCoord]

end Pair

/-- The structure of a tensor product of `A` and `B` on `C`. -/
structure Product (A B C : FramedSpace.{w, s, t} K) where
  /-- The frame made of two frames of the factors. -/
  frame : A.Frame → B.Frame → C.Frame
  /-- Its states are the pairs of states. -/
  state : ∀ a b, C.State (frame a b) ≃ A.State a × B.State b
  change_frame : ∀ a b a' b', (C.change (frame a b) (frame a' b')).submatrix (state a' b').symm
    (state a b).symm = A.change a a' ⊗ₖ B.change b b'

variable {A B C A' B' C' : FramedSpace.{w, s, t} K}

namespace Product

/-- The changes of products of frames, on coordinates. -/
theorem change_mulVec (P : A.Product B C) (a a' : A.Frame) (b b' : B.Frame)
    (v : A.State a × B.State b → K) :
    (C.change (P.frame a b) (P.frame a' b') *ᵥ (v ∘ P.state a b)) ∘ (P.state a' b').symm =
      (A.change a a' ⊗ₖ B.change b b') *ᵥ v := by
  rw [← P.change_frame, submatrix_mulVec_equiv]
  rfl

/-- **The space of the product is the tensor product of the spaces.** -/
def equiv (P : A.Product B C) : C.space ≃ₗ[K] A.space ⊗[K] B.space :=
  let c := P.frame A.frame B.frame
  LinearEquiv.ofLinearMap
    ((ofPairCoord A B A.frame B.frame).comp
      ((LinearMap.funLeft K K (P.state _ _).symm).comp (C.coord c)))
    ((C.ofCoord c).comp
      ((LinearMap.funLeft K K (P.state _ _)).comp (pairCoord A B A.frame B.frame)))
    (LinearMap.ext fun z => pairCoord_injective A B A.frame B.frame <| by
      change pairCoord A B _ _ (ofPairCoord A B _ _ (C.coord c (C.ofCoord c
        (pairCoord A B _ _ z ∘ P.state _ _)) ∘ (P.state _ _).symm)) = pairCoord A B _ _ z
      rw [coord_ofCoord, P.change_mulVec, change_mulVec_pairCoord, pairCoord_ofPairCoord,
        change_mulVec_pairCoord])
    (LinearMap.ext fun y => C.coord_injective c <| by
      change C.coord c (C.ofCoord c (pairCoord A B _ _ (ofPairCoord A B _ _
        (C.coord c y ∘ (P.state _ _).symm)) ∘ P.state _ _)) = C.coord c y
      rw [pairCoord_ofPairCoord, ← P.change_mulVec, coord_ofCoord]
      simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact (C.change_mulVec_change _ _ _ _).trans (C.change_mulVec_coord c c y))

/-- The coordinates of a vector of the product in a product of frames. -/
theorem pairCoord_equiv (P : A.Product B C) (a : A.Frame) (b : B.Frame) (y : C.space) :
    pairCoord A B a b (P.equiv y) = C.coord (P.frame a b) y ∘ (P.state a b).symm := by
  change pairCoord A B a b (ofPairCoord A B _ _ (C.coord _ y ∘ (P.state _ _).symm)) = _
  rw [pairCoord_ofPairCoord, ← P.change_mulVec, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, change_mulVec_coord]

/-- **The isomorphism is natural**: for a linear map whose matrix in two products of frames is the
Kronecker product of the matrices of two others. -/
theorem equiv_toLinear (P : A.Product B C) (P' : A'.Product B' C') {f : A.Hom A'} {g : B.Hom B'}
    {h : C.Hom C'} (a : A.Frame) (b : B.Frame) (a' : A'.Frame) (b' : B'.Frame)
    (e : (h.mat (P.frame a b) (P'.frame a' b')).submatrix (P'.state a' b').symm (P.state a b).symm =
      f.mat a a' ⊗ₖ g.mat b b') (y : C.space) :
    P'.equiv (h.toLinear y) = TensorProduct.map f.toLinear g.toLinear (P.equiv y) := by
  refine pairCoord_injective A' B' a' b' ?_
  rw [pairCoord_equiv, h.coord_toLinear (P.frame a b)]
  refine Eq.trans ?_ (coordProd_map (A.coord a) (B.coord b) (A'.coord a') (B'.coord b') _ _ _ _
    (f.coord_toLinear a a') (g.coord_toLinear b b') _).symm
  rw [← e, submatrix_mulVec_equiv]
  change _ = (_ *ᵥ (pairCoord A B a b (P.equiv y) ∘ (P.state a b).symm.symm)) ∘ _
  rw [pairCoord_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id]

/-- **The isomorphism is symmetric.** -/
theorem equiv_swap (P : A.Product B C) (Q : B.Product A C) (a : A.Frame) (b : B.Frame)
    (h : C.IsRenamed (P.frame a b) (Q.frame b a) fun i => (P.state a b).symm (Q.state b a i).swap)
    (y : C.space) : Q.equiv y = TensorProduct.comm K _ _ (P.equiv y) := by
  refine pairCoord_injective B A b a (funext fun i => ?_)
  refine Eq.trans ?_ (coordProd_comm (A.coord a) (B.coord b) (P.equiv y) i).symm
  change _ = pairCoord A B a b (P.equiv y) i.swap
  rw [pairCoord_equiv, pairCoord_equiv, h.coord]
  simp

/-- **The isomorphism is associative.** -/
theorem equiv_assoc {AB BC ABC : FramedSpace.{w, s, t} K} (P₁ : A.Product B AB)
    (P₂ : AB.Product C ABC) (Q₁ : B.Product C BC) (Q₂ : A.Product BC ABC) (a : A.Frame)
    (b : B.Frame) (c : C.Frame)
    (h : ABC.IsRenamed (P₂.frame (P₁.frame a b) c) (Q₂.frame a (Q₁.frame b c)) fun i =>
      (P₂.state _ c).symm ((P₁.state a b).symm ((Q₂.state a _ i).1,
        (Q₁.state b c (Q₂.state a _ i).2).1), (Q₁.state b c (Q₂.state a _ i).2).2))
    (y : ABC.space) :
    TensorProduct.assoc K _ _ _ (TensorProduct.map P₁.equiv.toLinearMap .id (P₂.equiv y)) =
      TensorProduct.map .id Q₁.equiv.toLinearMap (Q₂.equiv y) := by
  refine coordProd_injective (A.coord a) (pairCoord B C b c) (A.ofCoord a) (ofPairCoord B C b c)
    (A.ofCoord_coord a) (ofPairCoord_pairCoord B C b c) (funext fun ⟨i, j, l⟩ => ?_)
  refine (coordProd_assoc (A.coord a) (B.coord b) (C.coord c) _ i j l).trans ?_
  refine (coordProd_map_comp (f := AB.coord (P₁.frame a b)) (g := C.coord c)
    (P₁.pairCoord_equiv a b) (fun _ => rfl) (P₂.equiv y) (i, j) l).trans ?_
  refine Eq.trans ?_ (coordProd_map_comp (f := A.coord a) (g := BC.coord (Q₁.frame b c))
    (σ := id) (fun _ => rfl) (Q₁.pairCoord_equiv b c) (Q₂.equiv y) i (j, l)).symm
  change pairCoord AB C _ c (P₂.equiv y) _ = pairCoord A BC a _ (Q₂.equiv y) _
  rw [pairCoord_equiv, pairCoord_equiv, h.coord]
  simp

end Product

/-- Every frame has one state, and the entries of the matrices of change are `1`. -/
structure IsUnit (A : FramedSpace.{w, s, t} K) : Prop where
  unique : ∀ a, Nonempty (Unique (A.State a))
  change_eq : ∀ a b i j, A.change a b i j = 1

namespace IsUnit

/-- A matrix acts on the one coordinate by its entry. -/
theorem mulVec_apply (h : A.IsUnit) {α : Type*} {a : A.Frame} (m : Matrix α (A.State a) K)
    (v : A.State a → K) (i : A.State a) (j : α) : (m *ᵥ v) j = m j i * v i := by
  have := (h.unique a).some
  exact Fintype.sum_eq_single i fun l hl => absurd (Subsingleton.elim l i) hl

/-- The one coordinate does not depend on the frame. -/
theorem coord_eq (h : A.IsUnit) (a b : A.Frame) (i : A.State a) (j : A.State b) (y : A.space) :
    A.coord b y j = A.coord a y i := by
  rw [← A.change_mulVec_coord a b, h.mulVec_apply _ _ i, h.change_eq, one_mul]

/-- **The space is the field.** -/
def equiv (h : A.IsUnit) : A.space ≃ₗ[K] K :=
  LinearEquiv.ofLinearMap ((LinearMap.proj (h.unique A.frame).some.default).comp (A.coord A.frame))
    ((A.ofCoord A.frame).comp (LinearMap.pi fun _ => .id))
    (LinearMap.ext fun c => by
      refine (congrFun (A.coord_ofCoord _ _ _) _).trans ?_
      rw [h.mulVec_apply _ _ (h.unique A.frame).some.default, h.change_eq, one_mul]
      rfl)
    (LinearMap.ext fun y => A.coord_injective A.frame <| funext fun j => by
      refine (congrFun (A.coord_ofCoord _ _ _) _).trans ?_
      rw [h.mulVec_apply _ _ j, h.change_eq, one_mul]
      exact h.coord_eq _ _ _ _ _)

/-- A vector is given by its coordinate in any frame. -/
theorem equiv_apply (h : A.IsUnit) (a : A.Frame) (i : A.State a) (y : A.space) :
    h.equiv y = A.coord a y i :=
  h.coord_eq _ _ _ _ y

/-- A linear map between two spaces that are the field is the multiplication by its entry. -/
theorem equiv_toLinear (h : A.IsUnit) (h' : A'.IsUnit) (f : A.Hom A') (a : A.Frame) (a' : A'.Frame)
    (i : A.State a) (i' : A'.State a') (c : K) :
    h'.equiv (f.toLinear (h.equiv.symm c)) = f.mat a a' i' i * c := by
  rw [h'.equiv_apply a' i', f.coord_toLinear a, h.mulVec_apply _ _ i, ← h.equiv_apply,
    LinearEquiv.apply_symm_apply]

end IsUnit

/-- **The isomorphism is unital.** -/
theorem Product.equiv_unit (P : A.Product B A) (hB : B.IsUnit) (a : A.Frame) (b : B.Frame)
    (h : A.IsRenamed a (P.frame a b) fun i => (P.state a b i).1) (y : A.space) :
    TensorProduct.rid K _ (TensorProduct.map .id hB.equiv.toLinearMap (P.equiv y)) = y := by
  refine A.coord_injective a (funext fun i => ?_)
  have j := (hB.unique b).some.default
  have hz (z : A.space ⊗[K] B.space) : A.coord a (TensorProduct.rid K _
      (TensorProduct.map .id hB.equiv.toLinearMap z)) i = pairCoord A B a b z (i, j) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
    | tmul y z =>
      simp [pairCoord, hB.equiv_apply b j, mul_comm]
  rw [hz, P.pairCoord_equiv, h.coord]
  simp

end FurtherTheorems.GraphHQFT.FramedSpace

end
