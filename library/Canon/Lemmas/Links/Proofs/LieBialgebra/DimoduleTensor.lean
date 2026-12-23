import Canon.Lemmas.Links.Proofs.LieBialgebra.DrinfeldYetter
import Canon.Published.LieBialgebra.TensorProduct

/-!
# Tensor products of Drinfeld–Yetter modules and of dimodules

The dimodules of a Lie bialgebra are the Drinfeld–Yetter modules of the Lie bialgebra with the
opposite cobracket, with the same action and coaction. This correspondence respects tensor products.
If one of the factors has the zero action and the zero coaction, the structure of the tensor product
is that of the other factor.

## Main results

* `Published.Links.DimoduleTensor.equiv_tensor`: the tensor products agree.
* `Published.Links.DimoduleTensor.equiv_tensor_trivial`, `equiv_trivial_tensor`: the structures of
  one factor.
-/

open TensorProduct LieBialgebra

universe u v w w'

namespace Published.Links.DimoduleTensor

open Published.LieBialgebra Published.Links.DrinfeldYetter

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]
  {L : LieBialgebra k g}

/-- A dimodule is determined by its action and its coaction. -/
theorem dimodule_ext {a b : Dimodule L V} (h : ∀ x v, a.act x v = b.act x v)
    (h' : a.coact = b.coact) : a = b := by
  have h : a.act = b.act := LinearMap.ext fun x => LinearMap.ext (h x)
  cases a
  cases b
  cases h
  cases h'
  rfl

/-- The tensor product with a trivial dimodule has the structure of the first factor. -/
theorem tensor_trivial (a : Dimodule L V) : a.tensor (.trivial L W) = a.rTensor W :=
  dimodule_ext (fun x t => by simp [Dimodule.tensor])
    (by simp [Dimodule.tensor, Dimodule.lTensor_coact])

/-- The tensor product with a trivial dimodule has the structure of the second factor. -/
theorem trivial_tensor (b : Dimodule L W) : Dimodule.tensor (.trivial L V) b = b.lTensor V :=
  dimodule_ext (fun x t => by simp [Dimodule.tensor])
    (by simp [Dimodule.tensor, Dimodule.rTensor_coact])

variable [LieRingModule g V] [LieModule k g V] [LieRingModule g W] [LieModule k g W]

/-- **Tensor products.** The tensor product `LieBialgebra.Dimodule.tensor` of dimodules is the
tensor product `Published.LieBialgebra.DrinfeldYetterModule.tensor` of Drinfeld–Yetter modules. -/
theorem equiv_tensor (M : DrinfeldYetterModule (opposite L) V)
    (N : DrinfeldYetterModule (opposite L) W) :
    equiv L (V ⊗[k] W) ⟨_, inferInstance, M.tensor N⟩ =
      (equiv L V ⟨_, ‹_›, M⟩).tensor (equiv L W ⟨_, ‹_›, N⟩) :=
  dimodule_ext (fun x t => by
    rw [equiv_act]
    induction t with
    | zero => simp
    | add s t hs ht => rw [lie_add, map_add, hs, ht]
    | tmul v w => exact TensorProduct.LieModule.lie_tmul_right x v w) rfl

/-- **The structure of the first factor.** The dimodule `LieBialgebra.Dimodule.rTensor` on `V ⊗ W`
is the tensor product `Published.LieBialgebra.DrinfeldYetterModule.tensor` of the Drinfeld–Yetter
module `V` with the trivial one on `W`. -/
theorem equiv_tensor_trivial [LieModule.IsTrivial g W]
    (M : DrinfeldYetterModule (opposite L) V) :
    equiv L (V ⊗[k] W) ⟨_, inferInstance, M.tensor (.trivial (opposite L) W)⟩ =
      (equiv L V ⟨_, ‹_›, M⟩).rTensor W := by
  rw [equiv_tensor, equiv_trivial, tensor_trivial]

/-- **The structure of the second factor.** The dimodule `LieBialgebra.Dimodule.lTensor` on `V ⊗ W`
is the tensor product `Published.LieBialgebra.DrinfeldYetterModule.tensor` of the trivial
Drinfeld–Yetter module on `V` with the Drinfeld–Yetter module `W`. -/
theorem equiv_trivial_tensor [LieModule.IsTrivial g V]
    (N : DrinfeldYetterModule (opposite L) W) :
    equiv L (V ⊗[k] W) ⟨_, inferInstance, .tensor (.trivial (opposite L) V) N⟩ =
      (equiv L W ⟨_, ‹_›, N⟩).lTensor V := by
  rw [equiv_tensor, equiv_trivial, trivial_tensor]

end Published.Links.DimoduleTensor
