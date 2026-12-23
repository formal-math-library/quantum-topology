/-
Functoriality of diagonal coactions and of invariants.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Functoriality of comodule algebras

Tensor products of equivariant algebra maps, the associator and the braiding of diagonal
coactions are equivariant, and equivariance can be checked after an injective equivariant map.

## Main results

* `RightComodule.IsEquivariant.tensor`: tensor products of equivariant algebra maps.
* `RightComodule.IsAlgebraCoaction.isEquivariant_assoc`,
  `RightComodule.IsAlgebraCoaction.isEquivariant_comm`: associator and braiding.
* `RightComodule.IsEquivariant.of_comp_injective`: cancelling an injective map.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Algebra

variable {k H A B A' B' : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing A'] [Algebra k A'] [CommRing B'] [Algebra k B']

/-- Equivariance depends only on the values of a map. -/
theorem IsEquivariant.congr {P : RightComodule k H A} {Q : RightComodule k H B}
    {f g : A →ₗ[k] B} (hf : P.IsEquivariant Q f) (h : ∀ a, g a = f a) : P.IsEquivariant Q g :=
  LinearMap.ext h ▸ hf

/-- Equivariance of an algebra map between comodule algebras, as an identity of algebra maps. -/
theorem isEquivariant_iff_algHom {P : RightComodule k H A} {Q : RightComodule k H B}
    (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) {f : A →ₐ[k] B} :
    P.IsEquivariant Q f.toLinearMap ↔
      (Algebra.TensorProduct.map f (AlgHom.id k H)).comp hP.algHom = hQ.algHom.comp f :=
  ⟨fun h ↦ AlgHom.ext fun a ↦ h.apply a, fun h ↦ LinearMap.ext fun a ↦ DFunLike.congr_fun h a⟩

/-- Maps of first factors compose. -/
theorem map_id_map_id {C : Type*} [CommRing C] [Algebra k C] (f : A →ₐ[k] B) (g : C →ₐ[k] A)
    (z : C ⊗[k] H) :
    Algebra.TensorProduct.map f (AlgHom.id k H) (Algebra.TensorProduct.map g (AlgHom.id k H) z) =
      (f.comp g).toLinearMap.rTensor H z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x c => simp

/-- Equivariance out of a tensor product is tested on the two factors. -/
theorem isEquivariant_of_tensor {P : RightComodule k H A} {Q : RightComodule k H B}
    {R : RightComodule k H A'} (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    (hR : R.IsAlgebraCoaction) {f : A ⊗[k] B →ₐ[k] A'}
    (hl : P.IsEquivariant R (f.comp Algebra.TensorProduct.includeLeft).toLinearMap)
    (hr : Q.IsEquivariant R (f.comp Algebra.TensorProduct.includeRight).toLinearMap) :
    (hP.tensor hQ).IsEquivariant R f.toLinearMap := by
  rw [isEquivariant_iff_algHom (hP.isAlgebraCoaction_tensor hQ) hR]
  refine Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_)
  · show Algebra.TensorProduct.map f (AlgHom.id k H) ((hP.tensor hQ).coact (a ⊗ₜ 1)) =
      R.coact (f (a ⊗ₜ 1))
    rw [show a ⊗ₜ[k] (1 : B) =
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toLinearMap a from rfl,
      ← (hP.isEquivariant_includeLeft hQ).apply]
    exact (map_id_map_id f Algebra.TensorProduct.includeLeft _).trans (hl.apply a)
  · show Algebra.TensorProduct.map f (AlgHom.id k H) ((hP.tensor hQ).coact (1 ⊗ₜ b)) =
      R.coact (f (1 ⊗ₜ b))
    rw [show (1 : A) ⊗ₜ[k] b =
        (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toLinearMap b from rfl,
      ← (hP.isEquivariant_includeRight hQ).apply]
    exact (map_id_map_id f Algebra.TensorProduct.includeRight _).trans (hr.apply b)

/-- The tensor product of two equivariant algebra maps is equivariant. -/
theorem IsEquivariant.tensor {P : RightComodule k H A} {Q : RightComodule k H B}
    {P' : RightComodule k H A'} {Q' : RightComodule k H B'} {hP : P.IsAlgebraCoaction}
    {hQ : Q.IsAlgebraCoaction} {hP' : P'.IsAlgebraCoaction} {hQ' : Q'.IsAlgebraCoaction}
    {f : A →ₐ[k] A'} {g : B →ₐ[k] B'} (hf : P.IsEquivariant P' f.toLinearMap)
    (hg : Q.IsEquivariant Q' g.toLinearMap) :
    (hP.tensor hQ).IsEquivariant (hP'.tensor hQ')
      (Algebra.TensorProduct.map f g).toLinearMap := by
  refine isEquivariant_of_tensor hP hQ (hP'.isAlgebraCoaction_tensor hQ') ?_ ?_
  · exact IsEquivariant.congr ((hP'.isEquivariant_includeLeft hQ').comp hf)
      fun a ↦ by simp
  · exact IsEquivariant.congr ((hP'.isEquivariant_includeRight hQ').comp hg)
      fun b ↦ by simp

namespace IsAlgebraCoaction

variable {P : RightComodule k H A} {Q : RightComodule k H B} {R : RightComodule k H A'}

/-- The braiding of diagonal coactions is equivariant. -/
theorem isEquivariant_comm (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    (hP.tensor hQ).IsEquivariant (hQ.tensor hP)
      (Algebra.TensorProduct.comm k A B).toAlgHom.toLinearMap := by
  refine isEquivariant_of_tensor hP hQ (hQ.isAlgebraCoaction_tensor hP) ?_ ?_
  · exact IsEquivariant.congr (hQ.isEquivariant_includeRight hP)
      fun a ↦ by simp
  · exact IsEquivariant.congr (hQ.isEquivariant_includeLeft hP)
      fun b ↦ by simp

/-- The associator of diagonal coactions is equivariant. -/
theorem isEquivariant_assoc (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    (hR : R.IsAlgebraCoaction) :
    ((hP.isAlgebraCoaction_tensor hQ).tensor hR).IsEquivariant
      (hP.tensor (hQ.isAlgebraCoaction_tensor hR))
      (Algebra.TensorProduct.assoc k k k A B A').toAlgHom.toLinearMap := by
  have hQR := hQ.isAlgebraCoaction_tensor hR
  refine isEquivariant_of_tensor (hP.isAlgebraCoaction_tensor hQ) hR
    (hP.isAlgebraCoaction_tensor hQR) ?_ ?_
  · refine isEquivariant_of_tensor hP hQ (hP.isAlgebraCoaction_tensor hQR) ?_ ?_
    · exact IsEquivariant.congr (hP.isEquivariant_includeLeft hQR)
        fun a ↦ by simp [Algebra.TensorProduct.one_def]
    · exact IsEquivariant.congr
        ((hP.isEquivariant_includeRight hQR).comp (hQ.isEquivariant_includeLeft hR))
        fun b ↦ by simp
  · exact IsEquivariant.congr
      ((hP.isEquivariant_includeRight hQR).comp (hQ.isEquivariant_includeRight hR))
      fun c ↦ by simp [Algebra.TensorProduct.one_def]

end IsAlgebraCoaction

end Algebra

/-- Equivariance can be checked after an injective equivariant map. -/
theorem IsEquivariant.of_comp_injective {k H M N N' : Type*} [Field k] [CommRing H]
    [Bialgebra k H] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup N'] [Module k N'] {P : RightComodule k H M} {Q : RightComodule k H N}
    {Q' : RightComodule k H N'} {f : M →ₗ[k] N} {g : N →ₗ[k] N'}
    (hg : Q.IsEquivariant Q' g) (hgf : P.IsEquivariant Q' (g ∘ₗ f))
    (hinj : Function.Injective g) : P.IsEquivariant Q f :=
  LinearMap.ext fun m ↦ Module.Flat.rTensor_preserves_injective_linearMap g hinj <| by
    simp only [LinearMap.comp_apply]
    rw [hg.apply, ← LinearMap.rTensor_comp_apply]
    exact hgf.apply m

end RightComodule
