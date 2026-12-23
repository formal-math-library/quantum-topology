import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Other.Proofs.TQFT.LabelledTensor

/-!
# Labelled tensors

The proofs attach to a space `M` with finitely many components the families of tensors over the
numberings of these components. The official library attaches to it the tensors with one factor for
each component. The two modules are isomorphic for every module `A` over a commutative ring, and the
isomorphism respects homeomorphisms and disjoint unions.

## Main results

* `Published2.Links.TwoDim.labelledEquiv`: the isomorphism.
* `Published2.Links.TwoDim.mapHomeomorph_labelledEquiv`: it respects homeomorphisms.
* `Published2.Links.TwoDim.sumEquiv_labelledEquiv`: it respects disjoint unions.
-/

open scoped TensorProduct
open Canon.TQFT (Labelling labelledTensor)

noncomputable section

universe u v w w'

namespace Published2.Links.TwoDim

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A] (M : Type w)
  [TopologicalSpace M] [Finite (ConnectedComponents M)]

/-- A tensor with one factor for each component of `M` goes to the family of its readings in the
numberings of the components. **The labelled tensors** of the proofs are the tensors over the
components. -/
def labelledEquiv : (⨂[k] _ : ConnectedComponents M, A) ≃ₗ[k] labelledTensor k A M :=
  (PiTensorProduct.reindex k (fun _ => A) (Classical.arbitrary (Labelling M)).symm).trans
    (labelledTensor.evalEquiv (Classical.arbitrary (Labelling M))).symm

variable {k A M}

/-- The reading in one numbering. -/
theorem labelledEquiv_apply (x : ⨂[k] _ : ConnectedComponents M, A) (φ : Labelling M) :
    (labelledEquiv k A M x).1 φ = PiTensorProduct.reindex k (fun _ => A) φ.symm x := by
  refine (PiTensorProduct.reindex_reindex (s := fun _ => A) _ _ x).trans ?_
  congr 2
  ext i
  simp [Labelling.change]

/-- The reading of a pure tensor in one numbering. -/
theorem labelledEquiv_tprod (a : ConnectedComponents M → A) (φ : Labelling M) :
    (labelledEquiv k A M (PiTensorProduct.tprod k a)).1 φ = PiTensorProduct.tprod k (a ∘ φ) :=
  (labelledEquiv_apply _ _).trans (PiTensorProduct.reindex_tprod _ _)

variable {N : Type w'} [TopologicalSpace N] [Finite (ConnectedComponents N)]

/-- Transport along a homeomorphism is the transport of the factors along the bijection of the
components. -/
theorem mapHomeomorph_labelledEquiv (d : M ≃ₜ N) (x : ⨂[k] _ : ConnectedComponents M, A) :
    labelledTensor.mapHomeomorph d (labelledEquiv k A M x) =
      labelledEquiv k A N
        (PiTensorProduct.reindex k (fun _ => A) d.connectedComponentsEquiv x) := by
  let φ := Classical.arbitrary (Labelling M)
  refine labelledTensor.ext_of_apply (Labelling.push d φ) ?_
  rw [labelledTensor.mapHomeomorph_apply_push, labelledEquiv_apply, labelledEquiv_apply]
  refine (PiTensorProduct.reindex_reindex (s := fun _ => A) _ _ x).trans
    (Eq.trans ?_ (PiTensorProduct.reindex_reindex (s := fun _ => A) _ _ x).symm)
  congr 2
  refine Equiv.ext fun c => ?_
  have h : (Labelling.componentsEquiv d).symm (d.connectedComponentsEquiv c) = c :=
    (Labelling.componentsEquiv d).symm_apply_apply c
  simp [Labelling.push, h]

/-- Juxtaposition of labelled tensors is the tensor product over the components of a disjoint
union. -/
theorem sumEquiv_labelledEquiv (x : ⨂[k] _ : ConnectedComponents M, A)
    (y : ⨂[k] _ : ConnectedComponents N, A) :
    labelledTensor.sumEquiv k A M N (labelledEquiv k A M x ⊗ₜ labelledEquiv k A N y) =
      labelledEquiv k A (M ⊕ N) (PiTensorProduct.reindex k (fun _ => A)
        (ConnectedComponents.equivSum M N).symm (PiTensorProduct.tmulEquiv k A (x ⊗ₜ y))) := by
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | smul_tprod s b =>
      simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      congr 2
      let φ := Classical.arbitrary (Labelling M)
      let ψ := Classical.arbitrary (Labelling N)
      refine labelledTensor.ext_of_apply (Labelling.append φ ψ) ?_
      rw [labelledTensor.sumEquiv_tmul_apply, labelledEquiv_tprod, labelledEquiv_tprod,
        PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod, labelledEquiv_tprod]
      simp only [TensorPower.mulEquiv, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
        PiTensorProduct.reindex_tprod, TensorPower.cast_tprod]
      refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
      have h : ∀ c, ConnectedComponents.equivSum M N
          ((Labelling.sumComponentsEquiv M N).symm c) = c :=
        (Labelling.sumComponentsEquiv M N).apply_symm_apply
      obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans
        (finCongr (Labelling.componentCount_sum M N).symm)).surjective i
      rcases j with j | j <;> simp [Labelling.append, h]

/-- Juxtaposition of labelled tensors is the tensor product over the components of a disjoint union,
for sums of products. -/
theorem sumEquiv_map_labelledEquiv
    (z : (⨂[k] _ : ConnectedComponents M, A) ⊗[k] (⨂[k] _ : ConnectedComponents N, A)) :
    labelledTensor.sumEquiv k A M N (TensorProduct.map (labelledEquiv k A M).toLinearMap
        (labelledEquiv k A N).toLinearMap z) =
      labelledEquiv k A (M ⊕ N) (PiTensorProduct.reindex k (fun _ => A)
        (ConnectedComponents.equivSum M N).symm (PiTensorProduct.tmulEquiv k A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y => exact sumEquiv_labelledEquiv x y

/-- On a connected space both are the module itself. -/
theorem connectedEquiv_labelledEquiv [ConnectedSpace M] (x : ⨂[k] _ : ConnectedComponents M, A)
    (c : ConnectedComponents M) :
    labelledTensor.connectedEquiv k A M (labelledEquiv k A M x) =
      PiTensorProduct.subsingletonEquiv c x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod]
    refine congrArg (r • ·) ?_
    show PiTensorProduct.subsingletonEquiv (0 : Fin 1) (TensorPower.cast k A _
      ((labelledEquiv k A M (PiTensorProduct.tprod k a)).1 _)) = a c
    rw [labelledEquiv_tprod, TensorPower.cast_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact congrArg a (Subsingleton.elim _ _)

/-- On the empty space both are the ground ring. -/
theorem emptyEquiv_labelledEquiv [IsEmpty M] [IsEmpty (ConnectedComponents M)]
    (x : ⨂[k] _ : ConnectedComponents M, A) :
    labelledTensor.emptyEquiv k A M (labelledEquiv k A M x) = PiTensorProduct.isEmptyEquiv _ x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r a =>
    have : IsEmpty (Fin (Canon.TQFT.componentCount M)) :=
      Equiv.isEmpty (Classical.arbitrary (Labelling M))
    rw [map_smul, map_smul, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod]
    refine congrArg (r • ·) ?_
    show PiTensorProduct.isEmptyEquiv (Fin (Canon.TQFT.componentCount M))
      ((labelledEquiv k A M (PiTensorProduct.tprod k a)).1 _) = 1
    rw [labelledEquiv_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

end Published2.Links.TwoDim
