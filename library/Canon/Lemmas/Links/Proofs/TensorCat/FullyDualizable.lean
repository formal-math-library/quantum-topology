import Canon.FusionFieldTheory.Framed.Proofs.Converse.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.AdjointBimodules
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Converse
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Duality
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.TensorCat.TC.Dualizable.Proofs

/-!
# Fully dualizable finite tensor categories: the definitions agree

`Canon.IsFullyDualizable` says that a finite tensor category has a duality whose evaluation and
coevaluation lie in infinite chains of adjunctions, every unit and counit of which lies in such a
chain again. `HigherCat.IsFullyDualizable` is a condition on the objects of a symmetric monoidal
(∞, 3)-category: to come from an object of one that has duals. For the 3-category of finite tensor
categories over an algebraically closed field, presented by a functor `A` from `Γ` to 3-fold Segal
spaces, both say that the tensor category is separable.

## Main results

* `Published.Links.IsFullyDualizable.isFullyDualizable_iff`: the comparison.
* `Published.Links.IsFullyDualizable.isFullyDualizable_iff_isSeparable`: over a perfect field
  `Canon.IsFullyDualizable` says that the tensor category is separable.
* `Published.Links.IsFullyDualizable.isFullyDualizable_iff_nonempty_fullDualizability`: it says that
  the tensor category has a structure `TensorCat.FinTensorCat.FullDualizability`.
* `TensorCat.FinTensorCat.isSeparable_iff_nonempty_fullDualizability`: such a structure says that it
  is separable.
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory TensorCat HigherCat

universe w

section

variable {k : Type w} [Field k]

/-- A semisimple bimodule category between separable tensor categories is part of an infinite chain
of adjunctions, whose units and counits are part of infinite chains of adjunctions. -/
theorem exists_adjunctionChain {A B : FinTensorCat.{w, w, w + 1} k} (hA : IsSeparable k A.carrier)
    (hB : IsSeparable k B.carrier) (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    ∃ e : FinBimodCat.AdjunctionChain M, e.HasAdjointChains := by
  have : IsSemisimple A.carrier := hA.2.1.toIsSemisimple
  have : IsSemisimple B.carrier := hB.2.1.toIsSemisimple
  obtain ⟨⟨N, adj, hN⟩, -⟩ := FusionFieldTheory.Separable.exists_adjunction hA hB M
  have := FusionFieldTheory.Separable.isSemisimple_composite hB adj.compGF
  have := FusionFieldTheory.Separable.isSemisimple_composite hA adj.compFG
  obtain ⟨e, he⟩ := adj.exists_adjunctionChain
    (fun _ ⟨c⟩ => FusionFieldTheory.Separable.isSemisimple_composite hA c)
    (fun _ ⟨c⟩ => FusionFieldTheory.Separable.isSemisimple_composite hA c)
  exact ⟨e, fun n => ⟨(he n).1.1, (he n).1.2, (he n).2.1, (he n).2.2⟩⟩

/-- **Separable tensor categories are fully dualizable.** A separable tensor category satisfies
`Canon.IsFullyDualizable`. -/
theorem isFullyDualizable_of_isSeparable {C : Canon.FiniteTensorCat.{w, w, w + 1} k}
    (h : IsSeparable k C.carrier) : Canon.IsFullyDualizable C := by
  have : PerfectField k := h.1
  let C' := FinTensorCat.ofOther C
  have hC : IsSemisimple C'.carrier := h.2.1.toIsSemisimple
  have hD : IsSeparable k C'.mop.carrier := C'.isSeparable_mop h
  have hD' : IsSemisimple C'.mop.carrier := C'.isSemisimple_mop
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C' C'.mop
  have hE : IsSeparable k E.carrier := T.isSeparable h hD
  have hev : IsSemisimple T.evaluation.carrier := hC
  have hcoev : IsSemisimple T.swap.coevaluation.carrier := hC
  obtain ⟨e, he⟩ := exists_adjunctionChain hE FinTensorCat.isSeparable_vect T.evaluation
  obtain ⟨c, hc⟩ := exists_adjunctionChain FinTensorCat.isSeparable_vect hE T.swap.coevaluation
  exact ⟨tensorDuality T, hasFullAdjointChain_toOther he, hasFullAdjointChain_toOther hc⟩

variable [PerfectField k] {C : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- Over a perfect field, the finite tensor categories that satisfy `Canon.IsFullyDualizable` are
the separable ones. -/
theorem isFullyDualizable_iff_isSeparable :
    Canon.IsFullyDualizable C ↔ IsSeparable k C.carrier :=
  ⟨isSeparable_of_isFullyDualizable, isFullyDualizable_of_isSeparable⟩

/-- A finite tensor category over a perfect field with a structure
`TensorCat.FinTensorCat.FullDualizability` is separable. -/
theorem isSeparable_of_fullDualizability {C : FinTensorCat.{w, w, w + 1} k}
    (X : C.FullDualizability) : IsSeparable k C.carrier := by
  obtain ⟨e, he⟩ := X.ev_chain
  obtain ⟨c, hc⟩ := X.coev_chain
  obtain ⟨L, adj, hL⟩ := e.exists_leftAdjoint (he (-1)).2.1
  obtain ⟨R, adj', hR⟩ := c.exists_rightAdjoint (hc 0).1.1
  exact FinTensorCat.isSeparable_of_zigzag_of_projective adj
    (adj.projective_unit_obj (FinTensorCat.projective_tensorUnit_vect k) hL) adj'
    (adj'.projective_unit_obj (FinTensorCat.projective_tensorUnit_vect k) hR) X.duality.zigzag

/-- **Fully dualizable means separable**: over a perfect field, the finite tensor categories with a
structure `TensorCat.FinTensorCat.FullDualizability` are the separable ones. -/
theorem _root_.TensorCat.FinTensorCat.isSeparable_iff_nonempty_fullDualizability
    {C : FinTensorCat.{w, w, w + 1} k} :
    IsSeparable k C.carrier ↔ Nonempty C.FullDualizability :=
  ⟨FinTensorCat.nonempty_fullDualizability_of_isSeparable_proved k C,
    fun ⟨X⟩ => isSeparable_of_fullDualizability X⟩

/-- Over a perfect field, a finite tensor category satisfies `Canon.IsFullyDualizable` exactly when
it has a structure `TensorCat.FinTensorCat.FullDualizability`. -/
theorem isFullyDualizable_iff_nonempty_fullDualizability :
    Canon.IsFullyDualizable C ↔ Nonempty (FinTensorCat.ofOther C).FullDualizability :=
  isFullyDualizable_iff_isSeparable.trans
    (FinTensorCat.isSeparable_iff_nonempty_fullDualizability (C := FinTensorCat.ofOther C))

end

/-- Over a perfect field, a finite tensor category that satisfies `HigherCat.IsFullyDualizable` in
the (∞, 3)-category of finite tensor categories satisfies `Canon.IsFullyDualizable`. -/
theorem isFullyDualizable_of_higherCat {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {C : Canon.FiniteTensorCat.{0, 0, 1} k}
    (h : HigherCat.IsFullyDualizable A (P.obj (FinTensorCat.ofOther C))) :
    Canon.IsFullyDualizable C :=
  isFullyDualizable_of_isSeparable (FusionFieldTheory.isSeparable_of_isFullyDualizable P _ h)

/-- **The two notions of a fully dualizable tensor category agree.** Let `P` present `A` as the
symmetric monoidal (∞, 3)-category of finite tensor categories over an algebraically closed field.
A finite tensor category satisfies `Canon.IsFullyDualizable` exactly when the object of `A` that it
labels satisfies `HigherCat.IsFullyDualizable`. -/
theorem isFullyDualizable_iff {k : Type} [Field k] [IsAlgClosed k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {C : Canon.FiniteTensorCat.{0, 0, 1} k} :
    Canon.IsFullyDualizable C ↔ HigherCat.IsFullyDualizable A (P.obj (FinTensorCat.ofOther C)) :=
  ⟨fun h => FusionFieldTheory.Dualizable.isFullyDualizable_obj_of_isSeparable P P.monoidal
    (isSeparable_of_isFullyDualizable h), isFullyDualizable_of_higherCat P⟩

end Published.Links.IsFullyDualizable
