/-
Composites and adjoints of semisimple bimodule categories between separable tensor categories.
-/
import Canon.Lemmas.FusionFieldTheory.Separable.CentralSection
import Canon.Lemmas.TensorCat.Dual.Averaging
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.TensorCat.TC.Composite

/-!
# Semisimple bimodule categories between separable tensor categories

Averaging over a tensor category `B` turns a lift of the functors underlying balanced functors
into a balanced lift. So over a perfect field a composite over `B` of semisimple bimodule
categories is semisimple as soon as `B` has an additively presented averaging datum, in
particular when `B` is separable; and then the dual of a semisimple bimodule category between
separable tensor categories is adjoint to it on both sides.

* `FusionFieldTheory.Separable.isSemisimple_of_averagingDatum`: composites over a tensor
  category with an averaging datum.
* `FusionFieldTheory.Separable.isSemisimple_composite`: composites over a separable one.
* `FusionFieldTheory.Separable.exists_adjunction`: both adjoints of a semisimple bimodule
  category between separable tensor categories, with semisimple underlying categories.
* `FusionFieldTheory.Separable.isSemisimple_of_equivalence`: semisimplicity passes along an
  equivalence of bimodule categories.
-/

universe w

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace FusionFieldTheory.Separable

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}

/-- Over a perfect field, a composite over `B` of semisimple bimodule categories is semisimple
when `B` has an additively presented averaging datum. -/
theorem isSemisimple_of_averagingDatum [PerfectField k] (D : AveragingDatum B.carrier)
    (hD : D.IsAdditivelyPresented) {M : FinBimodCat k A B} {N : FinBimodCat k B C}
    {P : FinBimodCat k A C} (c : Composite M N P) [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] : IsSemisimple P.carrier := by
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k c.isRelativeDeligneProduct
    fun F G H θ φ hθ => ?_
  obtain ⟨ψ, hψ⟩ := exists_natTrans_lift_of_isSemisimple k F.isRightExactBilinear
    G.isRightExactBilinear H.isRightExactBilinear θ.natTrans φ.natTrans hθ
  obtain ⟨r⟩ := B.rigid
  refine D.exists_balanced_lift (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) (fun m n => ?_) θ φ ψ hψ
  have := (N.leftAction_bilinear.2 n).1
  have := (H.isRightExactBilinear.1 m).1
  exact hD.isUniversalFor
    ((MonoidalLeftAction.curriedAction B.carrier N.carrier).flip.obj n ⋙ H.functor.obj m)

/-- A composite of semisimple bimodule categories over a separable tensor category is
semisimple. -/
theorem isSemisimple_composite (h : IsSeparable k B.carrier) {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] : IsSemisimple P.carrier :=
  have : PerfectField k := h.1
  have ⟨D, hD⟩ := exists_averagingDatum h
  isSemisimple_of_averagingDatum D hD c

/-- A semisimple bimodule category between separable tensor categories has a right and a left
adjoint, both semisimple. -/
theorem exists_adjunction (hA : IsSeparable k A.carrier) (hB : IsSeparable k B.carrier)
    (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    (∃ (N : FinBimodCat k B A) (_ : Adjunction M N), IsSemisimple N.carrier) ∧
      ∃ (N : FinBimodCat k B A) (_ : Adjunction N M), IsSemisimple N.carrier := by
  have : IsSemisimple A.carrier := hA.2.1.toIsSemisimple
  have : IsSemisimple B.carrier := hB.2.1.toIsSemisimple
  refine ⟨M.exists_adjunction_of_isSemisimple (fun N GF hN ⟨c⟩ => ?_)
    (fun N GF X hN ⟨c⟩ ⟨c'⟩ => ?_) (fun N GF X hN ⟨c⟩ ⟨c'⟩ => ?_), ?_⟩
  · exact isSemisimple_composite hA c
  · have := isSemisimple_composite hA c
    exact isSemisimple_composite hB c'
  · have := isSemisimple_composite hA c
    exact isSemisimple_composite hB c'
  · obtain ⟨adj⟩ := M.dualOpDualPairing.nonempty_adjunction
    exact ⟨M.dualOp, adj, M.isSemisimple_dualOp⟩

/-- Semisimplicity passes along an equivalence of bimodule categories. -/
theorem isSemisimple_of_equivalence {M N : FinBimodCat k A B} (e : Bicategory.Equivalence M N)
    [IsSemisimple M.carrier] : IsSemisimple N.carrier :=
  have := isEquivalence_of_equivalence e
  IsSemisimple.of_isEquivalence e.hom.toFunctor

end FusionFieldTheory.Separable
