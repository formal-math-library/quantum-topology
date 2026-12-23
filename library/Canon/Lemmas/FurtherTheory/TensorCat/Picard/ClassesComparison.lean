/-
The classes of invertible module categories and the objects of the Picard categorical group.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidPresentation
import Canon.TensorCat.Picard.ClassesGroup

/-!
# Two forms of the Picard group

* `FurtherTheory.mk_mul_mk`: the class of a product of module categories is the product of the
  classes.
* `FurtherTheory.exists_mulEquiv_picardGroup`: the group of classes of invertible module
  categories is the group of isomorphism classes of objects of the Picard categorical group.
-/

noncomputable section

namespace FurtherTheory

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory ModuleGroupoid

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

attribute [local instance] PicardClasses.group

/-- Multiplication of classes is the product of module categories. -/
theorem mk_mul_mk [IsSemisimple C.carrier]
    {M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible }} (c : Product M.1 N.1 Q.1) :
    PicardClasses.mk M * PicardClasses.mk N = PicardClasses.mk Q :=
  PicardClasses.toSubgroup_bijective.1 (((Equiv.ofBijective _
    PicardClasses.toSubgroup_bijective).apply_symm_apply _).trans
      (Subtype.ext (Units.ext (PicardClosure.bimodClassOf_product c).symm)))

/-- **The group of classes of invertible module categories is that of the Picard categorical
group.** -/
theorem exists_mulEquiv_picardGroup [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] :
    ∃ φ : PicardClasses k C ≃* PicardGroup k C,
      ∀ M : { M : SemisimpleModuleCat k C // M.IsInvertible }, φ (PicardClasses.mk M) =
        toSkeleton (⟨M.1, M.2⟩ : PicardGroupoid k C) := by
  let ψ (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) : PicardGroupoid k C :=
    ⟨M.1, M.2⟩
  have hψ (M N) : toSkeleton (ψ M) = toSkeleton (ψ N) ↔ M.1.IsEquivalent N.1 := by
    refine toSkeleton_eq_toSkeleton_iff.trans (Iff.trans ⟨fun ⟨e⟩ => ⟨e.hom.hom⟩, fun ⟨f⟩ => ?_⟩
      nonempty_hom_iff)
    have g : ψ M ⟶ ψ N := ObjectProperty.homMk f
    exact ⟨asIso g⟩
  let φ : PicardClasses k C → PicardGroup k C :=
    Quot.lift (fun M => toSkeleton (ψ M)) fun M N h => (hψ M N).2 h
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · induction x using Quot.ind with | _ M => ?_
      induction y using Quot.ind with | _ N => ?_
      exact Quot.sound ((hψ M N).1 h)
    · obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
      exact ⟨Quot.mk _ ⟨X.obj, X.property⟩, rfl⟩
  refine ⟨MulEquiv.mk (Equiv.ofBijective φ hφ) fun x y => ?_, fun M => rfl⟩
  induction x using Quot.ind with | _ M => ?_
  induction y using Quot.ind with | _ N => ?_
  obtain ⟨P, ⟨c⟩⟩ := exists_product M.1 N.1
  let Q : { M : SemisimpleModuleCat k C // M.IsInvertible } :=
    ⟨P, PicardClosure.isInvertible_product_of_fusion c M.2 N.2⟩
  refine (congrArg φ (mk_mul_mk (Q := Q) c)).trans ?_
  obtain ⟨e⟩ := nonempty_iso_of_product (M := M.1) (N := N.1) (P := P) c
  exact (toSkeleton_eq_toSkeleton_iff.2 ⟨((invertible k C).isoMk e).symm⟩).trans
    (Skeleton.toSkeleton_tensorObj (ψ M) (ψ N))

end FurtherTheory

end
