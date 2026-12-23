import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroProducts
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.MonoLocal
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Maps along which loci of algebras are local

A locus of algebras is local along a map of simplicial sets over animated algebras as soon as its
property passes from the algebras of components under the vertices of the source to those under
the vertices of the target.  If the property passes to finite products of algebras, this applies
to the inclusion of the factors of a finite product of animated algebras in the product cone.

## Main results

* `FurtherTheory.AlgebraLocus.isLocalAlong`: locality of a locus.
* `FurtherTheory.AlgebraLocus.isLocalAlong_factors`: locality at finite products.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace FurtherTheory.AlgebraLocus

variable {k : Type u} [CommRing k] {P : CommAlgCat.{u} k → Prop}
  {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- A locus is local along a map along which its property passes from the vertices of the source
to those of the target. -/
theorem isLocalAlong {T T' : Over (animatedAlgebras k)} (g : T ⟶ T')
    (h : (∀ v : T.left _⦋0⦌, P (piZeroObj (T.hom.app (op ⦋0⦌) v))) →
      ∀ v : T'.left _⦋0⦌, P (piZeroObj (T'.hom.app (op ⦋0⦌) v))) :
    IsLocalAlong g (algebraLocus P hP).obj := by
  have : Mono (algebraLocus P hP).obj.hom := inferInstanceAs (Mono (Subfunctor.ι _))
  refine isLocalAlong_of_mono _ (algebraLocus P hP).property fun φ =>
    ⟨Over.homMk (Subcomplex.lift T'.hom ?_) (Subcomplex.lift_ι _ _)⟩
  rintro d _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  refine h (fun w => ?_) _
  rw [← Over.w φ]
  exact (vertex_mem_fullSubcomplex_iff _).1 (φ.left.app (op ⦋0⦌) w).2

/-- A locus whose property passes to finite products of algebras is local along the inclusion of
the factors of a finite product of animated algebras in the product cone. -/
theorem isLocalAlong_factors
    (hprod : ∀ ⦃n : ℕ⦄ ⦃R : CommAlgCat.{u} k⦄ ⦃S : Fin n → CommAlgCat.{u} k⦄ (g : ∀ i, R ⟶ S i),
      Function.Bijective (fun (r : R) i => (g i).hom r) → (∀ i, P (S i)) → P R)
    {n : ℕ} {F : nerve (WithTerminal (Discrete (ULift.{u + 1} (Fin n))))ᵒᵖ ⟶ animatedAlgebras k}
    {c : Cofan fun i : ULift.{u + 1} (Fin n) => WithTerminal.incl.obj (Discrete.mk i)}
    (hc : c.pt = WithTerminal.star)
    (hF : IsColimitCocone (nerveCocone c ≫ nerveReverse _ ≫ opFunctor.map F)
      (opObjEquiv.symm (F.app _ (nerveEquiv.symm (op c.pt))))) :
    IsLocalAlong (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
      Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F) ⟶
        Over.mk F) (algebraLocus P hP).obj := by
  refine isLocalAlong _ fun h v => ?_
  have hfactor : ∀ i : ULift.{u + 1} (Fin n), P (piZeroObj
      (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i)))))) :=
    fun i => (congrArg (fun t => P (piZeroObj (F.app (op ⦋0⦌) t)))
      (ComposableArrows.ext₀ rfl)).mp (h (nerveEquiv.symm (op (Discrete.mk i))))
  obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨⟨i⟩⟩ | _ := a
  · exact hfactor i
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨L⟩ := nonempty_isLimit_fan_cofanLeg c hF
  have h' := hprod _ (animatedAlgebras.bijective_invariantAlgebra_of_isLimit_fan
    isProductInvariant_componentsFunctor (n := n) (fun i => cofanLeg c F ⟨i⟩)
    ⟨(L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm)).ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩) fun i => hfactor ⟨i⟩
  exact hc ▸ h'

end FurtherTheory.AlgebraLocus

end
