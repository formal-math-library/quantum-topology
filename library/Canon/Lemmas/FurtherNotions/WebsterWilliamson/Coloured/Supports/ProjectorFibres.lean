import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FibreCharts

/-!
# The fibres of the stacks of projectors

The variety of systems of projectors over an algebra is a product of the algebra with the variety
over the ground ring. So the charts of the stack of a web with projectors are products of the
charts of the stack of the web with a fixed smooth algebra.

## Main results

* `WebsterWilliamson.BlockProjector.bijective_baseChange`: the varieties over two rings.
* `WebsterWilliamson.Web.hasSmoothFibres_projectorAdjunction`: the charts.
-/

open CategoryTheory TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace WebsterWilliamson

namespace BlockProjector

variable {N : ℕ} {E : Type} {b : E → Fin N → Fin N} {D : E → Set (Fin N)} {A C : Type} [CommRing A]
  [CommRing C] [Algebra A C]

/-- A map to the universal ring over an algebra is bijective if its source has the universal
property of a product. -/
theorem bijective_of_comp_eq_lift {T : Type} [CommRing T] [Algebra A T] [Algebra C T]
    [IsScalarTower A C T] {f : T →ₐ[C] UniversalRing b D C} {i : UniversalRing b D A →ₐ[A] T}
    (hfi : (f.restrictScalars A).comp i = lift A (universal b D C))
    (hT : ∀ h : T →ₐ[C] T, (h.restrictScalars A).comp i = i → h = .id C T) :
    Function.Bijective f := by
  let g : UniversalRing b D C →ₐ[C] T := lift C fun x ↦ (universal b D A x).map i.toRingHom
  have hg (x) : (universal b D C x).map g.toRingHom = (universal b D A x).map i.toRingHom :=
    map_lift_universal _ x
  have h₁ (x) : (universal b D C x).map (f.comp g).toRingHom = universal b D C x :=
    calc
      _ = ((universal b D C x).map g.toRingHom).map f.toRingHom := rfl
      _ = (universal b D A x).map ((f.restrictScalars A).comp i).toRingHom := by rw [hg]; rfl
      _ = _ := by rw [hfi, map_lift_universal]
  have h₂ (x) : (universal b D A x).map (((g.comp f).restrictScalars A).comp i).toRingHom =
      (universal b D A x).map i.toRingHom :=
    calc
      _ = ((universal b D A x).map ((f.restrictScalars A).comp i).toRingHom).map g.toRingHom := rfl
      _ = _ := by rw [hfi, map_lift_universal, hg]
  exact (AlgEquiv.ofAlgHom f g (hom_ext h₁) (hT _ (hom_ext h₂))).bijective

variable (b D A C) in
/-- The varieties of projectors over two rings. -/
theorem bijective_baseChange : Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId C _)
    (lift A (universal b D C)) fun _ _ ↦ .all _ _ : C ⊗[A] UniversalRing b D A →ₐ[C] _) :=
  bijective_of_comp_eq_lift (T := C ⊗[A] UniversalRing b D A) (i := includeRight) (by ext; simp)
    fun h hh ↦ Algebra.TensorProduct.ext (by ext) hh

end BlockProjector

namespace Web

open QuotientStack Equations

variable {N : ℕ} {W : Web N} {D : W.Edge → Set (Fin N)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [Finite W.Edge]

/-- The charts of the stack with projectors are products with a fixed smooth algebra. -/
theorem hasSmoothFibres_projectorAdjunction :
    HasSmoothFibres (W.projectorAdjunction D k F) := fun q ↦ by
  have h : Algebra.FormallySmooth F (BlockProjector.UniversalRing W.edge D F) :=
    BlockProjector.formallySmooth_universalRing W.edge D F
  have : Algebra.FinitePresentation F (BlockProjector.UniversalRing W.edge D F) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let e := AlgEquiv.ofBijective _ (BlockProjector.bijective_baseChange W.edge D F q.ring)
  refine ⟨BlockProjector.UniversalRing W.edge D F, _, _, ⟨h, this⟩, e.toRingEquiv, fun a ↦ ?_⟩
  rw [counit_projectorAdjunction]
  exact e.commutes a

/-- The maps of charts do not involve the Frobenius. -/
theorem power_counit_projectorAdjunction (q : Chart (W.stack k) F) :
    ((W.projectorAdjunction D k F).counit.app q).power = 0 := by
  rw [counit_projectorAdjunction]
  rfl

end Web

end WebsterWilliamson
