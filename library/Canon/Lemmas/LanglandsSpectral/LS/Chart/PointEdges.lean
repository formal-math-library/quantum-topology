import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.ProductDescent
import Canon.Lemmas.LanglandsSpectral.LS.Chart.EdgeFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Chart.EdgeTransports
import Canon.Lemmas.LanglandsSpectral.LS.SplitPieces
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Injectivity of families of edges at one parameter

For a family of maps indexed by one point, restriction to the end is injective on components when
transports along the map are unique on components. A left fibration is local along the vertex of
an initial object, so for families over the objects under `t` injectivity at `t` is enough.

## Main results

* `LanglandsSpectral.edgeInjective_of_transports`
* `LanglandsSpectral.edgeInjective_under_of_transports`
* `LanglandsSpectral.π₀_mk_eq_of_splitAugment`: split extensions over their algebra.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat DerivedGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (leftFibrations edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- One parameter. -/
abbrev VertexShape : Type (u + 1) := AsSmall.{u + 1} (Discrete PUnit.{1})

variable (hW : leftFibrations W.hom)

include hW

/-- **A family at one parameter is injective at the end when transports along its map are
unique.** -/
theorem edgeInjective_of_transports (F : VertexShape.{u} ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1)
    (h : ∀ (x x' : (algebraFibre W ((F.obj (AsSmall.up.obj ⟨PUnit.unit⟩)).obj 0)) _⦋0⦌)
      (y : (algebraFibre W ((F.obj (AsSmall.up.obj ⟨PUnit.unit⟩)).obj 1)) _⦋0⦌),
      Transports (resolvedClass ((F.obj (AsSmall.up.obj ⟨PUnit.unit⟩)).map
        (homOfLE (Fin.zero_le (1 : Fin 2))))) x y →
      Transports (resolvedClass ((F.obj (AsSmall.up.obj ⟨PUnit.unit⟩)).map
        (homOfLE (Fin.zero_le (1 : Fin 2))))) x' y →
      SSet.π₀.mk x = SSet.π₀.mk x') :
    EdgeInjective W F := by
  have := animatedAlgebras.quasicategory k
  let l : VertexShape.{u} := AsSmall.up.obj ⟨PUnit.unit⟩
  let D := F.obj l
  let E := nerve (AsSmall.{u + 1} (Fin 2))
  let v : Fin 2 → E _⦋0⦌ := fun j => ComposableArrows.mk₀ (AsSmall.up.obj j)
  have hsub : ∀ n, Subsingleton ((nerve VertexShape.{u}).obj n) := fun n =>
    ⟨fun a b => CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  let i : ∀ A : SSet.{u + 1}, A ≅ A ⊗ nerve VertexShape.{u} := fun A =>
    { hom := lift (𝟙 A) (SSet.const (ComposableArrows.mk₀ l))
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => (hsub n).elim _ _) }
  refine (injectiveAlong_iff_of_commSq (g := (i E).hom) (g' := (i Δ[0]).hom)
    (j := (shapeVertex (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ E))
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [i, E])
        (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => (hsub n).elim _ _))
    (resolvedFamily_at F l) (mapOver.isWeakEquivalence_precomp_iso _ _ _)
    (mapOver.isWeakEquivalence_precomp_iso _ _ _)).2 ?_
  have := hW.kanComplex_mapOver (resolvedDiagram D)
  intro x x' hxx
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective x'
  have h₀ : (resolvedDiagram D).app _ (v 0) = resolvedPoint (D.obj 0) := resolvedDiagram_app D 0
  have h₁ : (resolvedDiagram D).app _ (v 1) = resolvedPoint (D.obj 1) := resolvedDiagram_app D 1
  let e : SSet.Edge (v 0) (v 1) :=
    nerve.edgeMk ((AsSmall.up : Fin 2 ⥤ AsSmall.{u + 1} (Fin 2)).map
      (homOfLE (Fin.zero_le (1 : Fin 2))))
  have he : edgeClass ((e.map (resolvedDiagram D)).ofEq h₀ h₁) =
      resolvedClass (D.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    rw [← edgeClass_resolved]
    refine congrArg edgeClass (SSet.Edge.ext ?_)
    exact congrArg (fun y => (toAnimated k).app _
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _ y))
      (ComposableArrows.ext₁ rfl rfl
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  have ht : ∀ z, Transports (resolvedClass (D.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
      ((mapOver.evalTo W.hom h₀).app _ z) ((mapOver.evalTo W.hom h₁).app _ z) := fun z =>
    he ▸ transports_evalTo (W := W) (resolvedDiagram D) e h₀ h₁ z
  have hev : SSet.π₀.mk ((mapOver.evalTo W.hom h₁).app _ z) =
      SSet.π₀.mk ((mapOver.evalTo W.hom h₁).app _ z') := by
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, mapOver.evalTo, SSet.mapπ₀_comp_apply,
      SSet.mapπ₀_comp_apply]
    refine congrArg _ ?_
    have key : ∀ {X : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k}
        (hX : shapeVertex (1 : Fin 2) ≫ resolvedDiagram D = X),
        SSet.mapπ₀ (mapOver.precomp (shapeVertex (1 : Fin 2)) hX W.hom) (SSet.π₀.mk z) =
          SSet.mapπ₀ (mapOver.precomp (shapeVertex (1 : Fin 2)) hX W.hom) (SSet.π₀.mk z') := by
      rintro _ rfl
      exact hxx
    exact key _
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW (resolvedPoint (D.obj 1))
  have hx' := (ht z').congr hW rfl hev.symm
  have h0 := h _ _ _ (ht z) hx'
  exact (mapOver.isWeakEquivalence_evalTo hW h₀
    (leftAnodyne_const_mk₀ fun j => ⟨homOfLE (Fin.zero_le j)⟩)).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ z).trans (h0.trans (SSet.mapπ₀_mk _ z').symm))

/-- **Over the objects under `t` injectivity at `t` is enough.** -/
theorem edgeInjective_under_of_transports {C : Type (u + 1)} [Category.{u + 1} C] {t : C}
    (F : Under t ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1)
    (h : ∀ (x x' : (algebraFibre W ((F.obj (Under.mk (𝟙 t))).obj 0)) _⦋0⦌)
      (y : (algebraFibre W ((F.obj (Under.mk (𝟙 t))).obj 1)) _⦋0⦌),
      Transports (resolvedClass ((F.obj (Under.mk (𝟙 t))).map
        (homOfLE (Fin.zero_le (1 : Fin 2))))) x y →
      Transports (resolvedClass ((F.obj (Under.mk (𝟙 t))).map
        (homOfLE (Fin.zero_le (1 : Fin 2))))) x' y →
      SSet.π₀.mk x = SSet.π₀.mk x') :
    EdgeInjective W F := by
  let H : VertexShape.{u} ⥤ Under t := (Functor.const _).obj (Under.mk (𝟙 t))
  let R : Under t ⥤ VertexShape.{u} := (Functor.const _).obj (AsSmall.up.obj ⟨PUnit.unit⟩)
  have hR : H ⋙ R = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  let ε : R ⋙ H ⟶ 𝟭 (Under t) :=
    { app e := (Under.mkIdInitial (X := t)).to e
      naturality _ _ _ := (Under.mkIdInitial (X := t)).hom_ext _ _ }
  have ha : SSet.leftAnodyne (nerveMap H) :=
    leftAnodyne_nerveMap_of_coreflection hR ε fun _ => (Under.mkIdInitial (X := t)).hom_ext _ _
  have := mono_nerveMap_of_retraction hR
  have := animatedAlgebras.quasicategory k
  refine (edgeInjective_iff_of_isLocalOver hW H (fun G =>
    SSet.isLocalAlong_whiskerRight_of_forall_vertex hW _ _ fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ha hW) F).2 ?_
  exact edgeInjective_of_transports hW (H ⋙ F) h

/-- **Points over `T ⊕ N[n]` with transports to one point over `T` are in one component.** -/
theorem π₀_mk_eq_of_splitAugment {n : ℤ} (hinj : InjectiveOnShift W n) (T : Type u) [CommRing T]
    [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N]
    [IsCentralScalar T N] [IsScalarTower k T N]
    (x x' : (algebraFibre W (squareZeroShift k T N n)) _⦋0⦌)
    (y : (algebraFibre W (CommDGAlgCat.ofAlgebra k T)) _⦋0⦌)
    (hx : Transports (resolvedClass (splitAugment k T N n)) x y)
    (hx' : Transports (resolvedClass (splitAugment k T N n)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  let p := commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann
  let q := quotientAugment k T N n
  have : IsIso (resolvedClass q) := isIso_resolvedClass_of_bijective
    (fun i hi => splitSquareZero_quotient_discrete k T N n i hi.ne)
    (fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hx)
    q (quotientAugment_bijective k T N n)
  rw [← commQuotientMap_quotientAugment, resolvedClass_comp] at hx hx'
  obtain ⟨y₁, hy₁⟩ := Transports.exists_right hW (resolvedClass p) x
  obtain ⟨y₂, hy₂⟩ := Transports.exists_right hW (resolvedClass p) x'
  have h₁ := (hy₁.div' hW hx rfl).inv hW (IsIso.hom_inv_id (resolvedClass q))
  have h₂ := (hy₂.div' hW hx' rfl).inv hW (IsIso.hom_inv_id (resolvedClass q))
  exact hinj T N x x' y₁ hy₁ (hy₂.congr hW rfl (h₂.π₀_mk_eq hW h₁))

end LanglandsSpectral

end
