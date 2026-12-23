import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Criteria for a functor to have an adjoint

A unit transformation for `(F, G)` gives an adjunction: its components are universal arrows, so
they give strongly final vertices of the simplicial sets `Gᵒᵖ / c`, and the opposite of the unit
is a section of the arrows out of values of `Gᵒᵖ` with final values.  So `F` has a right adjoint
when every `F / d` has a strongly final vertex, and `G` has a left adjoint when every `c / G` has
a strongly initial vertex (compare Lurie, *Higher topos theory*, Proposition 5.2.4.2).

## Main results

* `InfinityCat.IsLeftAdjoint.nonempty_adjunction`: a unit transformation gives an adjunction.
* `InfinityCat.exists_isLeftAdjoint_of_overObjects`: existence of a right adjoint.
* `InfinityCat.exists_isLeftAdjoint_of_underObjects`: existence of a left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The opposite of the arrow of a universal arrow, among the arrows out of values of `Gᵒᵖ`, is
final over `Cᵒᵖ`. -/
theorem arrowsFrom.isFinalOver_mk_op_unit (u : C.obj ⊗ Δ[1] ⟶ C.obj)
    (hu : IsUnitTransformation F.hom G.hom u)
    (h : ι₀ ≫ opCylinder C.obj ≫ opFunctor.map u = opFunctor.map F.hom ≫ opFunctor.map G.hom)
    (x : C.obj _⦋0⦌) :
    IsFinalOver (arrowsFrom.π (opFunctor.map G.hom))
      ((arrowsFrom.mk (opFunctor.map F.hom) (opCylinder C.obj ≫ opFunctor.map u) h).app _
        (opObjEquiv.symm x)) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory C.obj.op := JoyalHorn.quasicategory_op
  obtain ⟨e, he, hue⟩ := hu.2.2 x
  let U := underObjects G.hom x
  let v : Δ[0] ⟶ U := SSet.yonedaEquiv.symm (underObjects.ofEdge e)
  let a : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}).op := (stdSimplexOpIso 0).inv
  let w : (overObjects (opFunctor.map G.hom) (opObjEquiv.symm x)) _⦋0⦌ :=
    (underObjectsToOverOp G.hom x).app _ (opObjEquiv.symm (underObjects.ofEdge e))
  have hw : IsStronglyFinal w :=
    have := isIso_underObjectsToOverOp G.hom x
    ((isStronglyFinal_iff_isStronglyInitial_op (Y := U.op) _).2
      ((isStronglyInitial_app_iff_of_isIso (opFunctorCompOpFunctorIso.hom.app U) _).1
        (underObjects.isStronglyInitial_of_isUniversalArrow hue))).app_of_isIso
      (φ := underObjectsToOverOp G.hom x)
  have hv : v = SSet.const (underObjects.ofEdge e) := SSet.yonedaEquiv_symm_zero _
  have key : ∀ {Y : SSet.{u}} (y : Y _⦋0⦌),
      SSet.yonedaEquiv (a ≫ opFunctor.map (SSet.const y)) = opObjEquiv.symm y := fun {Y} y =>
    congrArg opObjEquiv.symm
      ((congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => Y.map φ.op y)
        (Subsingleton.elim _ (𝟙 _))).trans (by simp))
  have hw' : SSet.yonedaEquiv.symm w = a ≫ opFunctor.map v ≫ underObjectsToOverOp G.hom x := by
    rw [Equiv.symm_apply_eq, ← Category.assoc, SSet.yonedaEquiv_comp, hv, key]
  let hom := opCylinder C.obj ≫ opFunctor.map u
  let s := arrowsFrom.mk (opFunctor.map F.hom) hom h
  let m := s.app (op ⦋0⦌) (opObjEquiv.symm x)
  have hm' : SSet.yonedaEquiv.symm m = a ≫ opFunctor.map (SSet.const x) ≫ s := by
    rw [Equiv.symm_apply_eq, ← Category.assoc, SSet.yonedaEquiv_comp, key]
  have hsπ : s ≫ arrowsFrom.π (opFunctor.map G.hom) = 𝟙 _ := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, ← Category.assoc, ι₁_opCylinder,
      ← Functor.map_comp, hu.1]
    exact opFunctor.map_id _
  refine arrowsFrom.isFinalOver_of_isStronglyFinal w m
    (congrArg (fun φ : C.obj.op ⟶ C.obj.op => φ.app _ (opObjEquiv.symm x)) hsπ) hw ?_ ?_
  · rw [hw', hm', Category.assoc, Category.assoc, arrowsFrom.mk_base, Category.assoc,
      Category.assoc, underObjectsToOverOp, overObjects.mk_base, ← Functor.map_comp,
      ← Functor.map_comp, hv, const_comp, const_comp, underObjects.base_ofEdge]
  · rw [hw', hm', ← Category.assoc, arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk,
      ← Category.assoc, overObjects.homotopy_comp, underObjectsToOverOp, overObjects.homotopy_comp,
      overObjects.homotopy_mk,
      comp_whiskerRight, Category.assoc, Category.assoc]
    refine congrArg ((a ▷ Δ[1]) ≫ ·) ?_
    rw [← Category.assoc, whiskerRight_opCylinder, ← Category.assoc,
      whiskerRight_opCylinder, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← underObjects.homotopy_comp, Category.comp_id, hv,
      underObjects.homotopy_const_ofEdge, he, Adjunction.snd_component]

/-- **A unit transformation gives an adjunction.** -/
theorem IsLeftAdjoint.nonempty_adjunction (h : IsLeftAdjoint F.hom G.hom) :
    Nonempty (Adjunction F G) := by
  obtain ⟨u, hu⟩ := h
  have h₀ : ι₀ ≫ opCylinder C.obj ≫ opFunctor.map u =
      opFunctor.map F.hom ≫ opFunctor.map G.hom := by
    rw [← Category.assoc, ι₀_opCylinder, ← Functor.map_comp, hu.2.1, Functor.map_comp]
  refine nonempty_adjunction_qcatOpMap_iff.1 (nonempty_adjunction_of_section
    (F := qcatOpMap G) (G := qcatOpMap F)
    (s := arrowsFrom.mk (opFunctor.map F.hom) (opCylinder C.obj ≫ opFunctor.map u) h₀) ?_
    (fun d => ?_) (arrowsFrom.mk_base _ _ _).symm)
  · have e : arrowsFrom.mk (opFunctor.map F.hom) (opCylinder C.obj ≫ opFunctor.map u) h₀ ≫
        arrowsFrom.π (opFunctor.map G.hom) = 𝟙 C.obj.op := by
      rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, ← Category.assoc, ι₁_opCylinder,
        ← Functor.map_comp, hu.1]
      exact opFunctor.map_id _
    exact e
  · exact arrowsFrom.isFinalOver_mk_op_unit u hu h₀ (opObjEquiv d)

/-- A functor `F` for which every `F / d` has a strongly final vertex has a right adjoint. -/
theorem exists_isLeftAdjoint_of_overObjects (F : C ⟶ D)
    (h : ∀ d, ∃ v : (overObjects F.hom d) _⦋0⦌, IsStronglyFinal v) :
    ∃ G : D ⟶ C, IsLeftAdjoint F.hom G.hom := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects F h
  exact ⟨G, adj.isLeftAdjoint⟩

/-- A functor `G` for which every `c / G` has a strongly initial vertex has a left adjoint. -/
theorem exists_isLeftAdjoint_of_underObjects (G : D ⟶ C)
    (h : ∀ c, ∃ v : (underObjects G.hom c) _⦋0⦌, IsStronglyInitial v) :
    ∃ F : C ⟶ D, IsLeftAdjoint F.hom G.hom := by
  obtain ⟨F', hF'⟩ := exists_adjunction_of_overObjects (qcatOpMap G) fun d => by
    exact exists_isStronglyFinal_overObjects_op G.hom _ (h (opObjEquiv d))
  obtain ⟨f, hf⟩ : ∃ f : C.obj ⟶ D.obj, opFunctor.map f = F'.hom :=
    ⟨opEquivalence.fullyFaithfulFunctor.preimage F'.hom,
      opEquivalence.fullyFaithfulFunctor.map_preimage _⟩
  refine ⟨ObjectProperty.homMk f, ?_⟩
  obtain ⟨adj⟩ := (nonempty_adjunction_qcatOpMap_iff (F := ObjectProperty.homMk f) (G := G)).1 (by
    rwa [show qcatOpMap (ObjectProperty.homMk f) = F' from InducedCategory.hom_ext hf])
  exact adj.isLeftAdjoint

end InfinityCat
