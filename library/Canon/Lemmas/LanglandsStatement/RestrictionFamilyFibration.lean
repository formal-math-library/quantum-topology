import Canon.InfinityCat.CoCartesian
import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.RelativeNerveCartesian

/-!
# Families of restrictions with left adjoints

If the restrictions of a diagram over the finite sets have left adjoints, its family is a
coCartesian fibration over the opposite of the surjections whose transports are left adjoints,
hence preserve colimits, and whose fibre over a finite set is the value there.  A map of such
families is, on each fibre, the component of the transformation.  These are the hypotheses under
which a family is a diagram in `Pr^L` (Lurie, *Higher topos theory*, Corollary 5.2.2.5 and
Definition 5.5.3.1).

## Main results

* `LanglandsStatement.isCoCartesianFibration_restrictionFamily_proj`: the fibration.
* `LanglandsStatement.preservesSmallColimits_restrictionFamily_transport`: its transports.
* `LanglandsStatement.exists_iso_fibre_restrictionFamily`: its fibres.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsStatement

open InfinityCat InfinityCat.Monadicity
open Export (relativeNerve)

variable {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}} (hD : ∀ I, Quasicategory (D.obj I))

include hD

/-- The opposite values of a diagram of quasicategories are quasicategories. -/
theorem quasicategory_opDiagram_obj (I : SurjectionIndex.{u}) :
    Quasicategory ((D ⋙ opFunctor).obj I) :=
  have := hD I
  SSet.JoyalHorn.quasicategory_op

/-- The projection of the family is an inner fibration. -/
theorem innerFibration_restrictionFamily_proj : InnerFibration (restrictionFamily.proj D) :=
  have := innerFibration_proj (D ⋙ opFunctor) (quasicategory_opDiagram_obj hD)
  SSet.JoyalHorn.innerFibration_op

/-- **The family is a coCartesian fibration** when the restrictions have left adjoints. -/
theorem isCoCartesianFibration_restrictionFamily_proj
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D.obj J, hD J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
        Nonempty (InfinityCat.Adjunction l
          (ObjectProperty.homMk (D.map f) :
            (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj J, hD J⟩))) :
    IsCoCartesianFibration (restrictionFamily.proj D) :=
  isCoCartesianFibration_op_proj_of_adjunction (quasicategory_opDiagram_obj hD) fun f => by
    obtain ⟨l, ⟨a⟩⟩ := hl f
    exact ⟨qcatOpMap l, ⟨a.op⟩⟩

/-- The family has Cartesian lifts, given by the restrictions. -/
theorem exists_cartesian_edge_restrictionFamily (y : (restrictionFamily D) _⦋0⦌)
    (g : (surjectionBase.{u}) _⦋1⦌)
    (hg : (surjectionBase.{u}).δ 0 g = (restrictionFamily.proj D).app _ y) :
    ∃ e : (restrictionFamily D) _⦋1⦌, (restrictionFamily D).δ 0 e = y ∧
      (restrictionFamily.proj D).app _ e = g ∧
        SSet.IsCartesianEdge (restrictionFamily.proj D) e := by
  have hq := isCoCartesianFibration_proj_comp (F := D ⋙ opFunctor)
    (quasicategory_opDiagram_obj hD) (𝟙 (nerve SurjectionIndex.{u}))
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  obtain ⟨e, he₁, hep, he⟩ := hq.2 y g (by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h)
  refine ⟨opObjEquiv.symm e, ?_, congrArg opObjEquiv.symm hep, ?_⟩
  · change (relativeNerve (D ⋙ opFunctor)).op.δ 0 (opObjEquiv.symm e) = _
    rw [op_δ]
    exact congrArg opObjEquiv.symm he₁
  · refine isCartesianEdge_op_of_isCoCartesianEdge ?_
    rw [Category.comp_id] at he
    exact he

/-- **The transports of the family preserve small colimits.** -/
theorem preservesSmallColimits_restrictionFamily_transport
    (s t : (surjectionBase.{u}) _⦋0⦌) (f : Edge s t)
    (hC : Quasicategory (fibre (restrictionFamily.proj D) s : SSet.{u + 1}))
    (hC' : Quasicategory (fibre (restrictionFamily.proj D) t : SSet.{u + 1}))
    (T : (fibre (restrictionFamily.proj D) s : SSet.{u + 1}) ⟶ fibre (restrictionFamily.proj D) t)
    (hT : IsAssociatedFunctor (restrictionFamily.proj D) f T) :
    SSet.PreservesSmallColimits.{w} T :=
  have := innerFibration_restrictionFamily_proj hD
  preservesSmallColimits_associatedFunctor f hC hC' T hT fun y hy =>
    exists_cartesian_edge_restrictionFamily hD y f.edge (f.tgt_eq.trans hy.symm)

omit hD

variable (D)

/-- The value at a finite set as a part of the family. -/
noncomputable def restrictionValue (I : SurjectionIndex.{u}) :
    D.obj I ⟶ restrictionFamily D :=
  opFunctorCompOpFunctorIso.inv.app (D.obj I) ≫ opFunctor.map (valueIncl (D ⋙ opFunctor) I)

/-- The value lies over its finite set. -/
theorem restrictionValue_proj (I : SurjectionIndex.{u}) :
    restrictionValue D I ≫ restrictionFamily.proj D =
      SSet.const (opObjEquiv.symm (objVertex I)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((opFunctor.map_comp _ _).symm.trans
    (congrArg opFunctor.map (valueIncl_proj (F := D ⋙ opFunctor) I)))).trans rfl)

/-- The value maps injectively. -/
theorem mono_restrictionValue (I : SurjectionIndex.{u}) : Mono (restrictionValue D I) := by
  have : Mono (valueIncl (D ⋙ opFunctor) I) := by
    have h : valueToFibre (D ⋙ opFunctor) (𝟙 (nerve SurjectionIndex.{u})) I ≫
        (fibre (Export.relativeNerve.proj (D ⋙ opFunctor) ≫ 𝟙 _) _).ι =
          valueIncl (D ⋙ opFunctor) I := Subcomplex.lift_ι _ _
    have : IsIso (valueToFibre (D ⋙ opFunctor) (𝟙 (nerve SurjectionIndex.{u})) I) :=
      (fibreValueIso (D ⋙ opFunctor) (𝟙 _) I).isIso_hom
    rw [← h]
    infer_instance
  have : opFunctor.{u + 1}.PreservesMonomorphisms :=
    inferInstanceAs opEquivalence.functor.PreservesMonomorphisms
  have : Mono (opFunctor.map (valueIncl (D ⋙ opFunctor) I)) := inferInstance
  exact mono_comp' (inferInstance : Mono (opFunctorCompOpFunctorIso.inv.app (D.obj I))) this

/-- The fibre over a finite set is the image of the value. -/
theorem range_restrictionValue (I : SurjectionIndex.{u}) :
    Subcomplex.range (restrictionValue D I) =
      fibre (restrictionFamily.proj D) (opObjEquiv.symm (objVertex I)) := by
  refine le_antisymm (range_le_fibre _ _ _ (restrictionValue_proj D I)) ?_
  rintro ⟨k⟩ x ⟨φ, hφ⟩
  let a : (relativeNerve (D ⋙ opFunctor)).obj (op k) := opObjEquiv x
  have ha : SSet.yonedaEquiv.symm a ≫ Export.relativeNerve.proj (D ⋙ opFunctor) =
      SSet.const (objVertex I) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine (congrArg opObjEquiv hφ).symm.trans ?_
    exact congrArg (fun g : k ⟶ ⦋0⦌ => (nerve SurjectionIndex.{u}).map g.op (objVertex I))
      (Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (SSet.yonedaEquiv.symm a) ha
  refine ⟨(opFunctorCompOpFunctorIso.app (D.obj I)).hom.app _
    (opObjEquiv.symm (SSet.yonedaEquiv v)), ?_⟩
  refine (congrArg ((opFunctor.map (valueIncl (D ⋙ opFunctor) I)).app _) ?_).trans
    (congrArg opObjEquiv.symm ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ a))))
  rfl

/-- **The fibre of the family over a finite set is the value there.** -/
theorem exists_iso_fibre_restrictionFamily (I : SurjectionIndex.{u}) :
    ∃ e : D.obj I ≅ (fibre (restrictionFamily.proj D) (opObjEquiv.symm (objVertex I)) :
      SSet.{u + 1}), e.hom ≫ (fibre (restrictionFamily.proj D) _).ι = restrictionValue D I := by
  have := mono_restrictionValue D I
  refine ⟨asIso (Subcomplex.toRange (restrictionValue D I)) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (range_restrictionValue D I)), ?_⟩
  rfl

/-- A map of families is, on a value, the component of the transformation. -/
theorem restrictionValue_map {D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}} (α : D ⟶ D')
    (I : SurjectionIndex.{u}) :
    restrictionValue D I ≫ restrictionFamilyMap α = α.app I ≫ restrictionValue D' I :=
  (Category.assoc _ _ _).trans ((congrArg (opFunctorCompOpFunctorIso.inv.app (D.obj I) ≫ ·)
    ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map
      (valueIncl_nerveMapNat (Functor.whiskerRight α opFunctor) I)).trans
        (opFunctor.map_comp _ _)))).trans
      (NatTrans.naturality_assoc opFunctorCompOpFunctorIso.inv (α.app I) _).symm)

end LanglandsStatement
