import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint

/-!
# Left adjoints of cones on families of restrictions

A cone `α_I : C ⟶ D I` on a diagram over the finite sets gives a map from the constant family to
the family of restrictions.  It is a map of Cartesian fibrations, so left adjoints of the `α_I`
give a left adjoint relative to the base (Lurie, *Higher algebra*, Proposition 7.3.2.6).  For the
pullbacks from local systems this is the first clause of spectral localisation.

## Main results

* `InfinityCat.exists_adjunction_comp_iso`: an adjunction moved along an isomorphism.
* `LanglandsStatement.exists_isRelativeLeftAdjoint_restrictionFamilyCone`: the left adjoint.
* `LanglandsStatement.exists_isRelativeLeftAdjoint_forgetPullback`: the case of local systems.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry

namespace InfinityCat

/-- An adjunction followed by an isomorphism, with the same unit. -/
theorem exists_adjunction_comp_iso {C D D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (e : D'.obj ≅ D.obj) :
    ∃ a : Adjunction (ObjectProperty.homMk (F.hom ≫ e.inv) : C ⟶ D')
      (ObjectProperty.homMk (e.hom ≫ G.hom)), a.unit = adj.unit := by
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := adj.left_triangle
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := adj.right_triangle
  refine ⟨{ unit := adj.unit
            counit := e.hom ▷ Δ[1] ≫ adj.counit ≫ e.inv
            ι₀_unit := adj.ι₀_unit
            ι₁_unit := ?_
            ι₀_counit := ?_
            ι₁_counit := ?_
            left_triangle := ⟨σ ≫ e.inv, ?_, ?_, ?_⟩
            right_triangle := ⟨e.hom ▷ Δ[2] ≫ τ, ?_, ?_, ?_⟩ }, rfl⟩
  all_goals simp [adj.ι₁_unit, reassoc_of% adj.ι₀_counit, reassoc_of% adj.ι₁_counit, ι₀_comp_assoc,
    ι₁_comp_assoc, reassoc_of% hσ₂, reassoc_of% hσ₀, reassoc_of% hσ₁, reassoc_of% whisker_exchange,
    hτ₂, hτ₀, hτ₁]

end InfinityCat

namespace LanglandsStatement

open InfinityCat

/-- **The left adjoint relative to the base of a cone on a family of restrictions.** -/
theorem exists_isRelativeLeftAdjoint_restrictionFamilyCone
    {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}} (hD : ∀ I, Quasicategory (D.obj I))
    {C : SSet.{u + 1}} (hC : Quasicategory C) (α : (Functor.const _).obj C ⟶ D)
    (hα : ∀ I, ∃ l : (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨C, hC⟩,
      Nonempty (InfinityCat.Adjunction l
        (ObjectProperty.homMk (α.app I) : (⟨C, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩))) :
    ∃ (_ : (C ⊗ surjectionBase.{u}).Quasicategory) (_ : (restrictionFamily D).Quasicategory)
      (P : (⟨restrictionFamily D, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨C ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint (restrictionFamily.proj D) (snd C surjectionBase.{u})
        (ObjectProperty.homMk (restrictionFamilyCone α)) P := by
  have hCop : C.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  have hG : ∀ I, Quasicategory ((D ⋙ opFunctor).obj I) := fun I =>
    have := hD I
    SSet.JoyalHorn.quasicategory_op
  let α' : (Functor.const _).obj C.op ⟶ D ⋙ opFunctor :=
    { app := fun I => opFunctor.map (α.app I)
      naturality := fun I J f => by
        change 𝟙 _ ≫ opFunctor.map (α.app J) = opFunctor.map (α.app I) ≫ opFunctor.map (D.map f)
        rw [Category.id_comp, ← opFunctor.map_comp, ← α.naturality]
        simp }
  have hCN : (C.op ⊗ nerve SurjectionIndex.{u}).Quasicategory :=
    quasicategory_tensorObj _ _
  have hR : (Export.relativeNerve (D ⋙ opFunctor)).Quasicategory :=
    have := Monadicity.innerFibration_proj (F := D ⋙ opFunctor) hG
    quasicategory_of_innerFibration (Export.relativeNerve.proj (D ⋙ opFunctor))
  obtain ⟨g, hg, adj, -, hc⟩ := exists_adjunction_relativeNerveCone hG α' fun I => by
    obtain ⟨l, ⟨a⟩⟩ := hα I
    exact ⟨qcatOpMap l, ⟨a.op⟩⟩
  have hB : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  have hCB : (C ⊗ surjectionBase.{u}).Quasicategory := quasicategory_tensorObj _ _
  have hRop : (restrictionFamily D).Quasicategory := SSet.JoyalHorn.quasicategory_op
  let e : (C ⊗ surjectionBase.{u} : SSet.{u + 1}) ≅ (C.op ⊗ nerve SurjectionIndex.{u}).op :=
    whiskerRightIso (opFunctorCompOpFunctorIso.app C).symm _ ≪≫
      asIso (opTensor C.op (nerve SurjectionIndex.{u}))
  obtain ⟨a, ha⟩ := InfinityCat.exists_adjunction_comp_iso
    (D' := ⟨C ⊗ surjectionBase.{u}, hCB⟩) adj.op e
  have hq : e.hom ≫ opFunctor.map (snd C.op (nerve SurjectionIndex.{u})) =
      snd C surjectionBase.{u} := rfl
  have hR' : restrictionFamilyCone α = e.hom ≫ opFunctor.map (relativeNerveCone α') :=
    (Category.assoc _ _ _).symm
  refine ⟨hCB, hRop, ObjectProperty.homMk (opFunctor.map g.hom ≫ e.inv), ?_, ?_, ?_⟩
  · exact restrictionFamilyCone_proj α
  · rw [← hq]
    exact (Category.assoc _ _ _).trans ((congrArg _ (e.inv_hom_id_assoc _)).trans
      ((opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map hg)))
  · have hR'' : (ObjectProperty.homMk (restrictionFamilyCone α) :
        (⟨C ⊗ surjectionBase.{u}, hCB⟩ : SSet.QCat.{u + 1}) ⟶ ⟨restrictionFamily D, hRop⟩) =
        ObjectProperty.homMk (e.hom ≫ opFunctor.map (relativeNerveCone α')) :=
      ObjectProperty.hom_ext _ hR'
    refine hR'' ▸ ⟨a, ?_⟩
    rw [ha]
    exact (Category.assoc _ _ _).trans ((congrArg _ ((opFunctor.map_comp _ _).symm.trans
      ((congrArg opFunctor.map hc).trans (opFunctor.map_comp _ _)))).trans
        ((reassoc_of% opStdFamily_fst _ ⦋1⦌) _))

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- The first clause of spectral localisation, from the left adjoints of the single pullbacks
`QCoh (Maps(X_dR, W)) ⟶ QCoh (Maps(X_dR, W) × (X^I)_dR)`. -/
theorem exists_isRelativeLeftAdjoint_forgetPullback
    (hLS : Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (hD : ∀ I, Quasicategory ((sheavesWithTuples X W).obj I))
    (hpull : ∀ I, ∃ l : (⟨(sheavesWithTuples X W).obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}), hLS⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk
        (Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier))))) :
    ∃ (_ : ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}).Quasicategory)
      (_ : (restrictionFamily (sheavesWithTuples X W)).Quasicategory)
      (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint (restrictionFamily.proj (sheavesWithTuples X W))
        (snd (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X W)) P :=
  exists_isRelativeLeftAdjoint_restrictionFamilyCone hD hLS (forgetConeTransformation X W) hpull

end LanglandsStatement
