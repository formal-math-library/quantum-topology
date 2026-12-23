import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.SuperspaceReplacement

/-!
# Natural transformations give homotopies of maps of superspaces

A functor that carries one involutive automorphism of the identity to another gives a map of
superspaces between the nerves.  A natural transformation between two such functors gives a homotopy
between the maps.

## Main result

* `HigherFusion.IdInvolution.homotopic_superspaceMap`: the homotopy.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace HigherFusion.IdInvolution

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {θ : IdInvolution C}
  {η : IdInvolution D} {F G : C ⥤ D}

/-- A functor that carries one involution to another carries powers to powers. -/
theorem map_pow (hF : ∀ X, F.map (θ.app X) = η.app (F.obj X)) (z : Parity.{max u v}) (X : C) :
    F.map (θ.pow z X) = η.pow z (F.obj X) := by
  unfold pow
  split
  · exact F.map_id X
  · exact hF X

/-- Functors with a natural transformation between them give homotopic maps of superspaces. -/
theorem homotopic_superspaceMap (α : F ⟶ G) (hF : ∀ X, F.map (θ.app X) = η.app (F.obj X))
    (hG : ∀ X, G.map (θ.app X) = η.app (G.obj X)) {W : Superspace.{max u v}} [SSet.KanComplex W.X]
    (w : η.superspace ⟶ W) :
    Superspace.Homotopic (superspaceMap F hF ≫ w) (superspaceMap G hG ≫ w) := by
  let A : Fin 2 ⥤ C ⥤ D := ComposableArrows.mk₁ α
  have hA (z : Parity.{max u v}) (i : Fin 2) (X : C) :
      (A.obj i).map (θ.pow z X) = η.pow z ((A.obj i).obj X) := by
    fin_cases i
    · exact map_pow hF z X
    · exact map_pow hG z X
  let h : θ.superspace.X ⊗ (Δ[1] : SSet.{max u v}) ⟶ η.superspace.X :=
    { app := fun n => ↾fun x =>
        (Functor.prod' (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone.functor x.1 ⋙
          Functor.uncurry.obj A : ComposableArrows D _)
      naturality := fun n m f => by
        ext x
        rfl }
  refine FurtherProofs.homotopic_of_equivariant (h ≫ w.hom)
    (congrArg (· ≫ w.hom) (?_ : SSet.ι₀ ≫ h = (superspaceMap F hF).hom))
    (congrArg (· ≫ w.hom) (?_ : SSet.ι₁ ≫ h = (superspaceMap G hG).hom)) fun n z x s => ?_
  · ext n x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · ext n x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine Eq.trans (congrArg (w.hom.app n) ?_)
      ((isModHom_iff_smulApp _ _ _ w.hom).1 inferInstance n z _)
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg (_ ≫ ·) ((A.obj _).map_comp _ _)).trans ?_
    exact (congrArg (_ ≫ _ ≫ ·) (hA _ _ _)).trans (Category.assoc _ _ _).symm

end HigherFusion.IdInvolution
