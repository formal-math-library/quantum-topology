/-
The symmetric monoidal structure and the central extension of extended surfaces, of the proofs and
official.
-/
import Canon.Lemmas.Links2.Proofs.ExtendedSurface.Category
import Canon.Published2.ExtendedSurface.MaslovExtension

/-!
# The symmetric monoidal category of extended surfaces

The equivalence between the category of extended surfaces of the proofs and the official one
respects disjoint unions, the exchange of two extended surfaces and the endomorphisms of the empty
surface given by the integers. So it is an equivalence of the two central extensions of the bordism
category.

## Main results

* `Published2.Links.ExtendedSurface.officialHom_sumHom`: disjoint unions of morphisms.
* `Published2.Links.ExtendedSurface.map_braidingIso_toOfficial`: the exchange.
* `Published2.Links.ExtendedSurface.map_weightEnd`: the integers as endomorphisms.
* `Published2.Links.ExtendedSurface.exists_equivalence_maslovExtension`: the central extensions.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.ExtendedSurface

open Published2.ExtendedSurface (Hom IsStrict isoOfDiffeo IsIsomorphism isIsomorphism_toHomeomorph
  isStrict_idHom
  isStrict_assocHom bordism_assocHom isStrict_emptySumHom bordism_emptySumHom isStrict_sumEmptyHom
  bordism_sumEmptyHom isStrict_commHom bordism_commHom)
open BordismB (ExtendedBordismB)

attribute [local instance] Published2.ExtendedSurface.category
  Published2.ExtendedSurface.monoidalCategory Published2.ExtendedSurface.symmetricCategory

variable {S T U S' T' : Canon.ExtendedSurface}

/-- The identity between the two disjoint unions of closed surfaces is an isomorphism of extended
surfaces. -/
theorem isIsomorphism_sumRefl (S T : Canon.ExtendedSurface) :
    IsIsomorphism ((equiv.symm S).sum (equiv.symm T)) (equiv.symm (S.disjointUnion T))
      (Bordism.sumRefl S.surface T.surface).toHomeomorph := by
  have h : singularCohomologyB.map ℝ ℝ 1 ⟨Bordism.sumRefl S.surface T.surface,
      (Bordism.sumRefl S.surface T.surface).continuous⟩ = LinearMap.id :=
    singularCohomologyB.map_id ℝ ℝ 1
  refine isIsomorphism_toHomeomorph (Bordism.preserves_sumRefl _ _)
    ((congrArg (Submodule.comap · _) h).trans ((Submodule.comap_id _).trans ?_))
  refine Submodule.ext fun a => and_congr ?_ ?_
  · exact iff_of_eq (congrArg (· ∈ S.lagrangian)
      (otherRealCohomologyEquiv_map (Canon.inlMap : C(S.surface.carrier, _)) a))
  · exact iff_of_eq (congrArg (· ∈ T.lagrangian)
      (otherRealCohomologyEquiv_map (Canon.inrMap : C(T.surface.carrier, _)) a))

/-- The identity between the two empty surfaces is an isomorphism of extended surfaces. -/
theorem isIsomorphism_empty :
    IsIsomorphism .empty (equiv.symm .empty)
      (Diffeomorph.refl (𝓡 2) (BordismB.ClosedOrientedManifold.empty 2).carrier
        ∞).toHomeomorph := by
  have : IsEmpty (equiv.symm .empty).surface.carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
  have := (otherRealCohomologyEquiv (equiv.symm .empty).surface.carrier).toEquiv.subsingleton
  exact isIsomorphism_toHomeomorph (Manifold.Orientation.preserves_diffeomorph_refl _)
    (Subsingleton.elim _ _)

/-- The official disjoint union of two extended surfaces is that of the proofs. -/
def sumIso (S T : Canon.ExtendedSurface) :
    equiv.symm S ⊗ equiv.symm T ≅ equiv.symm (S.disjointUnion T) :=
  isoOfDiffeo (S := (equiv.symm S).sum (equiv.symm T)) (T := equiv.symm (S.disjointUnion T))
    (Bordism.sumRefl S.surface T.surface) (isIsomorphism_sumRefl S T)

/-- The official empty extended surface is that of the proofs. -/
def emptyIso : 𝟙_ BordismB.ExtendedSurface ≅ equiv.symm .empty :=
  isoOfDiffeo (S := .empty) (T := equiv.symm .empty)
    (Diffeomorph.refl (𝓡 2) (BordismB.ClosedOrientedManifold.empty 2).carrier ∞)
    isIsomorphism_empty

/-- Both identifications are strict. -/
theorem isStrict_sumIso (S T : Canon.ExtendedSurface) :
    IsStrict (S := (equiv.symm S).sum (equiv.symm T)) (T := equiv.symm (S.disjointUnion T))
      (sumIso S T).hom :=
  ⟨_, isIsomorphism_sumRefl S T, rfl⟩

/-- The bordism of the identification of the disjoint unions. -/
theorem bordism_sumIso (S T : Canon.ExtendedSurface) :
    Hom.bordism (S := (equiv.symm S).sum (equiv.symm T)) (T := equiv.symm (S.disjointUnion T))
        (sumIso S T).hom =
      BordismB.Hom.ofDiffeo (Bordism.sumRefl S.surface T.surface) (Bordism.preserves_sumRefl _ _) :=
  congrArg Hom.bordism (Published2.ExtendedSurface.of_mappingCylinder
    (S := (equiv.symm S).sum (equiv.symm T)) (T := equiv.symm (S.disjointUnion T)) _ _)

/-- The identification of the empty extended surfaces is strict. -/
theorem isStrict_emptyIso :
    IsStrict (S := .empty) (T := equiv.symm .empty) emptyIso.hom :=
  ⟨_, isIsomorphism_empty, rfl⟩

/-- The bordism of the identification of the empty extended surfaces is the cylinder. -/
theorem bordism_emptyIso : Hom.bordism (S := .empty) (T := equiv.symm .empty) emptyIso.hom =
    BordismB.Hom.id (BordismB.ClosedOrientedManifold.empty 2) :=
  (congrArg Hom.bordism (Published2.ExtendedSurface.of_mappingCylinder
    (S := .empty) (T := equiv.symm .empty) _ _)).trans
    (BordismB.Hom.ofDiffeo_refl (BordismB.ClosedOrientedManifold.empty 2))

/-- **Disjoint unions of morphisms** of the proofs are the official ones. -/
theorem officialHom_sumHom (f : S ⟶ T) (g : S' ⟶ T') :
    (officialHom f ⊗ₘ officialHom g) ≫ (sumIso T T').hom =
      (sumIso S S').hom ≫ officialHom (Canon.ExtendedSurface.sumHom f g) := by
  refine ((isStrict_sumIso T T').comp_right _).trans
    (Eq.trans ?_ ((isStrict_sumIso S S').comp_left _).symm)
  rw [bordism_sumIso, bordism_sumIso]
  exact Hom.ext (Bordism.officialHom_sumHom f.bordism g.bordism) rfl

/-- The morphism of a diffeomorphism that preserves the Lagrangian subspaces is strict. -/
theorem isStrict_officialHom {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hφ : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (h : Canon.ExtendedSurface.PreservesLagrangian φ) :
    IsStrict (S := equiv.symm S) (T := equiv.symm T)
      (officialHom (Canon.ExtendedSurface.ofDiffeomorph φ hφ)) :=
  ⟨φ, (isIsomorphism_iff φ).2 ⟨hφ, h⟩, congrArg Iso.hom (mapIso_isoOfDiffeomorph φ hφ h)⟩

/-- The data of the monoidal structure: the points are the same on both sides. -/
def toOfficialCoreMonoidal : toOfficial.CoreMonoidal where
  εIso := emptyIso
  μIso := sumIso
  μIso_hom_natural_left f Z :=
    (congrArg (fun k => (officialHom f ⊗ₘ k) ≫ (sumIso _ Z).hom) (toOfficial.map_id Z).symm).trans
      (officialHom_sumHom f (𝟙 Z))
  μIso_hom_natural_right Z f :=
    (congrArg (fun k => (k ⊗ₘ officialHom f) ≫ (sumIso Z _).hom) (toOfficial.map_id Z).symm).trans
      (officialHom_sumHom (𝟙 Z) f)
  associativity X Y Z := by
    refine IsStrict.ext (S := ((equiv.symm X).sum (equiv.symm Y)).sum (equiv.symm Z))
      (T := equiv.symm (X.disjointUnion (Y.disjointUnion Z)))
      (((isStrict_sumIso X Y).tensor (isStrict_idHom _)).comp
        ((isStrict_sumIso (X.disjointUnion Y) Z).comp (isStrict_officialHom _
          (Canon.ExtendedSurface.preservesLagrangian_sumAssoc X Y Z))))
      ((isStrict_assocHom _ _ _).comp (((isStrict_idHom _).tensor (isStrict_sumIso Y Z)).comp
        (isStrict_sumIso X (Y.disjointUnion Z)))) ?_
    refine Eq.trans ?_ (((Bordism.toOfficialCoreMonoidal 2).associativity X.toBord Y.toBord
      Z.toBord).trans ?_)
    · exact congrArg₂ (fun a b => (BordismB.Hom.tensor a (BordismB.Hom.id _)).comp
        (BordismB.Hom.comp b _)) (bordism_sumIso X Y) (bordism_sumIso (X.disjointUnion Y) Z)
    · exact (congr (congrArg₂ (fun a b c => BordismB.Hom.comp a ((BordismB.Hom.tensor
        (BordismB.Hom.id _) b).comp c)) (bordism_assocHom (equiv.symm X) (equiv.symm Y)
          (equiv.symm Z)) (bordism_sumIso Y Z)) (bordism_sumIso X (Y.disjointUnion Z))).symm
  left_unitality X := by
    refine IsStrict.ext (S := BordismB.ExtendedSurface.empty.sum (equiv.symm X))
      (T := equiv.symm X) (isStrict_emptySumHom _)
      ((isStrict_emptyIso.tensor (isStrict_idHom _)).comp ((isStrict_sumIso .empty X).comp
        (isStrict_officialHom _ (Canon.ExtendedSurface.preservesLagrangian_emptySum X)))) ?_
    refine (bordism_emptySumHom (equiv.symm X)).trans
      (((Bordism.toOfficialCoreMonoidal 2).left_unitality X.toBord).trans ?_)
    exact (congrArg₂ (fun a b => (BordismB.Hom.tensor a (BordismB.Hom.id _)).comp
      (BordismB.Hom.comp b _)) bordism_emptyIso (bordism_sumIso .empty X)).symm
  right_unitality X := by
    refine IsStrict.ext (S := (equiv.symm X).sum BordismB.ExtendedSurface.empty)
      (T := equiv.symm X) (isStrict_sumEmptyHom _)
      (((isStrict_idHom _).tensor isStrict_emptyIso).comp ((isStrict_sumIso X .empty).comp
        (isStrict_officialHom _ (Canon.ExtendedSurface.preservesLagrangian_sumEmpty X)))) ?_
    refine (bordism_sumEmptyHom (equiv.symm X)).trans
      (((Bordism.toOfficialCoreMonoidal 2).right_unitality X.toBord).trans ?_)
    exact (congrArg₂ (fun a b => (BordismB.Hom.tensor (BordismB.Hom.id _) a).comp
      (BordismB.Hom.comp b _)) bordism_emptyIso (bordism_sumIso X .empty)).symm

/-- Disjoint unions go to disjoint unions. -/
instance monoidal_toOfficial : toOfficial.Monoidal :=
  toOfficialCoreMonoidal.toMonoidal

/-- **The exchange of two extended surfaces** is sent to the official symmetry. -/
theorem map_braidingIso_toOfficial (S T : Canon.ExtendedSurface) :
    Functor.LaxMonoidal.μ toOfficial S T ≫
        toOfficial.map (Canon.ExtendedSurface.braidingIso S T).hom =
      (β_ (toOfficial.obj S) (toOfficial.obj T)).hom ≫ Functor.LaxMonoidal.μ toOfficial T S := by
  refine IsStrict.ext (S := (equiv.symm S).sum (equiv.symm T))
    (T := equiv.symm (T.disjointUnion S)) ((isStrict_sumIso S T).comp (isStrict_officialHom _
      (Canon.ExtendedSurface.preservesLagrangian_sumComm S T)))
    ((isStrict_commHom _ _).comp (isStrict_sumIso T S)) ?_
  refine Eq.trans ?_ ((Bordism.map_braidingIso_toOfficial S.toBord T.toBord).trans ?_)
  · exact congrArg (fun a => BordismB.Hom.comp a _) (bordism_sumIso S T)
  · exact (congrArg₂ BordismB.Hom.comp (bordism_commHom (equiv.symm S) (equiv.symm T))
      (bordism_sumIso T S)).symm

/-- **The category of extended surfaces** of the proofs is equivalent to the official one as a
symmetric monoidal category. -/
instance braided_toOfficial : toOfficial.Braided where
  braided := map_braidingIso_toOfficial

/-- **The integers as endomorphisms** of the empty extended surface are the official ones. -/
theorem map_weightEnd (n : Multiplicative ℤ) :
    Functor.LaxMonoidal.ε toOfficial ≫ toOfficial.map (Canon.ExtendedSurface.weightEnd n) =
      Published2.ExtendedSurface.weightEnd n ≫ Functor.LaxMonoidal.ε toOfficial := by
  refine (isStrict_emptyIso.comp_left _).trans
    (Eq.trans ?_ (isStrict_emptyIso.comp_right _).symm)
  refine Hom.ext ?_ rfl
  rw [bordism_emptyIso]
  exact congrArg (BordismB.Hom.comp _) (Bordism.officialHom_id _)

section MaslovExtension

attribute [local instance] Published2.Bordism.CentralExtension.category
  Published2.Bordism.CentralExtension.monoidalCategory
  Published2.Bordism.CentralExtension.symmetricCategory

/-- **The Maslov extension** of the proofs is the official one: an equivalence of symmetric monoidal
categories carries the one to the other and respects the functors to the bordism category and the
integers. -/
theorem exists_equivalence_maslovExtension :
    ∃ (F : Canon.Bord.maslovExtension.Obj ⥤ Published2.ExtendedSurface.maslovExtension.Obj)
      (_ : F.Braided), F.IsEquivalence ∧
        F ⋙ Published2.ExtendedSurface.maslovExtension.forget =
          Canon.Bord.maslovExtension.forget ⋙ Bordism.toOfficial 2 ∧
        ∀ n, Functor.LaxMonoidal.ε F ≫ F.map (Canon.Bord.maslovExtension.weight n) =
          Published2.ExtendedSurface.maslovExtension.scalar n ≫ Functor.LaxMonoidal.ε F :=
  ⟨toOfficial, braided_toOfficial, isEquivalence_toOfficial, toOfficial_forget, map_weightEnd⟩

end MaslovExtension

end Published2.Links.ExtendedSurface

end
