/-
The oriented bordism category of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Comp
import Canon.Lemmas.Links2.Proofs.Bordism.Sum
import Canon.Other.Proofs.TQFT.BordismCategory
import Mathlib.CategoryTheory.EssentialImage

/-!
# The oriented bordism category

The category `Canon.Bord m` of the proofs and the official bordism category, on the closed oriented
manifolds `BordismB.ClosedOrientedManifold m`, are equivalent as symmetric monoidal categories, in
every dimension.  The equivalence keeps the closed manifolds and the manifolds and collars of the
bordisms.

## Main definitions

* `Published2.Links.Bordism.toOfficial m`: the functor, braided monoidal.

## Main results

* `Published2.Links.Bordism.isEquivalence_toOfficial`: it is an equivalence, a bijection on objects.
* `Published2.Links.Bordism.officialHom_homMk`: it sends the class of a bordism to the class of the
  same bordism.
* `Published2.Links.Bordism.officialHom_ofDiffeomorph`, `officialIso_isoOfDiffeomorph`: it sends the
  mapping cylinder of a diffeomorphism to the official one.
* `Published2.Links.Bordism.officialHom_sumHom`: it sends disjoint unions to disjoint unions.
* `Published2.Links.Bordism.map_braidingIso_toOfficial`: it sends the exchange of two manifolds to
  the official braiding.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open Canon (Bord)
open BordismB (Hom)
open BordismB.ClosedOrientedManifold (ofOther isoOfDiffeo)

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y Z X' Y' : Bord m}

/-- The class of a bordism of the proofs as an official class: that of the same bordism. -/
def officialHom (f : X ⟶ Y) : Hom (ofOther X.manifold) (ofOther Y.manifold) :=
  Quotient.lift (fun W : Canon.Bordism X.manifold Y.manifold => Hom.mk (official W))
    (fun _ _ h => Hom.mk_eq_mk (official_equiv_iff.2 h)) f

/-- The class of a bordism is sent to the class of the same bordism. -/
theorem officialHom_homMk (W : Canon.Bordism X.manifold Y.manifold) :
    officialHom (Bord.homMk W) = Hom.mk (official W) :=
  rfl

/-- The mapping cylinder of a diffeomorphism is sent to the official one. -/
theorem officialHom_ofDiffeomorph
    (f : X.manifold.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.manifold.carrier)
    (hf : Canon.IsOrientationPreserving X.manifold.orientation Y.manifold.orientation f) :
    officialHom (Bord.ofDiffeomorph f hf) =
      Hom.ofDiffeo (M := ofOther X.manifold) (N := ofOther Y.manifold) f
        ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf) :=
  (Hom.mk_eq_mk (ofDiffeo_equiv_official_cylinder f hf)).symm

/-- The identity is sent to the identity. -/
theorem officialHom_id (X : Bord m) : officialHom (𝟙 X) = Hom.id (ofOther X.manifold) :=
  (officialHom_ofDiffeomorph (X := X) (Y := X) (Diffeomorph.refl _ _ _)
    (Canon.isOrientationPreserving_id _)).trans (Hom.ofDiffeo_refl _)

/-- A composite is sent to the composite. -/
theorem officialHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    officialHom (f ≫ g) = (officialHom f).comp (officialHom g) := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨W', rfl⟩ := Bord.homMk_surjective g
  exact (Hom.mk_comp_mk_eq_of_isGluing (isGluing_official_comp W W')).symm

/-- The bordism category of the proofs into the official bordism category. -/
def toOfficial (m : ℕ) : Bord m ⥤ BordismB.ClosedOrientedManifold m where
  obj X := ofOther X.manifold
  map f := officialHom f
  map_id := officialHom_id
  map_comp := officialHom_comp

/-- An object is sent to the same manifold. -/
theorem toOfficial_obj (X : Bord m) : (toOfficial m).obj X = ofOther X.manifold :=
  rfl

/-- The functor is a bijection on objects. -/
theorem bijective_toOfficial_obj : Function.Bijective (toOfficial m).obj :=
  ⟨fun X Y h => by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    exact congrArg Bord.mk (BordismB.ClosedOrientedManifold.otherEquiv.symm.injective h),
    fun M => ⟨{ manifold := M.toOther }, rfl⟩⟩

instance faithful_toOfficial : (toOfficial m).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
    obtain ⟨W', rfl⟩ := Bord.homMk_surjective g
    exact Bord.homMk_sound (official_equiv_iff.1 (Hom.mk_eq_mk_iff.1 h))

instance full_toOfficial : (toOfficial m).Full where
  map_surjective {X Y} f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    exact ⟨Bord.homMk (ofOfficial W), congrArg Hom.mk (official_ofOfficial W)⟩

instance essSurj_toOfficial : (toOfficial m).EssSurj where
  mem_essImage M := ⟨{ manifold := M.toOther }, ⟨Iso.refl M⟩⟩

/-- **The bordism category** of the proofs is equivalent to the official bordism category, in every
dimension. -/
instance isEquivalence_toOfficial : (toOfficial m).IsEquivalence where

/-- The isomorphism of a diffeomorphism is sent to the official one. -/
theorem officialIso_isoOfDiffeomorph
    (f : X.manifold.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y.manifold.carrier)
    (hf : Canon.IsOrientationPreserving X.manifold.orientation Y.manifold.orientation f) :
    (toOfficial m).mapIso (Bord.isoOfDiffeomorph f hf) =
      isoOfDiffeo (M := ofOther X.manifold) (N := ofOther Y.manifold) f
        ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf) :=
  Iso.ext (officialHom_ofDiffeomorph f hf)

/-- Disjoint unions are sent to disjoint unions, up to the identity between the two disjoint unions
of closed manifolds. -/
theorem officialHom_sumHom (f : X ⟶ Y) (g : X' ⟶ Y') :
    ((officialHom f).tensor (officialHom g)).comp
        (Hom.ofDiffeo (sumRefl Y.manifold Y'.manifold) (preserves_sumRefl _ _)) =
      (Hom.ofDiffeo (sumRefl X.manifold X'.manifold) (preserves_sumRefl _ _)).comp
        (officialHom (Bord.sumHom f g)) := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨W', rfl⟩ := Bord.homMk_surjective g
  exact Hom.mk_comp_ofDiffeo_eq (sum_official_equiv W W')

/-- The identities between the two disjoint unions respect the associators. -/
theorem sumRefl_associativity (X Y Z : Canon.ClosedOrientedManifold m)
    (h : (ofOther ((X.disjointUnion Y).disjointUnion Z)).orientation.Preserves
      (ofOther (X.disjointUnion (Y.disjointUnion Z))).orientation
      (Diffeomorph.sumAssoc (𝓡 m) X.carrier ∞ Y.carrier Z.carrier)) :
    ((Hom.ofDiffeo (sumRefl X Y) (preserves_sumRefl X Y)).tensor (Hom.id (ofOther Z))).comp
        ((Hom.ofDiffeo (sumRefl (X.disjointUnion Y) Z) (preserves_sumRefl _ _)).comp
          (Hom.ofDiffeo (M := ofOther ((X.disjointUnion Y).disjointUnion Z))
            (N := ofOther (X.disjointUnion (Y.disjointUnion Z)))
            (Diffeomorph.sumAssoc (𝓡 m) X.carrier ∞ Y.carrier Z.carrier) h)) =
      (Hom.ofDiffeo ((ofOther X).sumAssoc (ofOther Y) (ofOther Z))
          (BordismB.ClosedOrientedManifold.preserves_sumAssoc _ _ _)).comp
        (((Hom.id (ofOther X)).tensor (Hom.ofDiffeo (sumRefl Y Z) (preserves_sumRefl Y Z))).comp
          (Hom.ofDiffeo (sumRefl X (Y.disjointUnion Z)) (preserves_sumRefl _ _))) := by
  rw [← Hom.ofDiffeo_refl, ← Hom.ofDiffeo_refl, Hom.ofDiffeo_tensor_ofDiffeo,
    Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo,
    Hom.ofDiffeo_comp_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro ((x | y) | z) <;> rfl

/-- The identities between the two disjoint unions respect the left unitors. -/
theorem sumRefl_left_unitality (X : Canon.ClosedOrientedManifold m)
    (f : ((Canon.ClosedOrientedManifold.empty m).disjointUnion X).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
    (hf : (ofOther ((Canon.ClosedOrientedManifold.empty m).disjointUnion X)).orientation.Preserves
      (ofOther X).orientation f) (h : ∀ x, f (Sum.inr x) = x) :
    Hom.ofDiffeo (ofOther X).emptySum (BordismB.ClosedOrientedManifold.preserves_emptySum _) =
      ((Hom.id (ofOther (Canon.ClosedOrientedManifold.empty m))).tensor (Hom.id (ofOther X))).comp
        ((Hom.ofDiffeo (sumRefl (Canon.ClosedOrientedManifold.empty m) X)
          (preserves_sumRefl _ _)).comp
          (Hom.ofDiffeo (M := ofOther ((Canon.ClosedOrientedManifold.empty m).disjointUnion X))
            (N := ofOther X) f hf)) := by
  refine Eq.trans ?_ (((congrArg (fun k => Hom.comp k _) (Hom.id_tensor_id _ _)).trans
    (Hom.id_comp _)).trans (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).symm
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro (x | x)
  · exact isEmptyElim x
  · exact (h x).symm

/-- The identities between the two disjoint unions respect the right unitors. -/
theorem sumRefl_right_unitality (X : Canon.ClosedOrientedManifold m)
    (f : (X.disjointUnion (Canon.ClosedOrientedManifold.empty m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
    (hf : (ofOther (X.disjointUnion (Canon.ClosedOrientedManifold.empty m))).orientation.Preserves
      (ofOther X).orientation f) (h : ∀ x, f (Sum.inl x) = x) :
    Hom.ofDiffeo (ofOther X).sumEmpty (BordismB.ClosedOrientedManifold.preserves_sumEmpty _) =
      ((Hom.id (ofOther X)).tensor (Hom.id (ofOther (Canon.ClosedOrientedManifold.empty m)))).comp
        ((Hom.ofDiffeo (sumRefl X (Canon.ClosedOrientedManifold.empty m))
          (preserves_sumRefl _ _)).comp
          (Hom.ofDiffeo (M := ofOther (X.disjointUnion (Canon.ClosedOrientedManifold.empty m)))
            (N := ofOther X) f hf)) := by
  refine Eq.trans ?_ (((congrArg (fun k => Hom.comp k _) (Hom.id_tensor_id _ _)).trans
    (Hom.id_comp _)).trans (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).symm
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro (x | x)
  · exact (h x).symm
  · exact isEmptyElim x

/-- The data of the monoidal structure: the points are the same on both sides. -/
def toOfficialCoreMonoidal (m : ℕ) : (toOfficial m).CoreMonoidal where
  εIso := Iso.refl _
  μIso X X' := isoOfDiffeo (sumRefl X.manifold X'.manifold) (preserves_sumRefl _ _)
  μIso_hom_natural_left {X Y} f Z :=
    (congrArg (fun k => ((officialHom f).tensor k).comp (Hom.ofDiffeo _ (preserves_sumRefl _ _)))
      (officialHom_id Z).symm).trans (officialHom_sumHom f (𝟙 Z))
  μIso_hom_natural_right {X Y} Z f :=
    (congrArg (fun k => (Hom.tensor k (officialHom f)).comp
      (Hom.ofDiffeo _ (preserves_sumRefl _ _))) (officialHom_id Z).symm).trans
        (officialHom_sumHom (𝟙 Z) f)
  associativity X Y Z := by
    have h : (toOfficial m).map (α_ X Y Z).hom = _ := officialHom_ofDiffeomorph _ _
    rw [h]
    exact sumRefl_associativity X.manifold Y.manifold Z.manifold _
  left_unitality X := by
    have h : (toOfficial m).map (λ_ X).hom = _ := officialHom_ofDiffeomorph _ _
    rw [h]
    exact sumRefl_left_unitality X.manifold _ _ fun _ => rfl
  right_unitality X := by
    have h : (toOfficial m).map (ρ_ X).hom = _ := officialHom_ofDiffeomorph _ _
    rw [h]
    exact sumRefl_right_unitality X.manifold _ _ fun _ => rfl

/-- Disjoint unions go to disjoint unions. -/
instance monoidal_toOfficial : (toOfficial m).Monoidal :=
  (toOfficialCoreMonoidal m).toMonoidal

/-- The identities between the two disjoint unions respect the exchange of the two manifolds. -/
theorem sumRefl_braided (X Y : Canon.ClosedOrientedManifold m)
    (h : (ofOther (X.disjointUnion Y)).orientation.Preserves
      (ofOther (Y.disjointUnion X)).orientation
      (Diffeomorph.sumComm (𝓡 m) X.carrier ∞ Y.carrier)) :
    (Hom.ofDiffeo (sumRefl X Y) (preserves_sumRefl X Y)).comp
        (Hom.ofDiffeo (M := ofOther (X.disjointUnion Y)) (N := ofOther (Y.disjointUnion X))
          (Diffeomorph.sumComm (𝓡 m) X.carrier ∞ Y.carrier) h) =
      (Hom.ofDiffeo ((ofOther X).sumComm (ofOther Y))
          (BordismB.ClosedOrientedManifold.preserves_sumComm _ _)).comp
        (Hom.ofDiffeo (sumRefl Y X) (preserves_sumRefl Y X)) := by
  rw [Hom.ofDiffeo_comp_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
  refine Hom.ofDiffeo_congr _ _ ?_
  rintro (x | x) <;> rfl

/-- The exchange of two manifolds is sent to the official braiding. -/
theorem map_braidingIso_toOfficial (X Y : Bord m) :
    (Functor.LaxMonoidal.μ (toOfficial m) X Y) ≫ (toOfficial m).map (Bord.braidingIso X Y).hom =
      (β_ ((toOfficial m).obj X) ((toOfficial m).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (toOfficial m) Y X := by
  have h : (toOfficial m).map (Bord.braidingIso X Y).hom = _ := officialHom_ofDiffeomorph _ _
  rw [h]
  exact sumRefl_braided X.manifold Y.manifold _

/-- **The bordism category** of the proofs is equivalent to the official one as a symmetric monoidal
category. -/
instance braided_toOfficial : (toOfficial m).Braided where
  braided := map_braidingIso_toOfficial

end Published2.Links.Bordism

end
