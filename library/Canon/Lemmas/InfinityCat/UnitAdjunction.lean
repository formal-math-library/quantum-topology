import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# A unit transformation is the unit of an adjunction

A functor `F` is left adjoint to `G` as soon as there is a unit transformation for the two.  Here
the transformation itself is the unit of an adjunction: another unit differs from it by an
endomorphism of `F`, which is invertible because two universal arrows out of one object are.

## Main results

* `InfinityCat.IsUnitTransformation.exists_adjunction`: the adjunction with the given unit.
* `InfinityCat.isUnitTransformation_iff_exists_adjunction`: unit transformations are the units of
  adjunctions.
-/

universe w v u

open CategoryTheory

namespace InfinityCat

section Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {c : a ⟶ b} {e : b ⟶ a} (adj : c ⊣ e)

/-- The unit of an adjunction followed by an automorphism of the left adjoint is the unit of an
adjunction. -/
theorem exists_adjunction_unit_comp_whiskerRight (g : c ⟶ c) [IsIso g] :
    ∃ adj' : c ⊣ e, adj'.unit = adj.unit ≫ g ▷ e := by
  refine ⟨{ unit := adj.unit ≫ g ▷ e, counit := e ◁ inv g ≫ adj.counit,
            left_triangle := ?_, right_triangle := ?_ }, rfl⟩
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ c ⊗≫ (g ▷ (e ≫ c) ≫ c ◁ (e ◁ inv g ≫ adj.counit)) ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ c ≫ (c ≫ e) ◁ inv g) ⊗≫ c ◁ adj.counit ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ inv g ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (inv g ≫ g) ⊗≫ 𝟙 _ := by
        rw [adj.left_triangle]; bicategory
      _ = _ := by
        rw [IsIso.inv_hom_id]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ e ◁ adj.unit ⊗≫ (e ◁ (g ≫ inv g)) ▷ e ⊗≫ adj.counit ▷ e ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]; bicategory
      _ = rightZigzag adj.unit adj.counit := by
        rw [IsIso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
        dsimp only [rightZigzag]; bicategory
      _ = _ := adj.right_triangle

/-- Every 2-morphism from the identity to `c ≫ e` is the unit followed by an endomorphism of the
left adjoint. -/
theorem exists_unit_comp_whiskerRight_eq (τ : 𝟙 a ⟶ c ≫ e) :
    ∃ g : c ⟶ c, adj.unit ≫ g ▷ e = τ := by
  refine ⟨(λ_ c).inv ≫ adj.homEquiv₂.symm τ, ?_⟩
  conv_rhs => rw [← adj.homEquiv₂.apply_symm_apply τ]
  rw [Adjunction.homEquiv₂_apply]
  bicategory

end Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

attribute [local instance] TwoCells.homCategoryQCat

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

open TwoCells in
/-- **A unit transformation is the unit of an adjunction.** -/
theorem IsUnitTransformation.exists_adjunction {u : C.obj ⊗ Δ[1] ⟶ C.obj}
    (hu : IsUnitTransformation F.hom G.hom u) : ∃ adj : Adjunction F G, adj.unit = u := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom := hu.1
  have u₁ : ι₁ ≫ u = (F ≫ G).hom := hu.2.1
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory F G).1
    (IsLeftAdjoint.nonempty_adjunction ⟨u, hu⟩)
  obtain ⟨g, hg⟩ := exists_unit_comp_whiskerRight_eq a (twoCell u u₀ u₁)
  have : IsIso g := by
    refine (isIso_iff_forall_app g).2 fun x => ?_
    obtain ⟨e, he, hue⟩ := hu.2.2 x
    have hx : app (twoCell u u₀ u₁) x = app a.unit x ≫ (HoCat.functor G).map (app g x) :=
      (congrArg (app · x) hg.symm).trans
        ((app_comp _ _ x).trans (congrArg (_ ≫ ·) (app_whiskerRight g G x)))
    have hex : app (twoCell u u₀ u₁) x = Truncated.HomotopyCategory.homMk e.toTruncated := by
      refine (app_twoCell u u₀ u₁ x).trans ?_
      refine congrArg (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext ?_)
      exact he.symm
    obtain ⟨η, hη⟩ := exists_homMk_eq (app a.unit x)
    obtain ⟨γ, hγ⟩ := exists_homMk_eq (app g x)
    obtain ⟨k, hk⟩ := hue.exists_compStruct η
    have hcomp : Truncated.HomotopyCategory.homMk η.toTruncated ≫
        Truncated.HomotopyCategory.homMk (γ.map G.hom).toTruncated =
          Truncated.HomotopyCategory.homMk e.toTruncated := by
      rw [← hex, hx, hη, ← hγ]
      rfl
    have h₁ : Truncated.HomotopyCategory.homMk k.toTruncated ≫ app g x = 𝟙 _ := by
      rw [← hγ]
      exact hue.homMk_comp_eq_id hk ((nonempty_compStruct_iff _ _ _).2 hcomp)
    have h₂ : app g x ≫ Truncated.HomotopyCategory.homMk k.toTruncated = 𝟙 _ := by
      refine ((homotopyAdjunction a).homEquiv (Truncated.HomotopyCategory.mk x) _).injective ?_
      refine (homotopyAdjunction_homEquiv a x _ _).trans
        (Eq.trans ?_ (homotopyAdjunction_homEquiv a x _ _).symm)
      refine ((congrArg (app a.unit x ≫ ·) ((HoCat.functor G).map_comp _ _)).trans
        (Category.assoc _ _ _).symm).trans (Eq.trans ?_ ((congrArg (app a.unit x ≫ ·)
          ((HoCat.functor G).map_id _)).trans (Category.comp_id _)).symm)
      refine (congrArg (· ≫ _) (hx.symm.trans hex)).trans (Eq.trans ?_ hη)
      exact (nonempty_compStruct_iff _ _ _).1 hk
    have hg' : (toHo.map g).app (Truncated.HomotopyCategory.mk x) = app g x := by
      obtain ⟨h, p, q, rfl⟩ := exists_twoCell_eq g
      exact (toHo_twoCell_app h p q x).trans (app_twoCell h p q x).symm
    rw [hg']
    exact ⟨_, h₂, h₁⟩
  obtain ⟨a', ha'⟩ := exists_adjunction_unit_comp_whiskerRight a g
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq a'.counit
  exact ⟨{
    unit := u
    counit := c
    ι₀_unit := u₀
    ι₁_unit := u₁
    ι₀_counit := c₀
    ι₁_counit := c₁
    left_triangle := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
      (by rw [hc, ← hg, ← ha']; exact a'.left_triangle)
    right_triangle := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
      (by rw [hc, ← hg, ← ha']; exact a'.right_triangle) }, rfl⟩

/-- **Unit transformations are the units of adjunctions.** -/
theorem isUnitTransformation_iff_exists_adjunction {u : C.obj ⊗ Δ[1] ⟶ C.obj} :
    IsUnitTransformation F.hom G.hom u ↔ ∃ adj : Adjunction F G, adj.unit = u :=
  ⟨IsUnitTransformation.exists_adjunction, fun ⟨adj, h⟩ => h ▸ adj.isUnitTransformation⟩

end InfinityCat
