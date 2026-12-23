/-
The bar family resolves the family.
-/
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.SplitCones
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Bar resolutions of families of sections

Let `r : M ⟶ A` be an inner fibration between two coCartesian fibrations over the nerve of a
category and `l` a bar lift of a family `ev : N(Δᵒᵖ) ⊗ L ⟶ M`.  The end of `l` is a family, in the
parameter, of augmented simplicial objects of sections, and at each parameter its cone is a
colimit cocone in the sections over the image of `ev` there: at every interval it is a split
augmented simplicial object in one fibre (compare Lurie, *Higher algebra*, Proposition 4.7.3.14).

## Main definitions and results

* `InfinityCat.BarWedge.barFamily l`: the family of augmented simplicial objects.
* `InfinityCat.BarWedge.barCocone l ℓ`: its cone at a parameter.
* `InfinityCat.BarWedge.IsBarLift.isColimitCocone`: the cone is a colimit cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The constant family at the vertex of a map. -/
theorem curry_fst_comp_const {K T X : SSet.{u}} (π : K ⟶ X) :
    MonoidalClosed.curry (fst K T ≫ π) = SSet.const (homVertexEquiv K X π) := by
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

namespace BarWedge

open relativeCones

variable {A M L : SSet.{u}} {r : M ⟶ A} {ev : NDelta.{u} 1 ⊗ L ⟶ M} {l : Δ[1] ⊗ Shape L ⟶ M}

/-- The family of augmented simplicial objects of a bar lift. -/
def barFamily (l : Δ[1] ⊗ Shape L ⟶ M) :
    nerve AugBotDelta.{u}ᵒᵖ ⊗ L ⟶ (ihom (NDelta.{u} 1)).obj M :=
  MonoidalClosed.curry (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l)

/-- The cone of a bar lift at a parameter. -/
def barCocone (l : Δ[1] ⊗ Shape L ⟶ M) (ℓ : L _⦋0⦌) :
    NDelta.{u} 1 ⊗ Δ[1] ⟶ (ihom (NDelta.{u} 1)).obj M :=
  lift AugBotDelta.cocone (SSet.const ℓ) ≫ barFamily l

/-- The image of a family at a parameter. -/
abbrev imageAt (r : M ⟶ A) (ev : NDelta.{u} 1 ⊗ L ⟶ M) (ℓ : L _⦋0⦌) : NDelta.{u} 1 ⟶ A :=
  lift (𝟙 _) (SSet.const ℓ) ≫ ev ≫ r

/-- At the end, a bar lift is the family at the augmentation. -/
theorem IsBarLift.atAugmentation_end (hl : IsBarLift r ev l) :
    atAugmentation L ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = ev := by
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (atAugmentation L), ← lift_whiskerLeft_assoc, hl.at_augmentation,
    lift_snd_assoc, Category.id_comp]

/-- The family lies over the image of the family it resolves. -/
theorem IsBarLift.uncurry_barFamily_comp (hl : IsBarLift r ev l) :
    MonoidalClosed.uncurry (barFamily l) ≫ r = NDelta.{u} 1 ◁ snd _ _ ≫ ev ≫ r := by
  rw [barFamily, MonoidalClosed.uncurry_curry, Category.assoc, hl.comp_map, ← Category.assoc,
    end_inclusion]

/-- The cone ends at the family. -/
theorem IsBarLift.ι₁_barCocone (hl : IsBarLift r ev l) (ℓ : L _⦋0⦌) :
    ι₁ ≫ barCocone l ℓ =
      SSet.const (homVertexEquiv (NDelta.{u} 1) M (lift (𝟙 _) (SSet.const ℓ) ≫ ev)) := by
  rw [barCocone, ← Category.assoc, comp_lift, AugBotDelta.ι₁_cocone, comp_const, barFamily,
    ← MonoidalClosed.curry_natural_left]
  refine Eq.trans ?_ (curry_fst_comp_const _)
  refine congrArg MonoidalClosed.curry ?_
  rw [← reassoc_of% show (NDelta.{u} 1 ◁ (SSet.const ℓ : NDelta.{u} 1 ⟶ L)) =
      fst _ _ ≫ lift (𝟙 _) (SSet.const ℓ) by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]]
  conv_rhs => rw [← hl.atAugmentation_end]
  ext d ⟨x, y⟩
  rfl

/-- **The bar resolution.**  At every parameter the cone of a bar lift is a colimit cocone in the
sections over the image. -/
theorem IsBarLift.isColimitCocone [Quasicategory A] [Quasicategory M] [InnerFibration r]
    {E : Type u} [Category.{0} E] {π : A ⟶ nerve E} (hπ : IsCoCartesianFibration π)
    (hq : IsCoCartesianFibration (r ≫ π)) (hl : IsBarLift r ev l) (ℓ : L _⦋0⦌)
    (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (sections r (imageAt r ev ℓ) : SSet.{u}))
    (hh : h ≫ (sections r (imageAt r ev ℓ)).ι = barCocone l ℓ)
    (x : (sections r (imageAt r ev ℓ) : SSet.{u}) _⦋0⦌)
    (hx : x.1 = homVertexEquiv (NDelta.{u} 1) M (lift (𝟙 _) (SSet.const ℓ) ≫ ev)) :
    IsColimitCocone h x := by
  refine isColimitCocone_sections ?_ fun k z hz hza => ?_
  · rw [← cancel_mono (sections r (imageAt r ev ℓ)).ι, Category.assoc, hh, hl.ι₁_barCocone,
      SSet.const_comp]
    exact congrArg SSet.const hx.symm
  · obtain ⟨X, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective k
    obtain ⟨D, hDr, hD⟩ := hl.exists_split X ℓ
    refine isInitialOver_toDiagrams_of_split_comp hπ hq D hDr z ?_ ?_
    · rw [hz, hD, hh, barCocone, MonoidalClosed.uncurry_natural_left, barFamily,
        MonoidalClosed.uncurry_curry]
      ext d y
      rfl
    · rw [hza, hx, Equiv.symm_apply_apply]
      refine Eq.trans ?_ (congrArg (fun φ : nerve AugBotDelta.{u}ᵒᵖ ⟶ M =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (op AugBotDelta.augmentation))) hD).symm
      exact (congrArg (fun φ : NDelta.{u} 1 ⊗ L ⟶ M => φ.app (op ⦋0⦌)
        ((nerveEquiv.symm X, (SSet.const ℓ : NDelta.{u} 1 ⟶ L).app (op ⦋0⦌) (nerveEquiv.symm X)) :
          (NDelta.{u} 1 ⊗ L) _⦋0⦌)) hl.atAugmentation_end).symm.trans rfl

end BarWedge

end InfinityCat
