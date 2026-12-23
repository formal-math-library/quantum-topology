/-
The universal property of framed tangles with coupons.
-/
import Canon.Lemmas.Homfly.SUNSkein.CouponInduction
import Canon.Lemmas.Homfly.SUNSkein.CouponLift
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# The universal property of framed tangles with coupons

A ribbon functor on the framed tangles and a value for every coupon give a ribbon functor on the
framed tangles with coupons. A ribbon category with an object `X` receives such a functor with value
`X` at the one strand, for all values of the coupons, and it is unique up to exactly one monoidal
isomorphism that is the identity of `X`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB

noncomputable section

universe w v u

namespace TensorCat.WithCoupons

variable {ι : Type w} {dom cod : ι → FT}

/-- The inclusion of the framed tangles is a strict monoidal functor. -/
instance inclusionMonoidal : (inclusion : FT ⥤ WithCoupons dom cod).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact of_whiskerRight (X := inclusion.obj _) (Y := inclusion.obj _) f (inclusion.obj Z)
      μIso_hom_natural_right := fun Z f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact whiskerLeft_of (inclusion.obj Z) (Y := inclusion.obj _) (Z := inclusion.obj _) f
      associativity := fun X Y Z => by
        refine (congrArg₂ _ (id_whiskerRight _ _) (Category.id_comp _)).trans ?_
        refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg ((α_ (inclusion.obj X)
          (inclusion.obj Y) (inclusion.obj Z)).hom ≫ ·)
            ((Category.comp_id _).trans (whiskerLeft_id _ _))).symm)
        exact (Category.comp_id _).symm
      left_unitality := fun X => by
        refine Eq.trans ?_ (congrArg₂ _ (id_whiskerRight _ _) (Category.id_comp _)).symm
        exact (Category.id_comp _).symm
      right_unitality := fun X => by
        refine Eq.trans ?_ (congrArg₂ _ (whiskerLeft_id _ _) (Category.id_comp _)).symm
        exact (Category.id_comp _).symm }

/-- The inclusion of the framed tangles is braided. -/
instance inclusionBraided : (inclusion : FT ⥤ WithCoupons dom cod).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {F G : WithCoupons dom cod ⥤ D} [F.Monoidal] [G.Monoidal]

/-- Morphisms between the values of two monoidal functors that are natural in the framed tangles and
in the coupons and respect tensor products are natural. -/
theorem naturality_of_generators (a : ∀ X, F.obj X ⟶ G.obj X)
    (hof : ∀ {A B : FT} (f : A ⟶ B),
      F.map (inclusion.map f) ≫ a (inclusion.obj B) = a (inclusion.obj A) ≫ G.map (inclusion.map f))
    (hcoupon : ∀ i, F.map (coupon i) ≫ a (inclusion.obj (cod i)) =
      a (inclusion.obj (dom i)) ≫ G.map (coupon i))
    (htensor : ∀ X Y, μ F X Y ≫ a (X ⊗ Y) = (a X ⊗ₘ a Y) ≫ μ G X Y)
    {X Y : WithCoupons dom cod} (f : X ⟶ Y) : F.map f ≫ a Y = a X ≫ G.map f := by
  induction f using hom_induction with
  | of f => exact hof f
  | coupon i => exact hcoupon i
  | comp f g hf hg => rw [F.map_comp, G.map_comp, Category.assoc, hg, reassoc_of% hf]
  | tensor f g hf hg =>
    rw [← cancel_epi (μ F _ _), ← Functor.LaxMonoidal.μ_natural_assoc, htensor,
      reassoc_of% htensor, ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, hf, hg]

omit [G.Monoidal] in
/-- The tensor comparison of a functor after the inclusion. -/
theorem μ_inclusion_comp (X Y : FT) :
    μ ((inclusion : FT ⥤ WithCoupons dom cod) ⋙ F) X Y =
      μ F (inclusion.obj X) (inclusion.obj Y) := by
  rw [Functor.LaxMonoidal.comp_μ]
  exact (congrArg (μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)

omit [G.Monoidal] in
/-- The unit comparison of a functor after the inclusion. -/
theorem ε_inclusion_comp : ε ((inclusion : FT ⥤ WithCoupons dom cod) ⋙ F) = ε F := by
  rw [Functor.LaxMonoidal.comp_ε]
  exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)

/-- A monoidal isomorphism on the framed tangles that respects the values of the coupons is one
on the framed tangles with coupons. -/
def extendIso (α : inclusion ⋙ F ≅ inclusion ⋙ G) [NatTrans.IsMonoidal α.hom]
    (h : ∀ i, F.map (coupon i) ≫ α.hom.app (cod i) = α.hom.app (dom i) ≫ G.map (coupon i)) :
    F ≅ G :=
  NatIso.ofComponents (fun X => α.app (ends X)) fun {_ _} f =>
    naturality_of_generators (fun X => α.hom.app (ends X)) (fun {_ _} f => α.hom.naturality f) h
      (fun X Y => by
        have e := NatTrans.IsMonoidal.tensor (τ := α.hom) (ends X) (ends Y)
        rw [μ_inclusion_comp, μ_inclusion_comp] at e
        exact e) f

instance extendIso_isMonoidal (α : inclusion ⋙ F ≅ inclusion ⋙ G) [NatTrans.IsMonoidal α.hom]
    (h : ∀ i, F.map (coupon i) ≫ α.hom.app (cod i) = α.hom.app (dom i) ≫ G.map (coupon i)) :
    NatTrans.IsMonoidal (extendIso α h).hom where
  unit := by
    have e := NatTrans.IsMonoidal.unit (τ := α.hom)
    rw [ε_inclusion_comp, ε_inclusion_comp] at e
    exact e
  tensor X Y := by
    have e := NatTrans.IsMonoidal.tensor (τ := α.hom) (ends X) (ends Y)
    rw [μ_inclusion_comp, μ_inclusion_comp] at e
    exact e

section Ribbon

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
  (θD : 𝟭 D ≅ 𝟭 D)

/-- **Existence.** A ribbon functor on the framed tangles extends, with any values of the coupons,
to a ribbon functor on the framed tangles with coupons. -/
theorem exists_isRibbonFunctor (F₀ : FT ⥤ D) [F₀.Braided]
    (h : IsRibbonFunctor F₀ FT.twist θD) (t : ∀ i, F₀.obj (dom i) ⟶ F₀.obj (cod i)) :
    ∃ (F : WithCoupons dom cod ⥤ D) (_ : F.Braided), IsRibbonFunctor F twist θD ∧
      ∃ α : inclusion ⋙ F ≅ F₀, NatTrans.IsMonoidal α.hom ∧
        ∀ i, F.map (coupon i) ≫ α.hom.app (cod i) = α.hom.app (dom i) ≫ t i := by
  have hF : ∀ X, F₀.map (FT.twist.hom.app X) = θD.hom.app (F₀.obj X) := h.2.2
  refine ⟨lift F₀ t hF, inferInstance, ⟨isRibbon_twist, h.2.1, fun X => hF (ends X)⟩,
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm),
    ⟨?_, fun X Y => ?_⟩, fun i => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  · rw [ε_inclusion_comp]
    exact Category.comp_id _
  · rw [μ_inclusion_comp]
    exact (Category.comp_id _).trans ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm

/-- **Uniqueness.** Two ribbon functors on the framed tangles with coupons with the same value at
the one strand and with corresponding values of the coupons are isomorphic by exactly one monoidal
isomorphism that is the identity at the strand. -/
theorem existsUnique_monoidal_iso (hθ : IsRibbon θD) {X : D}
    (F G : WithCoupons dom cod ⥤ D) [F.Braided] [G.Braided]
    (hF : F.obj (inclusion.obj (FT.of [true])) = X)
    (hG : G.obj (inclusion.obj (FT.of [true])) = X)
    (rF : PreservesTwist F twist θD) (rG : PreservesTwist G twist θD)
    (h : ∀ α : inclusion ⋙ F ≅ inclusion ⋙ G, NatTrans.IsMonoidal α.hom →
      α.hom.app (FT.of [true]) = eqToHom (hF.trans hG.symm) →
        ∀ i, F.map (coupon i) ≫ α.hom.app (cod i) = α.hom.app (dom i) ≫ G.map (coupon i)) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
      α.hom.app (inclusion.obj (FT.of [true])) = eqToHom (hF.trans hG.symm) := by
  obtain ⟨α, ⟨hα, hα'⟩, hu⟩ := FT.existsUnique_monoidal_iso θD hθ (inclusion ⋙ F) (inclusion ⋙ G)
    hF hG (fun v => rF (inclusion.obj v)) (fun v => rG (inclusion.obj v))
  refine ⟨extendIso α (h α hα hα'), ⟨inferInstance, hα'⟩, fun β hβ => ?_⟩
  have := hβ.1
  have e : Functor.isoWhiskerLeft inclusion β = α := hu _ ⟨inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerLeft inclusion β.hom)), hβ.2⟩
  ext v
  exact congrArg (fun γ : inclusion ⋙ F ≅ inclusion ⋙ G => γ.hom.app (ends v)) e

end Ribbon

end TensorCat.WithCoupons
