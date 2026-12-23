import Canon.CategoryTheory.Monoidal.FibreFunctor

/-!
# A natural endomorphism that is a derivation for a product of fibres

Let the structure maps `μ` of a monoidal functor to vector spaces carry one restriction of the
classes of a family to another, the first being surjective. A natural endomorphism `c` of the
functor is a derivation as soon as some map of the classes restricts to `c ⊗ 1 + 1 ⊗ c` on one
side and to `c` on the other, as the action of an additive Chern class does. The unit is then
killed for free.

## Main results

* `LanglandsSatake.app_unit_eq_zero_of_leibniz`: the Leibniz rule kills the unit.
* `LanglandsSatake.isMonoidalDerivation_of_restrictions`: the derivation.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] {c : F ⟶ F}

/-- An endomorphism with the Leibniz rule kills the unit. -/
theorem app_unit_eq_zero_of_leibniz
    (h : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
      (c.app (X ⊗ Y)).hom ((Functor.LaxMonoidal.μ F X Y).hom (x ⊗ₜ[k] y)) =
        (Functor.LaxMonoidal.μ F X Y).hom ((c.app X).hom x ⊗ₜ[k] y) +
          (Functor.LaxMonoidal.μ F X Y).hom (x ⊗ₜ[k] (c.app Y).hom y)) :
    (c.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε F).hom (1 : k)) = 0 := by
  set v := (Functor.LaxMonoidal.ε F).hom (1 : k) with hv
  let L := (F.map (λ_ (𝟙_ C)).hom).hom
  let m := (Functor.LaxMonoidal.μ F (𝟙_ C) (𝟙_ C)).hom
  have hl : ∀ x : F.obj (𝟙_ C), L (m (v ⊗ₜ[k] x)) = x := fun x => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Functor.LaxMonoidal.left_unitality F (𝟙_ C))) ((1 : k) ⊗ₜ[k] x)
    exact this.symm.trans (one_smul k x)
  have hr : ∀ x : F.obj (𝟙_ C), L (m (x ⊗ₜ[k] v)) = x := fun x => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Functor.LaxMonoidal.right_unitality F (𝟙_ C))) (x ⊗ₜ[k] (1 : k))
    rw [← unitors_equal] at this
    exact this.symm.trans (one_smul k x)
  have hn : L ((c.app (𝟙_ C ⊗ 𝟙_ C)).hom (m (v ⊗ₜ[k] v))) = (c.app (𝟙_ C)).hom v :=
    ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.naturality (λ_ (𝟙_ C)).hom))
      (m (v ⊗ₜ[k] v))).symm).trans (congrArg (c.app (𝟙_ C)).hom (hl v))
  rw [h, map_add, hl, hr] at hn
  exact left_eq_add.1 hn.symm

/-- **The derivation.** If for all `X` and `Y` some classes map onto `F X ⊗ F Y` by `R₁` with
`R₁ ≫ μ` the other restriction, and some map of classes restricts to `c ⊗ 1 + 1 ⊗ c` and to `c`,
then `c` is a derivation. -/
theorem isMonoidalDerivation_of_restrictions
    (h : ∀ X Y : C, ∃ (Γ : ModuleCat.{u} k) (R₁ : Γ ⟶ F.obj X ⊗ F.obj Y)
      (R₀ : Γ ⟶ F.obj (X ⊗ Y)) (g : Γ ⟶ Γ), Epi R₁ ∧ R₁ ≫ Functor.LaxMonoidal.μ F X Y = R₀ ∧
        g ≫ R₁ = R₁ ≫ (c.app X ▷ F.obj Y + F.obj X ◁ c.app Y) ∧
          g ≫ R₀ = R₀ ≫ c.app (X ⊗ Y)) :
    F.IsMonoidalDerivation c := by
  have key : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
      (c.app (X ⊗ Y)).hom ((Functor.LaxMonoidal.μ F X Y).hom (x ⊗ₜ[k] y)) =
        (Functor.LaxMonoidal.μ F X Y).hom ((c.app X).hom x ⊗ₜ[k] y) +
          (Functor.LaxMonoidal.μ F X Y).hom (x ⊗ₜ[k] (c.app Y).hom y) := by
    intro X Y x y
    obtain ⟨Γ, R₁, R₀, g, hR, h₀, h₁, h₂⟩ := h X Y
    subst h₀
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, cancel_epi] at h₂
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂) (x ⊗ₜ[k] y)).symm.trans
      (map_add (Functor.LaxMonoidal.μ F X Y).hom _ _)
  exact ⟨app_unit_eq_zero_of_leibniz key, key⟩

end LanglandsSatake

end
