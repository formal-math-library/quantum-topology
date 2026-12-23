/-
Monoidal functors to vector spaces that are braided up to the signs of a parity.
-/
import Canon.Lemmas.TensorCat.SignTwist
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Super fibre functors

A super fibre functor of a braided linear monoidal category is a monoidal functor to vector
spaces together with a monoidal involution of the identity functor, the parity, such that the
braiding corrected by the sign of two odd parts becomes the exchange of tensor factors.

* `FurtherProofs.EmergentFermions.IsSuperFibre`: this notion.
* `FurtherProofs.EmergentFermions.IsSuperFibre.comp`: the composite with a faithful braided
  functor along which the parity lifts.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v₁ v₂ u₁ u₂

namespace FurtherProofs.EmergentFermions

variable (k : Type w) [Field k]

/-- The monoidal functor `V` to vector spaces and the involution `π` of the identity functor form
a super fibre functor. -/
structure IsSuperFibre {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (V : C ⥤ ModuleCat.{w} k) [V.Monoidal]
    (π : 𝟭 C ⟶ 𝟭 C) : Prop where
  additive : V.Additive
  linear : V.Linear k
  faithful : V.Faithful
  finite : ∀ X, Module.Finite k (V.obj X)
  isMonoidal : NatTrans.IsMonoidal π
  comp_self : π ≫ π = 𝟙 _
  braided : ∀ X Y, Functor.LaxMonoidal.μ V X Y ≫
      V.map (signTwist k (π.app X) (π.app Y) ≫ (β_ X Y).hom) =
    (β_ (V.obj X) (V.obj Y)).hom ≫ Functor.LaxMonoidal.μ V Y X

variable {k} {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

omit [BraidedCategory C] [BraidedCategory D] in
/-- A monoidal functor maps the sign operator of two involutions to the sign operator of the
images. -/
theorem μ_comp_map_signTwist (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] {X Y : C}
    (s : X ⟶ X) (t : Y ⟶ Y) : Functor.LaxMonoidal.μ F X Y ≫ F.map (signTwist k s t) =
      signTwist k (F.map s) (F.map t) ≫ Functor.LaxMonoidal.μ F X Y := by
  rw [signTwist, signTwist]
  have h : F.map (signPoly k (s ▷ Y) (X ◁ t)) = signPoly k (F.map (s ▷ Y)) (F.map (X ◁ t)) := by
    simp only [signPoly, Functor.map_smul, Functor.map_sub, Functor.map_add, Functor.map_comp,
      CategoryTheory.Functor.map_id]
  rw [h]
  exact (signPoly_comp _ (Functor.LaxMonoidal.μ_natural_left F s Y)
    (Functor.LaxMonoidal.μ_natural_right F X t)).symm

/-- A super fibre functor composed with a faithful braided functor along which the parity lifts is
a super fibre functor. -/
theorem IsSuperFibre.comp {V : D ⥤ ModuleCat.{w} k} [V.Monoidal] {π : 𝟭 D ⟶ 𝟭 D}
    (h : IsSuperFibre k V π) (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
    (hF : ∀ X : C, ∃ t : X ⟶ X, F.map t = π.app (F.obj X)) :
    ∃ θ : 𝟭 C ⟶ 𝟭 C, (∀ X, F.map (θ.app X) = π.app (F.obj X)) ∧ IsSuperFibre k (F ⋙ V) θ := by
  choose t ht using hF
  have := h.additive
  have := h.linear
  have := h.faithful
  have := h.isMonoidal
  have hsq : ∀ X : D, π.app X ≫ π.app X = 𝟙 X := fun X => congr($(h.comp_self).app X)
  let θ : 𝟭 C ⟶ 𝟭 C :=
    { app := t
      naturality := fun X Y f => F.map_injective (by
        change F.map (f ≫ t Y) = F.map (t X ≫ f)
        rw [F.map_comp, F.map_comp, ht, ht]
        exact π.naturality (F.map f)) }
  refine ⟨θ, ht, inferInstance, inferInstance, inferInstance, fun X => h.finite (F.obj X), ?_, ?_,
    fun X Y => ?_⟩
  · refine ⟨F.map_injective ?_, fun X Y => F.map_injective ?_⟩
    · change F.map (𝟙 _ ≫ t (𝟙_ C)) = F.map (𝟙 _)
      have h1 : π.app (𝟙_ D) = 𝟙 _ :=
        (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.unit (τ := π))
      rw [Category.id_comp, ht, F.map_id, ← cancel_epi (Functor.LaxMonoidal.ε F), Category.comp_id]
      exact (π.naturality (Functor.LaxMonoidal.ε F)).trans (by rw [h1]; exact Category.id_comp _)
    · change F.map (𝟙 _ ≫ t (X ⊗ Y)) = F.map ((t X ⊗ₘ t Y) ≫ 𝟙 _)
      have h1 : π.app (F.obj X ⊗ F.obj Y) = π.app (F.obj X) ⊗ₘ π.app (F.obj Y) :=
        (Category.id_comp _).symm.trans ((NatTrans.IsMonoidal.tensor (τ := π) _ _).trans
          (Category.comp_id _))
      rw [Category.id_comp, Category.comp_id, ht, ← cancel_epi (Functor.LaxMonoidal.μ F X Y),
        ← Functor.LaxMonoidal.μ_natural, ht, ht, ← h1]
      exact π.naturality (Functor.LaxMonoidal.μ F X Y)
  · exact NatTrans.ext (funext fun X => F.map_injective (by
      change F.map (t X ≫ t X) = F.map (𝟙 X)
      rw [F.map_comp, ht, hsq, F.map_id]))
  · change (Functor.LaxMonoidal.μ V (F.obj X) (F.obj Y) ≫ V.map (Functor.LaxMonoidal.μ F X Y)) ≫
        V.map (F.map (signTwist k (t X) (t Y) ≫ (β_ X Y).hom)) =
      (β_ (V.obj (F.obj X)) (V.obj (F.obj Y))).hom ≫ Functor.LaxMonoidal.μ V (F.obj Y) (F.obj X) ≫
        V.map (Functor.LaxMonoidal.μ F Y X)
    rw [Category.assoc, ← V.map_comp, F.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ F X Y),
      μ_comp_map_signTwist, ht, ht, Category.assoc, Functor.LaxBraided.braided,
      ← Category.assoc (signTwist k _ _), V.map_comp, ← Category.assoc, h.braided, Category.assoc]

end FurtherProofs.EmergentFermions
