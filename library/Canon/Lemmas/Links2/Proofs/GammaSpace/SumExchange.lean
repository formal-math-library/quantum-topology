import Canon.Lemmas.Links2.GammaCategory.Exchange
import Canon.Lemmas.Links2.GammaCategory.UnderlyingSum
import Canon.Lemmas.Links2.Proofs.GammaSpace.Exchange

/-!
# The exchange in the Γ-space of a symmetric monoidal groupoid

The nerves of the groupoids of sum diagrams in a symmetric monoidal groupoid form a Γ-space. If the
exchange in this Γ-space is trivial, the exchange of every object of the groupoid with itself is the
identity.

## Main results

* `Published2.SumDiagram.braiding_self_of_hasTrivialExchange`: the same for the Γ-category of a
  symmetric monoidal category.
* `Published2.GammaSpace.braiding_self_of_hasTrivialExchange`: the statement for Γ-spaces.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat

namespace Published2.SumDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

open Published3.GammaCategory in
/-- If the exchange of two equal objects is trivial in the Γ-category of sum diagrams, it is trivial
in the symmetric monoidal category. -/
theorem braiding_self_of_hasTrivialExchange (H : HasTrivialExchange (gammaCategory C)) (x : C) :
    (β_ x x).hom = 𝟙 (x ⊗ x) := by
  obtain ⟨x, rfl⟩ := (Functor.bijective_obj (underlying C)).2 x
  obtain ⟨W, u, i, j, h₀, h₁, h₂⟩ := H x
  have e {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d) :
      ((elements {0}).pre c).pre swap = (elements {0}).pre d := by
    subst h
    rfl
  have key {c d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (h : swap ≫ c = d) :
      u.1 ((elements {0}).pre c) ≫ eqToHom (congrArg (SumDiagram.obj W) (e h)) =
        (underlying C).map (swapImage h u) := by
    rw [swapImage, Functor.map_comp, eqToHom_map]
    rfl
  have h := (braiding_eq_tensorHom u isSum_fold (e swap_fst) (e swap_snd) (e swap_fold)
    ((key swap_fold).trans ((congrArg _ h₂).trans ((underlying C).map_id _)))).trans
      (congrArg₂ (· ⊗ₘ ·) ((key swap_fst).trans (congrArg _ h₀))
        ((key swap_snd).trans (congrArg _ h₁)))
  let i' := (underlying C).mapIso i
  let j' := (underlying C).mapIso j
  have h' : (β_ _ _).hom = (i'.hom ≫ j'.inv) ⊗ₘ (j'.hom ≫ i'.inv) :=
    h.trans (congrArg₂ (· ⊗ₘ ·) ((underlying C).map_comp _ _) ((underlying C).map_comp _ _))
  rw [← cancel_epi (i'.hom ⊗ₘ j'.hom), BraidedCategory.braiding_naturality, h',
    tensorHom_comp_tensorHom]
  simp

/-- The sum diagrams in a symmetric monoidal groupoid form a groupoid. -/
@[implicit_reducible]
noncomputable def sumGroupoid (D : Type u) [Groupoid.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (m : ℕ) : Groupoid (SumDiagram D m) where
  inv {X Y} f := ⟨fun S => Groupoid.inv (f.1 S),
    (congrArg Groupoid.inv f.2.1).trans (by rw [Groupoid.inv_eq_inv, inv_eqToHom]),
    fun {S T U} h => by
      rw [← cancel_epi (f.1 S ⊗ₘ f.1 T), ← Category.assoc, ← f.2.2, Category.assoc,
        Groupoid.comp_inv, Category.comp_id, tensorHom_comp_tensorHom_assoc, Groupoid.comp_inv,
        Groupoid.comp_inv, id_tensorHom_id, Category.id_comp]⟩
  inv_comp f := Subtype.ext (funext fun S => Groupoid.inv_comp (f.1 S))
  comp_inv f := Subtype.ext (funext fun S => Groupoid.comp_inv (f.1 S))

end Published2.SumDiagram

namespace Published2.GammaSpace

open CobordismGeneral Published3.GammaCategory SumDiagram

section

variable (D : Type u) [Groupoid.{v} D]

/-- A groupoid as a small one. -/
@[implicit_reducible]
def smallGroupoid : Groupoid (AsSmall.{0} D) where
  inv f := ⟨Groupoid.inv f.down⟩
  inv_comp f := ULift.ext _ _ (Groupoid.inv_comp f.down)
  comp_inv f := ULift.ext _ _ (Groupoid.comp_inv f.down)

attribute [local instance] smallGroupoid

/-- The nerve of a groupoid is that of the small groupoid. -/
private def toSmall : nerve D ⟶ nerve (AsSmall.{0} D) where
  app _ := ↾fun F => F ⋙ AsSmall.up

/-- The edge groupoid of the nerve of a groupoid maps to the groupoid. -/
noncomputable def edgesToGroupoid : EdgeGroupoid (nerve D) ⥤ D :=
  edgeLift (toSmall D) ⋙ AsSmall.down

instance : (edgesToGroupoid D).EssSurj where
  mem_essImage x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (edgeUnit_comp_nerveMap_edgeLift
      (toSmall D)) (.op (.mk 0))) (ComposableArrows.mk₀ x)
    exact ⟨_, ⟨eqToIso <|
      congrArg (fun F : ComposableArrows (AsSmall.{0} D) 0 => ULift.down (F.obj 0)) h⟩⟩

/-- The functor from the edge groupoid of the nerve to the groupoid is natural. -/
theorem edgeMap_comp_edgesToGroupoid {D E : Type u} [Groupoid.{v} D] [Groupoid.{v} E] (F : D ⥤ E) :
    edgeMap (nerveMap F) ⋙ edgesToGroupoid E = edgesToGroupoid D ⋙ F := by
  have h := (edgeLift_comp (nerveMap F) (toSmall E)).symm.trans
    (edgeLift_comp_nerveMap (toSmall D) (AsSmall.down ⋙ F ⋙ AsSmall.up))
  exact congrArg (· ⋙ AsSmall.down) h

end

attribute [local instance] sumGroupoid

/-- **The exchange in the Γ-space of a symmetric monoidal groupoid.** If it is trivial, the exchange
of two equal objects of the groupoid is the identity. -/
theorem braiding_self_of_hasTrivialExchange {D : Type u} [Groupoid.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (H : HasTrivialExchange (edges (gammaCategory D ⋙ nerveFunctor)))
    (x : D) : (β_ x x).hom = 𝟙 (x ⊗ x) := by
  let φ (m : ℕ) : gammaLevel (edges (gammaCategory D ⋙ nerveFunctor)) m ⥤
      gammaLevel (gammaCategory D) m := edgesToGroupoid (SumDiagram D m)
  have : (φ 1).EssSurj := inferInstanceAs (edgesToGroupoid (SumDiagram D 1)).EssSurj
  exact SumDiagram.braiding_self_of_hasTrivialExchange
    (H.map φ fun {m k} f => edgeMap_comp_edgesToGroupoid (D := SumDiagram D m)
      (E := SumDiagram D k) (push f)) x

end Published2.GammaSpace
