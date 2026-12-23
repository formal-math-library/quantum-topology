import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.EmbeddingComposition

/-!
# Functors of sites and projective systems with a Frobenius isomorphism

Let functors of sites be compatible with endofunctors of the sites. They induce functors of the
projective systems of sheaves with an isomorphism with their inverse image. This is compatible with
composites.

## Main definitions

* `FurtherNotions.WebsterWilliamson.siteSystemIso`: composites of functors of sites.
-/

open CategoryTheory Functor Opposite RefinedNotions WebsterWilliamson Weil

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B C M : Type*} [Category* A] [Category* B] [Category* C] [Category* M]
  {J : GrothendieckTopology A} {J' : GrothendieckTopology B} {J'' : GrothendieckTopology C}
  {c : A ⥤ A} {c' : B ⥤ B} {c'' : C ⥤ C} [c.IsContinuous J J] [c'.IsContinuous J' J']
  [c''.IsContinuous J'' J'']

/-- An isomorphism that says that a functor of sites commutes with endofunctors of the sites is
given by the morphisms `a`. -/
def IsGivenBy {u : A ⥤ B} [u.IsContinuous J J']
    (α : u.sheafPushforwardContinuous M J J' ⋙ c.sheafPushforwardContinuous M J J ≅
      c'.sheafPushforwardContinuous M J' J' ⋙ u.sheafPushforwardContinuous M J J')
    (a : ∀ q, c'.obj (u.obj q) ⟶ u.obj (c.obj q)) : Prop :=
  ∀ K q, (α.hom.app K).hom.app (op q) = K.obj.map (a q).op

variable {u : A ⥤ B} {v : B ⥤ C} {w : A ⥤ C} [u.IsContinuous J J'] [v.IsContinuous J' J'']
  [w.IsContinuous J J'']
  {α : v.sheafPushforwardContinuous M J' J'' ⋙ c'.sheafPushforwardContinuous M J' J' ≅
    c''.sheafPushforwardContinuous M J'' J'' ⋙ v.sheafPushforwardContinuous M J' J''}
  {a : ∀ q, c''.obj (v.obj q) ⟶ v.obj (c'.obj q)}
  {α' : u.sheafPushforwardContinuous M J J' ⋙ c.sheafPushforwardContinuous M J J ≅
    c'.sheafPushforwardContinuous M J' J' ⋙ u.sheafPushforwardContinuous M J J'}
  {a' : ∀ q, c'.obj (u.obj q) ⟶ u.obj (c.obj q)}
  {β : w.sheafPushforwardContinuous M J J'' ⋙ c.sheafPushforwardContinuous M J J ≅
    c''.sheafPushforwardContinuous M J'' J'' ⋙ w.sheafPushforwardContinuous M J J''}
  {b : ∀ q, c''.obj (w.obj q) ⟶ w.obj (c.obj q)}

/-- A composite of functors of sites that is compatible with endofunctors of the sites gives a
composite of the functors of projective systems. -/
def siteSystemIso (e : w ≅ u ⋙ v) (hα : IsGivenBy α a) (hα' : IsGivenBy α' a')
    (hβ : IsGivenBy β b)
    (h : ∀ q, a (u.obj q) ≫ v.map (a' q) ≫ e.inv.app (c.obj q) = c''.map (e.inv.app q) ≫ b q) :
    mapSystem (w.sheafPushforwardContinuous M J J'') β ≅
      mapSystem (v.sheafPushforwardContinuous M J' J'') α ⋙
        mapSystem (u.sheafPushforwardContinuous M J J') α' :=
  have := isContinuous_comp u v J J' J''
  mapSystemComp (sheafPushforwardContinuousIso e M J J'') fun X ↦ by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦ ?_))
    have h₁ := congr(X.obj.map $(h q).op)
    rw [op_comp, op_comp, op_comp, X.obj.map_comp, X.obj.map_comp, X.obj.map_comp,
      Category.assoc] at h₁
    exact (congrArg₂ (X.obj.map (e.inv.app (c.obj q)).op ≫ · ≫ ·)
      (hα' ((v.sheafPushforwardContinuous M J' J'').obj X) q) (hα X (u.obj q))).trans (h₁.trans
        (congrArg (· ≫ X.obj.map (c''.map (e.inv.app q)).op) (hβ X q)).symm)

end FurtherNotions.WebsterWilliamson
