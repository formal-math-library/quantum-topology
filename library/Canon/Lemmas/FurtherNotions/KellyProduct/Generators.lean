/-
A generator of presentable objects has a fully faithful nerve.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Nerve

/-!
# The nerve of a generator

A full functor whose values include a generator of `κ`-presentable objects, of which every object
is a `κ`-filtered colimit, has a fully faithful nerve
(`FurtherNotions.KellyProduct.full_faithful_nerve`).
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace FurtherNotions.KellyProduct

variable {k : Type u} [Field k] {Y : Type u} [SmallCategory Y]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- A full functor whose values include a generator of `κ`-presentable objects, of which every
object is a `κ`-filtered colimit, has a fully faithful nerve. -/
theorem full_faithful_nerve {P : ObjectProperty M} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hP : P.IsCardinalFilteredGenerator κ) (V : Y ⥤ M) [V.Full]
    (hV : ∀ X, P X → ∃ y, Nonempty (V.obj y ≅ X)) : (nerve k V).Full ∧ (nerve k V).Faithful := by
  have hsep {m m' : M} {f g : m ⟶ m'} (h : ∀ y (a : V.obj y ⟶ m), a ≫ f = a ≫ g) : f = g := by
    refine hP.isStrongGenerator.isSeparating f g fun X hX a => ?_
    obtain ⟨y, ⟨e⟩⟩ := hV X hX
    have := h y (e.hom ≫ a)
    rwa [Category.assoc, Category.assoc, cancel_epi] at this
  refine ⟨⟨fun {m m'} η => ?_⟩, ⟨fun {m m' f g} h => hsep fun y a =>
    congrArg (fun t => t.app (op y) a) h⟩⟩
  let η' (y : Y) (a : V.obj y ⟶ m) : V.obj y ⟶ m' := η.app (op y) a
  have hη {y y' : Y} (b : V.obj y ⟶ V.obj y') (a : V.obj y' ⟶ m) : η' y (b ≫ a) = b ≫ η' y' a := by
    obtain ⟨b, rfl⟩ := V.map_surjective b
    exact congrArg (fun t => t a) (η.naturality b.op)
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape m
  choose y e using fun j => hV _ (p.prop_diag_obj j)
  let i (j : J) : V.obj (y j) ≅ p.diag.obj j := (e j).some
  let c : Cocone p.diag :=
    { pt := m'
      ι :=
        { app := fun j => (i j).inv ≫ η' (y j) ((i j).hom ≫ p.ι.app j)
          naturality := fun j j' f => by
            have h := hη ((i j).hom ≫ p.diag.map f ≫ (i j').inv) ((i j').hom ≫ p.ι.app j')
            simp only [Category.assoc, Iso.inv_hom_id_assoc, p.w f] at h
            simp [h] } }
  have hc (j : J) : p.ι.app j ≫ p.isColimit.desc c =
      (i j).inv ≫ η' (y j) ((i j).hom ≫ p.ι.app j) := p.isColimit.fac c j
  have key (y' : Y) (a : V.obj y' ⟶ m) : a ≫ p.isColimit.desc c = η' y' a := by
    refine hP.isStrongGenerator.isSeparating _ _ fun X hX b => ?_
    obtain ⟨z, ⟨e⟩⟩ := hV X hX
    have := hP.le_isCardinalPresentable X hX
    rw [isCardinalPresentable_iff] at this
    obtain ⟨j, d, hd⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit (b ≫ a)
    have h₁ := hη (e.hom ≫ b) a
    have h₂ := hη (e.hom ≫ d ≫ (i j).inv) ((i j).hom ≫ p.ι.app j)
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h₁ h₂ hd
    rw [← cancel_epi e.hom, ← h₁, ← reassoc_of% hd, ← hd, h₂, hc]
  exact ⟨p.isColimit.desc c, NatTrans.ext (funext fun y' => ModuleCat.hom_ext
    (LinearMap.ext fun a => key y'.unop a))⟩

end FurtherNotions.KellyProduct
