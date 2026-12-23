/-
The projections of squares between points are equivalences.
-/
import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Second

/-!
# The projections of squares are equivalences

When the endomorphisms of the last object act by equivalences on the points, the squares with a
given first 1-morphism exist and are unique, and the same holds on the other side.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open PathObj
open CoherentSections (isEquivalence_precomp isEquivalence_postcomp)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j : ι}

/-- Every 1-morphism is the first side of a square. -/
theorem fst_surjective (h : (D.left (l := t) (p i)).IsEquivalence) :
    Function.Surjective (PathObj.fst : PathObj D p i j → D.hom i j) := by
  intro x
  obtain ⟨y, ⟨e⟩⟩ := h.2 (D.tensor x (p j))
  exact ⟨⟨x, y, e.inv, e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩, rfl⟩

/-- Every 1-morphism between first sides is the first side of a 1-morphism of squares. -/
theorem PathObj.Hom.fst_surjective
    (h : ∀ x y : D.hom t t, ((D.left (p i)).map x y).IsEquivalence) (x y : PathObj D p i j) :
    Function.Surjective (Hom.fst : Hom x y → (x.fst ⟶ y.fst)) := by
  intro f
  have h₁ := h x.snd y.snd
  have h₂ := isEquivalence_precomp x.isEquivalence (D.tensor (p i) y.snd)
  let Φ := (D.left (p i)).map x.snd y.snd ⋙ precomp _ x.arrow
  exact ⟨⟨f, Φ.objPreimage _, (Φ.objObjPreimageIso _).symm⟩, rfl⟩

/-- Forgetting squares is an equivalence on categories of 1-morphisms. -/
theorem isEquivalence_fstFun (h : ∀ x y : D.hom t t, ((D.left (p i)).map x y).IsEquivalence)
    (x y : squares D p i j) : (fstFun.map x y).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun η => ⟨η, rfl⟩⟩
  essSurj := ⟨fun f => by
    obtain ⟨g, rfl⟩ := Hom.fst_surjective h x y f
    exact ⟨g, ⟨Iso.refl _⟩⟩⟩

/-- Every endomorphism of the last object is the second side of a square. -/
theorem snd_surjective (h : (D.right (i := i) (p j)).IsEquivalence) :
    Function.Surjective (PathObj.snd : PathObj D p i j → D.hom t t) := by
  intro y
  obtain ⟨x, ⟨e⟩⟩ := h.2 (D.tensor (p i) y)
  exact ⟨⟨x, y, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩, rfl⟩

/-- A 2-morphism of second sides determines one of first sides. -/
theorem PathObj.Hom.exists_matches_fst
    (h : ∀ x y : D.hom i j, ((D.right (p j)).map x y).IsEquivalence) {x y : PathObj D p i j}
    (f g : Hom x y) (θ : f.snd ⟶ g.snd) : ∃! η, Matches f g η θ := by
  have h₁ := h x.fst y.fst
  have h₂ := isEquivalence_postcomp y.isEquivalence (D.tensor x.fst (p j))
  let Φ := (D.right (p j)).map x.fst y.fst ⋙ postcomp _ y.arrow
  refine ⟨Φ.preimage (f.iso.hom ≫ x.arrow ◁ ((D.left (p i)).map _ _).map θ ≫ g.iso.inv), ?_,
    fun η h => Φ.map_injective ?_⟩
  · exact (Iso.eq_comp_inv _).1 ((Φ.map_preimage _).trans (Category.assoc _ _ _).symm)
  · rw [Φ.map_preimage]
    exact ((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _)

/-- Every 1-morphism between second sides is the second side of a 1-morphism of squares. -/
theorem PathObj.Hom.snd_surjective
    (h : ∀ x y : D.hom i j, ((D.right (p j)).map x y).IsEquivalence) (x y : PathObj D p i j) :
    Function.Surjective (Hom.snd : Hom x y → (x.snd ⟶ y.snd)) := by
  intro g
  have h₁ := h x.fst y.fst
  have h₂ := isEquivalence_postcomp y.isEquivalence (D.tensor x.fst (p j))
  let Φ := (D.right (p j)).map x.fst y.fst ⋙ postcomp _ y.arrow
  exact ⟨⟨Φ.objPreimage _, g, Φ.objObjPreimageIso _⟩, rfl⟩

/-- The second projection is an equivalence on categories of 1-morphisms. -/
theorem isEquivalence_sndFun
    (hp : ∀ i (x y : D.hom t t), ((D.left (l := t) (p i)).map x y).IsEquivalence)
    (h : ∀ x y : D.hom i j, ((D.right (p j)).map x y).IsEquivalence)
    (x y : squares D p i j) : ((sndFun hp).map x y).IsEquivalence where
  faithful := ⟨fun {f g η η'} e => by
    have e : Hom.second hp η = Hom.second hp η' := e
    have h' := Hom.matches_second hp η
    rw [e] at h'
    exact (Hom.exists_matches_fst h f g _).unique h' (Hom.matches_second hp η')⟩
  full := ⟨fun {f g} θ => by
    obtain ⟨η, hη, -⟩ := Hom.exists_matches_fst h f g θ
    exact ⟨η, Hom.second_eq hp hη⟩⟩
  essSurj := ⟨fun g => by
    obtain ⟨f, rfl⟩ := Hom.snd_surjective h x y g
    exact ⟨f, ⟨Iso.refl _⟩⟩⟩

end FurtherProofs.MultifusionClassification
