import Canon.Lemmas.SSet.ColimitCoconeNerveCat

/-!
# Cocones in the nerve of a category and their legs

A cocone under a diagram in the nerve of a category is an object with a compatible family of
morphisms to it, and an edge of the space of cocones is a morphism of the apexes that carries the
legs of one cocone to those of the other.

* `SSet.exists_coconeLegs`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

open InfinityCat

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- The cocones under a diagram in the nerve of a category are the compatible families of morphisms
from the images of the vertices to an object, the edges between them are the morphisms that carry
one family to the other, and the colimit cocones are the universal families. -/
theorem exists_coconeLegs (p : K ⟶ nerve D) :
    ∃ (a : (coconeSpace p) _⦋0⦌ → D) (l : ∀ c k, nerveEquiv (p.app _ k) ⟶ a c),
      (∀ c {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ l c k' = l c k) ∧
      (∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃ (c : (coconeSpace p) _⦋0⦌) (h : a c = b), ∀ k, l c k ≫ eqToHom h = β k) ∧
      (∀ c c', Nonempty (Edge c c') ↔ ∃ f : a c ⟶ a c', ∀ k, l c k ≫ f = l c' k) ∧
      ∀ c, IsColimitCocone c ↔ ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃! f : a c ⟶ b, ∀ k, l c k ≫ f = β k := by
  have hiso {X Y : SSet.{max u v}} (i : X ≅ Y) (t : Y _⦋0⦌) :
      i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) t) = t := by
    rw [← NatTrans.comp_app_apply, i.inv_hom_id]
    rfl
  let Φ := asIso (coconeSpaceToAltSlice p)
  choose a l ha hl using altSlice.exists_legs (p := p)
  refine ⟨fun c => a (Φ.hom.app (op ⦋0⦌) c), fun c => l (Φ.hom.app (op ⦋0⦌) c),
    fun c k k' e => altSlice.legs_comp _ (ha _) (hl _) e, fun b β hβ => ?_, fun c c' => ?_,
    fun c => ?_⟩
  · obtain ⟨t, ht, hlt⟩ := altSlice.exists_vertex_of_legs (p := p) b β hβ
    obtain ⟨c, rfl⟩ : ∃ c, Φ.hom.app (op ⦋0⦌) c = t := ⟨_, hiso Φ t⟩
    obtain rfl : a (Φ.hom.app (op ⦋0⦌) c) = b := nerveEquiv.symm.injective ((ha _).symm.trans ht)
    exact ⟨c, rfl, fun k => (Category.comp_id _).trans
      (mk₁_injective ((hl _ k).symm.trans (hlt k)))⟩
  · have key := altSlice.exists_edge_iff_of_legs _ _ (ha (Φ.hom.app _ c))
      (hl (Φ.hom.app _ c)) (ha (Φ.hom.app _ c')) (hl (Φ.hom.app _ c'))
    constructor
    · rintro ⟨e⟩
      obtain ⟨f, hf⟩ := exists_eq_mk₁ ((altSlice.proj p).app _ (e.map Φ.hom).edge)
        ((δ_naturality_apply (altSlice.proj p) 1 _).symm.trans
          ((congrArg ((altSlice.proj p).app _) (e.map Φ.hom).src_eq).trans (ha _)))
        ((δ_naturality_apply (altSlice.proj p) 0 _).symm.trans
          ((congrArg ((altSlice.proj p).app _) (e.map Φ.hom).tgt_eq).trans (ha _)))
      exact ⟨f, (key f).1 ⟨_, hf, (e.map Φ.hom).src_eq, (e.map Φ.hom).tgt_eq⟩⟩
    · rintro ⟨m, hm⟩
      obtain ⟨e, -, h1, h0⟩ := (key m).2 hm
      exact ⟨((Edge.mk e h1 h0).map Φ.inv).ofEq (hiso Φ.symm c) (hiso Φ.symm c')⟩
  · rw [← altSlice.isStronglyInitial_iff_of_legs _ (ha _) (hl _),
      ← isHomInitial_iff_isStronglyInitial_of_isDiscreteLeftFibration
        (altSlice.isDiscreteLeftFibration_proj_nerve p)]
    exact (isHomInitial_iff_of_iso Φ c).symm

end SSet
