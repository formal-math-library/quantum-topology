import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# What weakly equivalent diagrams of spaces share

Let `F` and `G` be diagrams of spaces that are joined by a zigzag of natural weak equivalences.  They
have the same path components, naturally, and they turn the same squares into homotopy pullbacks.

## Main results

* `CobordismProgram.AreWeaklyEquivalent.exists_π₀_equiv`
* `CobordismProgram.AreWeaklyEquivalent.isHomotopyPullback_iff`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismProgram

variable {D : Type*} [Category* D] {F G : D ⥤ SSet.{u}}

/-- Weakly equivalent diagrams have the same path components, naturally. -/
theorem AreWeaklyEquivalent.exists_π₀_equiv (h : AreWeaklyEquivalent F G) :
    ∃ φ : ∀ x, SSet.π₀ (F.obj x) ≃ SSet.π₀ (G.obj x), ∀ ⦃x y⦄ (f : x ⟶ y) p,
      φ y (SSet.mapπ₀ (F.map f) p) = SSet.mapπ₀ (G.map f) (φ x p) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    refine ⟨fun x => .ofBijective _ (hτ x).bijective_mapπ₀, fun x y f p => ?_⟩
    change SSet.mapπ₀ (τ.app y) _ = SSet.mapπ₀ _ (SSet.mapπ₀ (τ.app x) _)
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, τ.naturality]
  | refl F => exact ⟨fun _ => .refl _, fun _ _ _ _ => rfl⟩
  | symm F G _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨fun x => (φ x).symm, fun x y f p => by
      rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply]⟩
  | trans F G H _ _ ih ih' =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hψ⟩ := ih'
    exact ⟨fun x => (φ x).trans (ψ x), fun x y f p =>
      (congrArg (ψ y) (hφ f p)).trans (hψ f (φ x p))⟩

/-- Weakly equivalent diagrams turn the same commutative squares into homotopy pullbacks. -/
theorem AreWeaklyEquivalent.isHomotopyPullback_iff (h : AreWeaklyEquivalent F G) {w x y z : D}
    {a : w ⟶ x} {b : w ⟶ y} {f : x ⟶ z} {g : y ⟶ z} (sq : a ≫ f = b ≫ g) :
    IsHomotopyPullback (F.map a) (F.map b) (F.map f) (F.map g) ↔
      IsHomotopyPullback (G.map a) (G.map b) (G.map f) (G.map g) := by
  induction h with
  | rel F G hr =>
    obtain ⟨τ, hτ⟩ := hr
    exact isHomotopyPullback_iff_of_isWeakEquivalence (hτ w) (hτ x) (hτ y) (hτ z)
      (τ.naturality a) (τ.naturality b) (τ.naturality f) (τ.naturality g)
      (by rw [← F.map_comp, ← F.map_comp, sq]) (by rw [← G.map_comp, ← G.map_comp, sq])
  | refl F => rfl
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CobordismProgram
