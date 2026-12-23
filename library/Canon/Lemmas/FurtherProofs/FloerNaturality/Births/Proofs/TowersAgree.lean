/-
Towers of handles over one homomorphism and with the same discs have the same births.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowerCircles

/-!
# Births of towers agree

The births of a tower are along the system of its circles. Two towers with the same discs have
systems that kill each other off the basepoint, so isotopies and handleslides lead from one to the
other, and the births are the same.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.towersAgree`.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- Circles on which the same local cocycles off the basepoint have potentials kill each other
there. -/
theorem isKilledBy_of_killed {ι : Type*} {A : ι → Set F} {S : Set F} (hA : ∀ i, F.point ∉ A i)
    (hS : F.point ∉ S) (h : ∀ {G : Type} [Group G] {φ : F → F → G}, F.IsCocycle φ →
      (∀ i, Killed φ (A i)) → Killed φ S) :
    Sutured.Slides.IsKilledBy (fun i => (Subtype.val ⁻¹' A i : Set ({F.point}ᶜ : Set F)))
      (Subtype.val ⁻¹' S) := fun G _ φ hφ hφA => by
  classical
  let ψ : F → F → G := fun x y => if h : x ≠ F.point ∧ y ≠ F.point then φ ⟨x, h.1⟩ ⟨y, h.2⟩ else 1
  have h1 : (fun x y : ({F.point}ᶜ : Set F) => ψ x y) = φ :=
    funext₂ fun x y => dif_pos ⟨x.2, y.2⟩
  rw [← h1, killed_preimage_val_iff (subset_compl_singleton_iff.2 hS)]
  refine h (show IsLocalCocycle _ by rwa [h1]) fun i => ?_
  rw [← killed_preimage_val_iff (subset_compl_singleton_iff.2 (hA i)), h1]
  exact hφA i

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C}

/-- **Towers over one homomorphism with the same discs have the same births.** -/
theorem towersAgree (hT : T.Commutes) (hB : T.BirthsAgree) : T.TowersAgree := by
  intro F₀ F G H _ _ ι κ ρ t t' P hι hP ht ht' hd
  obtain ⟨c, hc, hx, hφ⟩ := T.exists_isAlong P t ht
  obtain ⟨c', hc', hx', hφ'⟩ := T.exists_isAlong P t' ht'
  obtain ⟨n, a, ha, rfl⟩ := hc.exists_isSystem
  obtain ⟨m, b, hb, rfl⟩ := hc'.exists_isSystem
  obtain ⟨τ, hab⟩ := exists_systemMoves ha hb
    (fun j => isKilledBy_of_killed ha.notMem (hb.notMem j) fun {G} _ φ h h' =>
      (hφ' h).1 ((hd h).1 ((hφ h).2 (forall_mem_range.2 h'))) _ ⟨j, rfl⟩)
    (fun i => isKilledBy_of_killed hb.notMem (ha.notMem i) fun {G} _ φ h h' =>
      (hφ h).1 ((hd h).2 ((hφ' h).2 (forall_mem_range.2 h'))) _ ⟨i, rfl⟩)
  have h1 : ∀ {d}, Relation.ReflTransGen IsSystemMove a d →
      Arrow.IsAlong ι κ P ρ (circleSet d) ⟨T.towerSum t P, T.towerBirth t P⟩ := fun h => by
    induction h with
    | refl => exact hx
    | tail _ h ih => exact ih.of_move hT hB hP h
  have h2 : circleSet (b ∘ τ) = circleSet b := τ.surjective.range_comp fun i => (b i).range
  exact Arrow.exists_comp_eqToHom ((h2 ▸ h1 hab).eq hT hB hι hP hb.isCircleSystem hx')

end BendTheory

end FurtherProofs.FloerNaturality

end
