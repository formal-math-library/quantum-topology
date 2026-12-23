/-
Lemmas only: in fine samplings the subsquares of the faces are entered.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBoxes
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FacesFilled

/-!
# The subsquares of the faces are entered

The entered points spread over the faces, and what spreads over them fills them, so in fine
samplings every subsquare of a face of the region is entered.

## Main results

* `FloerLinks.Lattice.IsInsertable.subsquares_entered`
-/

noncomputable section

open Set Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **In fine samplings every subsquare of a face is entered.** -/
theorem IsInsertable.subsquares_entered (hi : IsInsertable P φ ε N κ L c₀ e g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ s ∈ L.sheets, ∀ up,
      SameRegion L.sheets c₀ (s.cubeOn up) →
        ∀ f, IsSubsquare M s f → IsEnteredAlways N L c₀ g M R δ l f := by
  classical
  choose G hG hnorm using fun C (hC : SameRegion L.sheets c₀ C) =>
    hi.placed.exists_cubeExtension hi.pos hi.regular.acute hC
  let G' : Vertex → ℝ × ℝ × ℝ → ℂ := fun C =>
    if hC : SameRegion L.sheets c₀ C then G C hC else fun _ => 1
  have hG' : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G' C) := fun C hC => by
    simpa [G', hC] using hG C hC
  have hface : ∀ x ∈ L.squares ×ˢ (Finset.univ : Finset Bool),
      HoldsForFineSamplings N L c₀ g fun M R δ l => SameRegion L.sheets c₀ (x.1.cubeOn x.2) →
        ∀ f, IsSubsquare M x.1 f → IsEnteredAlways N L c₀ g M R δ l f := by
    intro x hx
    by_cases hreg : SameRegion L.sheets c₀ (x.1.cubeOn x.2)
    · exact (holds_of_subset_enteredPoints (hi.carrier_subset hG'
        (hi.spreadsOverFaces_enteredPoints hG') ⟨(Finset.mem_product.1 hx).1, hreg⟩)).mono
          fun _ _ _ _ h _ => h
    · exact holdsForFineSamplings_of_forall 0 fun _ _ _ _ _ h' => absurd h' hreg
  have hall : ∀ T ⊆ L.squares ×ˢ (Finset.univ : Finset Bool),
      HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ x ∈ T,
        SameRegion L.sheets c₀ (x.1.cubeOn x.2) →
          ∀ f, IsSubsquare M x.1 f → IsEnteredAlways N L c₀ g M R δ l f := by
    intro T
    induction T using Finset.induction with
    | empty => exact fun _ => holdsForFineSamplings_of_forall 0 (by simp)
    | @insert a T _ ih =>
      intro hT
      rw [Finset.insert_subset_iff] at hT
      refine ((hface a hT.1).and (ih hT.2)).mono fun M R δ l h x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [h.1, h.2 x hx]
  exact (hall _ subset_rfl).mono fun M R δ l h s hs up =>
    h (s, up) (Finset.mem_product.2 ⟨hs, Finset.mem_univ up⟩)

end FloerLinks.Lattice

end
