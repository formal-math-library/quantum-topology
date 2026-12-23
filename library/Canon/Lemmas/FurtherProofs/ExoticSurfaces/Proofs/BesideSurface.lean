/-
The surface of a cobordism with a still link beside it.
-/
import Canon.Lemmas.Knot.Beside.Cobordism
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.SaddleLike
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The surface of a cobordism beside a still link

A still link beside a cobordism adds annuli to its surface.  So the Euler characteristic does not
change, and the components still meet the bottom.

## Main results

* `FurtherProofs.ExoticSurfaces.eulerCharacteristic_beside`;
* `FurtherProofs.ExoticSurfaces.exists_snd_eq_zero_beside`.
-/

noncomputable section

open AlgebraicTopology Knot Lasagna.GlTwo Set
open scoped Manifold

namespace FurtherProofs.ExoticSurfaces

/-- The Euler characteristics of two disjoint compact sets add up. -/
theorem eulerCharacteristic_union {X : Type} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) {M N : ℕ}
    (hM : IsHomologyFinite A M) (hN : IsHomologyFinite B N) :
    eulerCharacteristic ↥(A ∪ B) = eulerCharacteristic A + eulerCharacteristic B := by
  have := isCompact_iff_compactSpace.1 hA
  have := isCompact_iff_compactSpace.1 hB
  rw [← ((hM.mono (le_max_left M N)).sum (hN.mono (le_max_right M N))).2]
  let f : A ⊕ B → ↥(A ∪ B) := Sum.elim (inclusion subset_union_left) (inclusion subset_union_right)
  have hf : Continuous f := (continuous_inclusion _).sumElim (continuous_inclusion _)
  have hb : Function.Bijective f := by
    refine ⟨(inclusion_injective _).sumElim (inclusion_injective _) fun a b h =>
      disjoint_left.1 hAB a.2 (Subtype.ext_iff.1 h ▸ b.2), ?_⟩
    rintro ⟨x, hx | hx⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
  exact (eulerCharacteristic_eq_of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb))).symm

variable {n₀ n₁ m : ℕ} {L₀ : Link (𝓡 3) R3 n₀} {L₁ : Link (𝓡 3) R3 n₁} {M : Link (𝓡 3) R3 m}
  {S : LinkCobordism L₀ L₁} (h : S.AvoidsLink M)

theorem surface_beside : (S.beside M h).surface = S.surface ∪ (LinkCobordism.cylinder M).surface :=
  union_inter_distrib_right _ _ _

/-- **A still link beside a cobordism does not change the Euler characteristic.** -/
theorem eulerCharacteristic_beside :
    eulerCharacteristic (S.beside M h).surface = eulerCharacteristic S.surface := by
  obtain ⟨_, h₁⟩ := S.exists_isHomologyFinite_surface
  obtain ⟨_, h₂⟩ := (LinkCobordism.cylinder M).exists_isHomologyFinite_surface
  rw [surface_beside, eulerCharacteristic_union (A := S.surface)
    (B := (LinkCobordism.cylinder M).surface) S.isCompact' (LinkCobordism.cylinder M).isCompact'
    (disjoint_left.2 fun p hp hp' => h p hp.1 hp'.1) h₁ h₂]
  have ⟨_, _, hf⟩ := isTrack_cylinder ⟨m, M⟩
  rw [eulerCharacteristic_track hf, add_zero]

/-- Beside a still link the components of a surface still meet the bottom. -/
theorem exists_snd_eq_zero_beside
    (hS : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) :
    ∀ p : (S.beside M h).surface, ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have key : ∀ {A B : Set (R3 × ℝ)} (hAB : A ⊆ B),
      (∀ p : A, ∃ q ∈ connectedComponent p, q.1.2 = 0) →
      ∀ p : B, p.1 ∈ A → ∃ q ∈ connectedComponent p, q.1.2 = 0 := fun hAB hA p hp => by
    obtain ⟨q, hq, h0⟩ := hA ⟨p, hp⟩
    exact ⟨inclusion hAB q, (continuous_inclusion hAB).image_connectedComponent_subset _
      (mem_image_of_mem _ hq), h0⟩
  rw [surface_beside]
  rintro ⟨p, hp | hp⟩
  · exact key subset_union_left hS _ hp
  · exact key subset_union_right
      (exists_snd_eq_zero_of_isTrack (isTrack_cylinder ⟨m, M⟩)) _ hp

end FurtherProofs.ExoticSurfaces

end
