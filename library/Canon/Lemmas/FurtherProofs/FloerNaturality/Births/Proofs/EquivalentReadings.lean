/-
Complete systems of a handlebody under isotopies and handleslides.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.SystemChain
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemsOff
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiscSystems

/-!
# Complete systems under isotopies and handleslides

On a Riemann surface that is read on a based surface, isotopies and handleslides off the basepoint
lead from a complete system of a handlebody to complete systems of the same one: the circles before
and after such a move kill each other.

## Main results

* `FurtherProofs.FloerNaturality.exists_curves_of_isSystem`: systems on a based surface;
* `FurtherProofs.FloerNaturality.Body.IsReadBy.of_systemsJoined`,
  `FurtherProofs.FloerNaturality.Body.IsReadBy.of_areEquivalentFamilies`.
-/

open Set Function Canon FloerAnalysis FurtherTheory.FloerNaturality Sutured.Slides
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {n : ℕ} {V : Body F} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {w : S} {γ γ' : Fin n → Circle → S}

/-- The circles of a system, read on a based surface. -/
theorem exists_curves_of_isSystem (hw : d w = F.point) (hγ : MOV.IsSystem {w} γ) :
    ∃ a : Fin n → SimpleClosedCurve (𝓡 2) F, (∀ i, (a i).range = d '' range (γ i)) ∧
      (Pairwise fun i j => Disjoint (a i).range (a j).range) ∧ (∀ i, F.point ∉ (a i).range) ∧
        IsConnected (⋃ i, (a i).range)ᶜ := by
  have : CompactSpace S := d.symm.toHomeomorph.compactSpace
  choose a ha using fun i => exists_range_eq_image d (hγ.isSmoothEmbedding i)
  refine ⟨a, ha, fun i j hij => ?_, fun i => ?_, ?_⟩
  · show Disjoint (a i).range (a j).range
    rw [ha, ha]
    exact disjoint_image_of_injective d.injective (hγ.disjoint hij)
  · rw [ha, ← hw]
    exact fun h => disjoint_left.1 (hγ.disjoint_avoid i)
      ((d.injective.mem_set_image (f := d)).1 h) rfl
  · rw [iUnion_congr ha, ← image_iUnion, ← image_compl_eq (f := d) d.bijective]
    refine ⟨⟨d w, w, fun h => ?_, rfl⟩, hγ.isPreconnected_compl.image _ d.continuous.continuousOn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hγ.disjoint_avoid i) hi rfl

variable (h : V.IsReadBy d γ) (hw : d w = F.point) (hγ' : MOV.IsSystem {w} γ')

include h hw hγ'

/-- **Complete systems of a handlebody** stay such along a chain of moves. -/
theorem Body.IsReadBy.of_systemsJoined (hj : MOV.SystemsJoined {w} γ γ') : V.IsReadBy d γ' := by
  have : CompactSpace S := d.symm.toHomeomorph.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  have key : ∀ {γ γ' : Fin n → Circle → S}, MOV.SystemsJoined {w} γ γ' → ∀ j,
      IsKilledBy (fun i => d '' range (γ i)) (d '' range (γ' j)) := fun hj j G _ φ hφ hA =>
    Killed.map_homeomorph d.toHomeomorph (killed_of_systemsJoined hj
      (isLocalCocycle_comap hφ d.continuous) (fun i => Killed.comap d.continuous (hA i)) j)
  obtain ⟨a, ⟨hpos, htype, -, -, -, hV, hb, hmin⟩, hr⟩ := h
  obtain ⟨a', ha', hdis, hpt, hcon⟩ := exists_curves_of_isSystem hw hγ'
  have hr₀ : (fun i => (a i).range) = fun i => d '' range (γ i) := funext hr
  have hr₁ : (fun i => (a' i).range) = fun i => d '' range (γ' i) := funext ha'
  exact ⟨a', ⟨hpos, htype, hdis, hpt, hcon, hV, fun i =>
    Body.Bounds.of_isKilledBy hV hb (by rw [hr₀, ha']; exact key hj i), fun W hW hb' => hmin W hW
      fun i => Body.Bounds.of_isKilledBy hW hb' (by rw [hr₁, hr]; exact key hj.symm i)⟩, ha'⟩

/-- **Equivalent families** are complete systems of the same handlebody. -/
theorem Body.IsReadBy.of_areEquivalentFamilies (hγ : MOV.IsSystem {w} γ)
    (he : AreEquivalentFamilies w γ γ') : V.IsReadBy d γ' := by
  have : CompactSpace S := d.symm.toHomeomorph.compactSpace
  obtain ⟨δ, hδ, hδs, hj⟩ := exists_systemsJoined hγ he
  exact h.of_systemsJoined hw hγ' (hj.tail ⟨hδs, hγ', .inl (hδs.isSmoothCircleIsotopy hδ.symm)⟩)

end FurtherProofs.FloerNaturality
