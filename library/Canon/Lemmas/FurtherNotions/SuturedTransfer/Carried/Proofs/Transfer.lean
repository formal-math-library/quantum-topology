/-
The twisted groups of chosen generators pass to all admissible diagrams.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Transfer
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Diffeomorphism
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Moves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.NoCircles
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Split
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.SplitBend

/-!
# The twisted groups of chosen generators on every diagram

Isotopies, handleslides and diffeomorphisms carry the twisted groups of the generators with
structures in a given set.  Every bend is, after an isotopy and a diffeomorphism, a split
stabilisation that keeps the classes of crossings and the domains of maps to the circle.  So every
admissible diagram of a balanced manifold has a core, and twisted groups of one admissible diagram
belong to all of them.

## Main results

* `FurtherNotions.SuturedTransfer.hasTwistedCore`: cores exist.
* `FurtherNotions.SuturedTransfer.HasTwistedGroupsIn.transfer`: the groups on every diagram.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Moves Sutured.EndFlow HeegaardFloer FarFloer FarFloer.Sutured
open FurtherTheory.SuturedGraded
open Manifold3 (circleSet)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ}
  {G : Character M → ModuleCat.{0} ℤ}

/-- Without circles a class of no crossings that is kept keeps the groups. -/
theorem hasTwistedGroupsIn_iff_of_class_empty (h : D.size = 0) (h' : D'.size = 0)
    (hclass : ∀ {s : γ.Spinc}, D.HasClassAt ∅ s → D'.HasClassAt ∅ s) :
    HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  refine hasTwistedGroupsIn_iff_of_size_eq_zero h h' fun x y => ?_
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  obtain ⟨y', -, -, -, hy'⟩ := hclass (hasClassAt_empty h hs)
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  obtain rfl : y' = y := (hy₀ y').trans (hy₀ y).symm
  exact mem_generatorsIn_congr hs hy'

section Balanced

variable (hγ : γ.IsBalanced)

include hγ

/-- **Cores exist**: the cappings around the core of a split stabilisation that a bend makes are
carried to the diagram. -/
theorem hasTwistedCore (hD : D.IsAdmissible) : HasTwistedCore O D := by
  intro hne hs
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨V, hV⟩ := exists_isBend_lowerSide hι D
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, -, -, -, hD₂', hsplit, hW, hkeep,
    hclass⟩ := exists_splitBend hι D hD (fun _ _ he _ _ hs => hasClassAt_of_sameCurves hγ he hs) hV
  have hsE : 0 < E.size := hiso.1.symm ▸ hs
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hdiff
  have hs₁ : 0 < D₁.size := hsz.symm ▸ hsE
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hsE⟩ 1⟩
  have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs₁⟩ 1⟩
  have : Nonempty D₂'.Surface := ⟨c⟩
  exact (HasTwistedCore.of_carries hs₁
    (hasTwistedCore_of_isSplitStabilisation hsplit hW hkeep
      (keepsInAcrossSplit_of_classes hclass) hD₁ hD₂')
    (CarriesTwistedGroups.trans hsE
      (carriesTwistedGroups_of_areDiffeomorphic (hasClassAt_of_sameCurves hγ) O hE hD₁ hdiff).2
      (carriesTwistedGroups_of_move hγ (Or.inl hiso) hD hE).2)) hs

/-- Isotopies and handleslides keep the groups. -/
theorem hasTwistedGroupsIn_iff_of_move (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hm : D.IsIsotopy D' ∨ D.IsHandleslide D') :
    HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  have hsz : D'.size = D.size := hm.elim Exists.fst Exists.fst
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have hr : range D'.inclusion = range D.inclusion :=
      hm.elim (fun h => h.2.1) fun h => h.2.1
    have hempty : ∀ {A : BalancedDiagram γ}, A.size = 0 → ∀ c : Fin A.size → Circle → A.Surface,
        A.inclusion '' circleSet c = ∅ := fun {A} hA c => by
      have : IsEmpty (Fin A.size) := by rw [hA]; infer_instance
      simp [circleSet]
    exact hasTwistedGroupsIn_iff_of_class_empty hs (hsz.trans hs) fun hc =>
      hasClassAt_of_sameCurves hγ ⟨hr, (hempty (hsz.trans hs) _).trans (hempty hs _).symm,
        (hempty (hsz.trans hs) _).trans (hempty hs _).symm⟩ hc
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ := carriesTwistedGroups_of_move (O := O) hγ hm hD hD'
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- Diffeomorphisms keep the groups. -/
theorem hasTwistedGroupsIn_iff_of_areDiffeomorphic (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hd : D.AreDiffeomorphic D') : HasTwistedGroupsIn O G D ↔ HasTwistedGroupsIn O G D' := by
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hd
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact hasTwistedGroupsIn_iff_of_class_empty hs (hsz.trans hs)
      (hasClassAt_empty_of_areDiffeomorphic hγ hd)
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ :=
      carriesTwistedGroups_of_areDiffeomorphic (hasClassAt_of_sameCurves hγ) O hD hD' hd
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- **The twisted groups on every diagram.** -/
theorem HasTwistedGroupsIn.transfer (hD : D.IsAdmissible) (hG : HasTwistedGroupsIn O G D)
    (hD' : D'.IsAdmissible) : HasTwistedGroupsIn O G D' := by
  refine holds_of_bends (fun A B hA hB => hasTwistedGroupsIn_iff_of_move hγ hA hB)
    (fun A B hA hB => hasTwistedGroupsIn_iff_of_areDiffeomorphic hγ hA hB) ?_ hD hG hD'
  intro P _ _ _ _ ι hι X hX V hV
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, hD₂, hlow, hdiff₂, hD₂', hsplit, hW,
    hkeep, hclass⟩ :=
      exists_splitBend hι X hX (fun _ _ he _ _ hs => hasClassAt_of_sameCurves hγ he hs) hV
  refine ⟨D₂, hD₂, ?_, hlow⟩
  refine ((hasTwistedGroupsIn_iff_of_move hγ hX hE (Or.inl hiso)).trans
    (hasTwistedGroupsIn_iff_of_areDiffeomorphic hγ hE hD₁ hdiff)).trans
    (Iff.trans ?_ (hasTwistedGroupsIn_iff_of_areDiffeomorphic hγ hD₂ hD₂' hdiff₂).symm)
  have hin := keepsInAcrossSplit_of_classes (O := O) hclass
  rcases Nat.eq_zero_or_pos D₁.size with hs | hs
  · exact hasTwistedGroupsIn_iff_of_split_size_eq_zero hsplit hW hin hs
  · have hs' : 0 < D₂'.size := (σ none).pos
    have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D₂'.Surface := ⟨c⟩
    refine ⟨fun hX => hX.of_core hs hs' (hasTwistedCore hγ hD₂') fun hK _ hK₁ => ?_,
      fun hY => hY.of_core hs' hs (hasTwistedCore hγ hD₁) fun hK _ hK₁ => ?_⟩
    · obtain ⟨C, C₁, hC, -⟩ := exists_capped_split hsplit hW hkeep hin hD₁ hD₂' hs hs' hK hK₁
      exact ⟨C, C₁, hC⟩
    · obtain ⟨C, C₁, -, hC⟩ := exists_capped_split hsplit hW hkeep hin hD₁ hD₂' hs hs' hK₁ hK
      exact ⟨C₁, C, hC⟩

end Balanced

end FurtherNotions.SuturedTransfer

end
