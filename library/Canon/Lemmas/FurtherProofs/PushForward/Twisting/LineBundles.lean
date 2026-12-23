/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Group.LineBundles

/-!
# Spaces with trivial line bundles

The absence of nontrivial line bundles passes to retracts.  The powers of a simply connected
compact group and compact convex sets have no nontrivial line bundles.

## Main results

* `FurtherProofs.PushForward.hasTrivialLineBundles_of_retract`: retracts.
* `FurtherProofs.PushForward.hasTrivialLineBundles_pi`: powers of a group.
* `FurtherProofs.PushForward.hasTrivialLineBundles_of_convex`: compact convex sets.
-/

open Set AngleCocycle

noncomputable section

namespace FurtherProofs.PushForward

/-- A retract of a space with trivial line bundles has trivial line bundles. -/
theorem hasTrivialLineBundles_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasTrivialLineBundles X) {r : X → Y} {s : Y → X} (hr : Continuous r)
    (hs : Continuous s) (h : ∀ y, r (s y) = y) : HasTrivialLineBundles Y := by
  intro ι _ U hU hcov z hz
  simpa [h] using (hX ι (fun a => r ⁻¹' U a) (fun a => (hU a).preimage hr) (fun x => hcov (r x))
    (fun a b x => z a b (r x)) (hz.restrict (π := id) hr fun a => subset_rfl)).restrict
      (U' := U) (j := s) (π := id) hs fun a y hy => by simpa [h] using hy

/-- The powers of a simply connected compact group have trivial line bundles. -/
theorem hasTrivialLineBundles_pi {G ι : Type} [Finite ι] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] : HasTrivialLineBundles (ι → G) := by
  have hG : HasTrivialLineBundles G := hasTrivialLineBundles_group
  refine Finite.induction_empty_option (P := fun ι => HasTrivialLineBundles (ι → G))
    (fun {ι κ} e h => ?_) ?_ (fun {ι} _ h => ?_) ι
  · exact hasTrivialLineBundles_of_retract h (r := fun f => f ∘ e.symm) (s := fun f => f ∘ e)
      (by fun_prop) (by fun_prop) fun f => by ext; simp
  · exact hasTrivialLineBundles_of_retract hG (r := fun _ => PEmpty.elim) (s := fun _ => 1)
      continuous_const continuous_const fun f => Subsingleton.elim _ _
  · refine hasTrivialLineBundles_of_retract (hG.prod h) (r := fun p o => o.elim p.1 p.2)
      (s := fun f => (f none, fun i => f (some i)))
      (continuous_pi fun o => ?_) (by fun_prop) fun f => by ext o; cases o <;> rfl
    cases o with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd

/-- A compact convex set has trivial line bundles. -/
theorem hasTrivialLineBundles_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hc : IsCompact S) : HasTrivialLineBundles S := by
  intro ι _ U hU hcov z hz
  rcases isEmpty_or_nonempty S with _ | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ _ => 0, fun _ => continuousOn_const, fun _ _ x => isEmptyElim x⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hc
  let h : S × unitInterval → S := fun q => ⟨(1 - (q.2 : ℝ)) • (s₀ : E) + (q.2 : ℝ) • (q.1 : E),
    hS s₀.2 q.1.2 (by linarith [q.2.2.2]) q.2.2.1 (by ring)⟩
  have hh : Continuous h := by fun_prop
  have h₀ : ∀ s, h (s, 0) = s₀ := fun s => Subtype.ext (by simp [h])
  have h₁ : ∀ s, h (s, 1) = s := fun s => Subtype.ext (by simp [h])
  obtain ⟨a₀, ha₀⟩ := hcov s₀
  have := isTrivial₁_slice (W := fun a => h ⁻¹' U a) (fun a => (hU a).preimage hh)
    (fun q => hcov (h q)) (hz.restrict (π := id) hh fun a => subset_rfl) (v₀ := 0)
    ⟨fun a _ => z a₀ a s₀, fun _ => continuousOn_const, fun a b s hs => ?_⟩ 1
  · simpa [h₁] using this.restrict (U' := U) (j := id) (π := id) continuous_id
      fun a s hs => by simpa [h₁] using hs
  · have hs' : s₀ ∈ U a ∩ U b := by simpa [h₀] using hs
    have e := hz.2 a₀ a b s₀ ⟨⟨ha₀, hs'.1⟩, hs'.2⟩
    simp only [id, h₀, ← e]
    abel

end FurtherProofs.PushForward
