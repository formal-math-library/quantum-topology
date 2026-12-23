/-
Automorphisms and the numbering of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Automorphisms and the numbering of the ends

The automorphisms whose slices far out are in given groups, and the connections whose limits are in
given orbits, do not depend on the order of the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.symmetries_eq`: the automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.withOrbits_eq`: the connections.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle.Ends.IsReindexed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε} {W' : F.Ends N' ε'} {e : κ' ≃ κ}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (h : W'.IsReindexed W e)
  (hG : ∀ k, HEq (G' k) (G (e k)))
include h hG

/-- **The automorphisms** whose slices far out are in given groups, for the ends in another
order. -/
theorem symmetries_eq [I.Boundaryless] : W'.symmetries G' = W.symmetries G := by
  refine h.elim (motive := fun {N' ε'} W' =>
    ∀ G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ k, HEq (G' k) (G (e k))) →
      W'.symmetries G' = W.symmetries G) (fun G' hG => ?_) G' hG
  obtain rfl : G' = fun k => G (e k) := funext fun k => eq_of_heq (hG k)
  exact Subgroup.ext fun U => and_congr_right fun _ => exists_congr fun R =>
    ⟨fun h => e.surjective.forall.2 h, fun h k => h (e k)⟩

/-- **The connections** with limits in given orbits, for the ends in another order. -/
theorem withOrbits_eq [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {s : ∀ k, (N k).Orbit (G k)} {s' : ∀ k, (N' k).Orbit (G' k)}
    (hs : ∀ k, HEq (s' k) (s (e k))) : W'.withOrbits G' s' = W.withOrbits G s := by
  refine h.elim (motive := fun {N' ε'} W' =>
    ∀ (G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (s' : ∀ k, (N' k).Orbit (G' k)),
      (∀ k, HEq (G' k) (G (e k))) → (∀ k, HEq (s' k) (s (e k))) →
        W'.withOrbits G' s' = W.withOrbits G s) (fun G' s' hG hs => ?_) G' s' hG hs
  obtain rfl : G' = fun k => G (e k) := funext fun k => eq_of_heq (hG k)
  obtain rfl : s' = fun k => s (e k) := funext fun k => eq_of_heq (hs k)
  have h1 := W.isReindexed_comp e
  refine Set.ext fun A => ⟨fun ⟨x, hx, hA⟩ => ?_, fun ⟨x, hx, hA⟩ => ⟨fun k => x (e k),
    fun k => hx (e k), (h1.withLimits_eq fun _ => .rfl).symm.subset hA⟩⟩
  obtain ⟨x, rfl⟩ : ∃ y : ∀ k, (N k).CriticalClass, x = fun k => y (e k) :=
    ⟨_, funext fun k => eq_of_heq (h1.heq_limits x k)⟩
  exact ⟨x, e.surjective.forall.2 hx, (h1.withLimits_eq fun _ => .rfl).subset hA⟩

end QuaternionBundle.Ends.IsReindexed

end FurtherProofs.Orbifold
