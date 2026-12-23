/-
Automorphisms and limits for ends which begin at other times or are listed in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Matched
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Ends which begin at other times or are listed in another order

The ends of a four-dimensional orbifold may begin earlier or later, or be listed in another way.
The automorphisms of the bundle which are symmetries of the slices far out stay the same, and so do
the limits of connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.symmetries_eq`: the automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.isAsymptotic_iff`: the limits.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ κ' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W : F.Ends N ε}

/-- **The automorphisms** whose slices far out are in given groups, for ends which begin at other
times. -/
theorem IsShift.symmetries_eq [J.Boundaryless] [I.Boundaryless] [Finite κ] {W' : F.Ends N ε}
    (h : W.IsShift W') (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) :
    W'.symmetries G = W.symmetries G := by
  have h1 {W W' : F.Ends N ε} (h : W.IsShift W') : W.symmetries G ≤ W'.symmetries G := by
    rintro U ⟨hU, R, hR⟩
    obtain ⟨R', hR'⟩ := h.exists_map_eq R
    refine ⟨hU, R', fun k t ht => ?_⟩
    obtain ⟨t', ht', h2⟩ := hR' k t ht
    simpa only [h2] using hR k t' ht'
  exact (h1 h.symm).antisymm (h1 h)

/-- **The limits of connections** at the ends in another order. -/
theorem IsReindexed.isAsymptotic_iff [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {W' : F.Ends N' ε'} {e : κ' ≃ κ} (h : W'.IsReindexed W e) {A : M → FormSpace}
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B' : ∀ k, (N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : ∀ k, HEq (B' k) (B (e k))) :
    W'.IsAsymptotic A B' ↔ W.IsAsymptotic A B := by
  refine h.elim (motive := fun {N' ε'} W' =>
    ∀ B' : ∀ k, (N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], (∀ k, HEq (B' k) (B (e k))) →
      (W'.IsAsymptotic A B' ↔ W.IsAsymptotic A B)) (fun B' hB => ?_) B' hB
  obtain rfl : B' = fun k => B (e k) := funext fun k => eq_of_heq (hB k)
  exact exists₂_congr fun A₀ c => and_congr_left fun _ =>
    ⟨fun h => e.surjective.forall.2 h, fun h k => h (e k)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
