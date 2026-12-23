/-
Connections on two orbifolds which can be joined, for ends which begin at other times.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Jumps
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedEnds

/-!
# Joined connections and ends which begin at other times

Connections over an orbifold with ends have the same limits if the ends begin earlier or later.  So
the same pairs of connections on two orbifolds can be joined.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.isAsymptotic`: the limits of connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.CanBeJoined.of_isShift`: the pairs which can be
  joined.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace IsShift

variable [Finite κ] {W W' : F'.Ends N ε}

/-- Late points of the ends `W'` are late points of the ends `W`. -/
private theorem exists_le_time (h : W.IsShift W') (c : ℝ) :
    ∃ c', ∀ x, c' ≤ W'.time x → c ≤ W.time x := by
  obtain ⟨c', hc'⟩ := h.exists_map_eq (max c 0)
  refine ⟨max c' 0 + 1, fun x hx => ?_⟩
  replace hx := (lt_add_one _).trans_le hx
  obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq ((le_max_right c' 0).trans_lt hx)
  obtain ⟨t, ht, h1⟩ := hc' k p.1 ((le_max_left c' 0).trans_lt
    (hx.trans_eq (W'.isEndSystem.apply_map k p hp)))
  have h2 := W.isEndSystem.apply_map k (t, p.2)
    (((W.endAt k).mem_source_map _).2 ((le_max_right c 0).trans_lt ht))
  exact ((le_max_left c 0).trans ht.le).trans_eq (h2.symm.trans (congrArg W.time (h1 p.2).symm))

/-- **The limits of a connection** stay the same. -/
theorem isAsymptotic [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
    (h : W.IsShift W') {A : L → FormSpace} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : W.IsAsymptotic A B) : W'.IsAsymptotic A B := by
  obtain ⟨A₀, c, h1, ⟨Y, u, b, hu, hb⟩, h2⟩ := hA
  obtain ⟨c', hc'⟩ := h.exists_map_eq c
  refine ⟨A₀, c', fun k t y ht => ?_, ⟨Y, u, ?_⟩, fun hδ => ?_⟩
  · obtain ⟨t', ht', h3⟩ := hc' k t ht
    exact (congrArg A₀ (h3 y)).trans (h1 k t' y ht')
  · exact (h.exists_le_time b).imp fun b' h3 => ⟨hu, fun x hx => hb x (h3 x hx)⟩
  · obtain ⟨b, hb⟩ := h2 hδ
    exact (h.exists_le_time b).imp fun b' h3 x hx => hb x (h3 x hx)

end IsShift

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''}
  {η κ' : Type*} [Finite η] [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε' : κ' → ℝ} {W' W₁' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' W₁'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **The pairs of connections which can be joined** stay the same. -/
theorem CanBeJoined.of_isShift [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
    [BorelSpace L] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
    {a : L → FormSpace} {b : R → FormSpace} (h : W'.CanBeJoined W'' a b) (h' : W'.IsShift W₁')
    (h'' : W''.IsShift W₁'') : W₁'.CanBeJoined W₁'' a b := by
  intro A A' B B' hA hA' hB hB' f hf hfB
  obtain ⟨g, hg, g', hg', v, v', c, hv, hv', hgv, hgv', hvv⟩ :=
    h A A' B B' hA hA' (h'.symm.isAsymptotic hB) (h''.symm.isAsymptotic hB') f hf hfB
  obtain ⟨d, hd⟩ := h'.exists_map_eq c
  obtain ⟨d', hd'⟩ := h''.exists_map_eq c
  refine ⟨g, hg, g', hg', v, v', max d d', hv, hv', fun k t y ht => ?_, fun k t y ht => ?_, hvv⟩
  · obtain ⟨t', ht', h1⟩ := hd k t ((le_max_left d d').trans_lt ht)
    exact (congrArg g (h1 y)).trans (hgv k t' y ht')
  · obtain ⟨t', ht', h1⟩ := hd' k t ((le_max_right d d').trans_lt ht)
    exact (congrArg g' (h1 y)).trans (hgv' k t' y ht')

end FurtherProofs.Orbifold.QuaternionBundle.Ends
