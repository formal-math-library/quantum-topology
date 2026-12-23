/-
All pairs of bundles over the halves of a neck with pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedForms

/-!
# All pairs of bundles over the halves of a neck

Without some points a pair of bundles over the halves of a neck is that of many pairs: near each of
the points the bundles may be filled in several ways.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.AreAllPairs`: all such pairs with pairs of solutions.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle.Ends (Puncture)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {L R L' R' : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [T2Space L]
  [MeasurableSpace L] [BorelSpace L] [TopologicalSpace R] [OrbifoldSpace I R] [T2Space R]
  [MeasurableSpace R] [BorelSpace R] [TopologicalSpace L'] [OrbifoldSpace I L']
  [TopologicalSpace R'] [OrbifoldSpace I R'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' ι ι' : Type} {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {N₀ : ι → SliceDatum J} {N₀' : ι' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ}
  -- the two parts
  {T : MetricFrame I L 4} {S : MetricFrame I R 4} {F : QuaternionBundle T} {G : QuaternionBundle S}
  {W : F.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {U : G.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q : Family F Unit} {P : Family G Unit} {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GN : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GN' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  -- the two parts without some points
  {T' : MetricFrame I L' 4} {S' : MetricFrame I R' 4} {F' : QuaternionBundle T'}
  {G' : QuaternionBundle S'}
  {W' : F'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => K) N) N₀)
    (Sum.elim (Sum.elim (fun _ => 1) ε) fun _ => 1)}
  {U' : G'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => K) N') N₀')
    (Sum.elim (Sum.elim (fun _ => -1) ε') fun _ => 1)}
  {i : OpenPartialHomeomorph L' L} {j : OpenPartialHomeomorph R' R} {p : ι → L} {q : ι' → R}
  {C D : Set L} {C' D' : Set R}

variable (W' U' W U i j p q D D' GK GN GN') in
/-- Let pairs of bundles over the two halves of a neck be the same as the given pair without the
points `p` and `q`, and the same near `C` and `C'`.  Each such pair with a pair of solutions is
isomorphic to exactly one of the pairs `F₁ k`, `G₁ k`, with a pair of solutions there. -/
structure AreAllPairs (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) (hQ : Q.IsWithin C)
    (hC' : IsClosed C') (hU : ∀ x, 0 < U.time x → x ∈ C') (hP : P.IsWithin C') {β : Type}
    {T₁ : β → MetricFrame I L 4} {F₁ : ∀ k, QuaternionBundle (T₁ k)}
    (hF : ∀ k, (F₁ k).IsRelative F C) {S₁ : β → MetricFrame I R 4}
    {G₁ : ∀ k, QuaternionBundle (S₁ k)} (hG : ∀ k, (G₁ k).IsRelative G C') : Prop where
  eq_of_areCarried {k l : β} {s t} {A B : L → FormSpace} {A' B' : R → FormSpace} :
    (Quot.mk _ A, Quot.mk _ A') ∈ orbitPairs ((hF k).ends W hW) ((hG k).ends U hU)
      ((hF k).carryFamily hC hQ) ((hG k).carryFamily hC' hP) GK GN GN' s t →
    (Quot.mk _ B, Quot.mk _ B') ∈ orbitPairs ((hF l).ends W hW) ((hG l).ends U hU)
      ((hF l).carryFamily hC hQ) ((hG l).carryFamily hC' hP) GK GN GN' s t →
    ((hF k).ends W hW).AreCarried ((hF l).ends W hW) (Sum.rec (fun _ => GK) GN) A B →
    ((hG k).ends U hU).AreCarried ((hG l).ends U hU) (Sum.rec (fun _ => GK) GN') A' B' → k = l
  exists_areCarried {T₂ : MetricFrame I L 4} {F₂ : QuaternionBundle T₂} (h : F₂.IsRelative F C)
    {S₂ : MetricFrame I R 4} {G₂ : QuaternionBundle S₂} (h' : G₂.IsRelative G C') :
    Nonempty (Puncture W' (h.ends W hW) i p D) → Nonempty (Puncture U' (h'.ends U hU) j q D') →
    ∀ {s t} {A : L → FormSpace} {A' : R → FormSpace},
    (Quot.mk _ A, Quot.mk _ A') ∈ orbitPairs (h.ends W hW) (h'.ends U hU) (h.carryFamily hC hQ)
      (h'.carryFamily hC' hP) GK GN GN' s t →
    ∃ (k : β) (B : L → FormSpace) (B' : R → FormSpace),
      (Quot.mk _ B, Quot.mk _ B') ∈ orbitPairs ((hF k).ends W hW) ((hG k).ends U hU)
        ((hF k).carryFamily hC hQ) ((hG k).carryFamily hC' hP) GK GN GN' s t ∧
      (h.ends W hW).AreCarried ((hF k).ends W hW) (Sum.rec (fun _ => GK) GN) A B ∧
      (h'.ends U hU).AreCarried ((hG k).ends U hU) (Sum.rec (fun _ => GK) GN') A' B'

end FurtherProofs.Orbifold.LongNeck
