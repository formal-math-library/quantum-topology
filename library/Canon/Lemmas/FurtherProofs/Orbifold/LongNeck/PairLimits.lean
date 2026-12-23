/-
Solutions on four-orbifolds with longer and longer necks tend to pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OldInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.InnerPairs

/-!
# Regular families on long necks if all strata reach the ends

On longer and longer necks let the families on both halves be regular, and let all strata of the
halves reach the ends.  Then solutions of dimension at most zero tend to pairs of solutions of
dimension zero with the same limits on the neck, and in the end the families on the whole are
regular.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.hasPairLimits`: the pairs.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_isRegularOver`: regular families.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η]
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) {ν ν' : ℕ} (hL : HasIndexStep ν I₁ L)
  (hR : HasIndexStep ν' I₂ R)
  (hW' : ∀ U : Set L, IsClopenOnStrata I₁ U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hW'' : ∀ U : Set R, IsClopenOnStrata I₂ U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hΦ' : finrank ℝ Φ' < ν) (hΦ'' : finrank ℝ Φ'' < ν') {U' : Set Λ'} {U'' : Set Λ''}
  (hQ' : Q'.IsRegularOver W' c' U' 0) (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
include h hK hN hN' hL hR hW' hW'' hΦ' hΦ'' hQ' hQ''

/-- **Pairs of solutions as limits** on longer and longer necks. -/
theorem IsStretching.hasPairLimits (hJ : ∀ a b, W'.CanBeJoined W'' a b) :
    HasPairLimits l X W' W'' W (Q'.problem c') (Q''.problem c'')
      (fun i => (Q i).problem (c i)) (closure U' ×ˢ closure U'') x y :=
  h.hasPairLimits_of_hasInnerLimits hK hN hN'
    (hQ'.isRegularOn.hasInnerLimits (Sum.rec hK hN) hL hW')
    (hQ''.isRegularOn.hasInnerLimits (Sum.rec hK hN') hR hW'') hΦ' hΦ'' hQ' hQ'' (.inr hJ)

/-- **Families on long necks** are regular if the families on both halves are. -/
theorem IsStretching.eventually_isRegularOver (hJ : ∀ a b, W'.CanBeJoined W'' a b)
    (hQ : ∀ i, (Q i).IsCylindrical (W i)) :
    ∀ᶠ i in l, (Q i).IsRegularOver (W i) (c i) (U' ×ˢ U'') 0 :=
  h.eventually_isRegularOver_of_hasInnerLimits hK hN hN'
    (hQ'.isRegularOn.hasInnerLimits (Sum.rec hK hN) hL hW')
    (hQ''.isRegularOn.hasInnerLimits (Sum.rec hK hN') hR hW'') hΦ' hΦ'' hQ' hQ''
    (fun U hU => hW' U (isClopenOnStrata hU)) (fun U hU => hW'' U (isClopenOnStrata hU)) (.inr hJ)
    hQ

end FurtherProofs.Orbifold.LongNeck
