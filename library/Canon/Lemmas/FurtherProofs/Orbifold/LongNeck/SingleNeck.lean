/-
The numbers of solutions on four-orbifolds with a single long neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.InnerPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds

/-!
# Single necks over orbifolds

If the halves of a long neck are joined by one end, the number of solutions is a sum over the
limits on this end.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_number_eq_single`: the sum formula for
  a single neck.
* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_number_one_eq_single`: the same for
  numbers without signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation gluedSign)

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
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} [Finite κ]
  [Finite κ'] {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : K.IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) {ν ν' : ℕ} {U' : Set Λ'} {U'' : Set Λ''}
  (hL : Q'.HasInnerLimits W' (closure U') ν) (hR : Q''.HasInnerLimits W'' (closure U'') ν')
  (hW' : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hW'' : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
  (hJ : ∀ a b, W'.CanBeJoined W'' a b) (hΦ' : finrank ℝ Φ' < ν) (hΦ'' : finrank ℝ Φ'' < ν')
  (hQ' : Q'.IsRegularOver W' c' U' 0) (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
  (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass)
include h hK hN hN' hL hR hW' hW'' hJ hΦ' hΦ'' hQ' hQ''

/-- **The sum formula for a single neck**, if solutions on both halves have limits without bubbles.
On long necks the solutions of dimension at most zero are regular, and their number is a sum over
the limits on the neck. -/
theorem IsStretching.eventually_number_eq_single {o' : ∀ x, Q'.Signs (W'.withLimits x)}
    {o'' : ∀ x, Q''.Signs (W''.withLimits x)} {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : ∀ x, (o' x).IsInvariant) (ho'' : ∀ x, (o'' x).IsInvariant)
    (ho : ∀ i x, (o i x).IsInvariant) {χ : ι → K.CriticalClass → ℤ}
    (hχ : ∀ (l₁ : Λ') (l₂ : Λ'')
      (B : ∀ k, {B // (Sum.elim (fun _ : Fin 1 => K) N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim (fun _ : Fin 1 => K) N' k).term.IsCritical B}),
      (∀ k, B (.inl k) = B' (.inl k)) → (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
      (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) → ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂,
        Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => χ i ⟦B (.inl 0)⟧)
          (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
          (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B')) :
    ∀ᶠ i in l, ((Q i).problem (c i)).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      ((Q i).problem (c i)).number {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''}
        (o i (Sum.rec x y)).sgn = gluedSign Λ' Λ'' Φ' Φ'' * ∑ᶠ s, χ i s *
          ((Q'.problem c').number {z | z.2 ∈ W'.withLimits (Sum.rec (fun _ => s) x) ∧ z.1 ∈ U'}
              (o' (Sum.rec (fun _ => s) x)).sgn *
            (Q''.problem c'').number {z | z.2 ∈ W''.withLimits (Sum.rec (fun _ => s) y) ∧ z.1 ∈ U''}
              (o'' (Sum.rec (fun _ => s) y)).sgn) := by
  have hKN : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).IsMorse := Sum.rec (fun _ => hK) hN
  have hKN' : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N' k).IsMorse := Sum.rec (fun _ => hK) hN'
  filter_upwards [h.eventually_number_eq (fun _ => hK) hN hN' hW' hW'' hJ hQ' hQ''
    (h.hasPairLimits_of_hasInnerLimits (fun _ => hK) hN hN' hL hR hΦ' hΦ'' hQ' hQ'' (.inr hJ)) ho
    (fun x => hQ'.isCounted_of_hasInnerLimits le_rfl hKN hL hW' hΦ' (ho' x))
    (fun x => hQ''.isCounted_of_hasInnerLimits le_rfl hKN' hR hW'' hΦ'' (ho'' x))
    (χ := fun i u => χ i (u 0)) hχ] with i hi
  obtain ⟨h1, -, h2⟩ := hi
  refine ⟨h1, h2.trans ?_⟩
  rw [Ends.card_neckSigns, Nat.cast_one, mul_one]
  exact congrArg _ (finsum_comp_equiv (Equiv.funUnique (Fin 1) K.CriticalClass).symm).symm

/-- **The sum formula for a single neck** and numbers without signs. -/
theorem IsStretching.eventually_number_one_eq_single :
    ∀ᶠ i in l, ((Q i).problem (c i)).IsRegularTo
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ closure U' ×ˢ closure U''} 0 ∧
      ((Q i).problem (c i)).number
        {z | z.2 ∈ (W i).withLimits (Sum.rec x y) ∧ z.1 ∈ U' ×ˢ U''} 1 = ∑ᶠ s : K.CriticalClass,
          (Q'.problem c').number {z | z.2 ∈ W'.withLimits (Sum.rec (fun _ => s) x) ∧ z.1 ∈ U'} 1 *
            (Q''.problem c'').number
              {z | z.2 ∈ W''.withLimits (Sum.rec (fun _ => s) y) ∧ z.1 ∈ U''} 1 := by
  have hKN : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).IsMorse := Sum.rec (fun _ => hK) hN
  have hKN' : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N' k).IsMorse := Sum.rec (fun _ => hK) hN'
  filter_upwards [h.eventually_number_one_eq (fun _ => hK) hN hN' hW' hW'' hJ hQ' hQ''
    (h.hasPairLimits_of_hasInnerLimits (fun _ => hK) hN hN' hL hR hΦ' hΦ'' hQ' hQ'' (.inr hJ))
    (fun x => hQ'.isCounted_one_of_hasInnerLimits le_rfl hKN hL hW' hΦ')
    (fun x => hQ''.isCounted_one_of_hasInnerLimits le_rfl hKN' hR hW'' hΦ'')] with i hi
  obtain ⟨h1, -, h2⟩ := hi
  refine ⟨h1, h2.trans ?_⟩
  rw [Ends.card_neckSigns, Nat.cast_one, one_mul]
  exact (finsum_comp_equiv (Equiv.funUnique (Fin 1) K.CriticalClass).symm).symm

end FurtherProofs.Orbifold.LongNeck
