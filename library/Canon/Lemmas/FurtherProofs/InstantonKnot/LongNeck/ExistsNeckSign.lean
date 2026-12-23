/-
The signs of longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OneNeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PairNeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniqueNeckSign

/-!
# The existence of the signs of long necks

Coherent orientations are given on a four-manifold with a long neck and on both halves.  By the
union law the signs on longer and longer necks are the products of the signs on the halves, up to
one more sign for each length, and this sign is the same for all metrics and perturbations.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isNeckSign`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}

/-- **Longer and longer necks have signs `χ i`**, which are the same for all families. -/
theorem exists_isNeckSign [Finite η] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice]
    [DecidableEq η] [DecidableEq κ] [DecidableEq κ'] (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular) (hE₁ : finrank ℝ E₁ = 4)
    (hE₂ : finrank ℝ E₂ = 4) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
    {dN' : ∀ k, (N' k).CriticalClass → ZMod 2}
    (hdK : ∀ k, (K k).cylinder.HasParity ((K k).family Unit) fun x =>
      dK k (x (.inl 0)) + dK k (x (.inr 0)))
    (hdN : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      dN k (x (.inl 0)) + dN k (x (.inr 0)))
    (hdN' : ∀ k, (N' k).cylinder.HasParity ((N' k).family Unit) fun x =>
      dN' k (x (.inl 0)) + dN' k (x (.inr 0)))
    (hq : ∀ (a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2)
      (a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2), ChangesBy (Sum.rec dK dN) a' →
        ChangesBy (Sum.rec dK dN') a'' → IsUnionDegree ε ε' q' q'' q dK dN dN' a' a''
          fun z x y => a' (Sum.rec z x) * a'' (Sum.rec z y))
    {oK : ∀ k, (K k).Signs} {oN : ∀ k, (N k).Signs} {oN' : ∀ k, (N' k).Signs}
    (σ : W.SignSystem Q q (Sum.rec dN dN') (Sum.rec oN oN'))
    (σ' : W'.SignSystem Q' q' (Sum.rec dK dN) (Sum.rec oK oN))
    (σ'' : W''.SignSystem Q'' q'' (Sum.rec dK dN') (Sum.rec oK oN')) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ IsNeckSign hX hW S l ha σ σ' σ'' χ := by
  have exist {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
      [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'}
      {P'' : Family F'' Λ''} (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
      (h1' : ∀ m x, 0 < W'.time x → (P'.metric m).toFun x = 1)
      (h1'' : ∀ m x, 0 < W''.time x → (P''.metric m).toFun x = 1) :=
    exists_isNeckSignFor hX hW S ha hl hρ₀ hQ hQl hQ₁ hK hN hN' hE₁ hE₂ hE hE' hdK hdN hdN' hq σ σ'
      σ'' hP' hP'' h1' h1''
  by_cases h0 : ∃ (p' : Family F' Unit) (p'' : Family F'' Unit), p'.IsOver W' Q' ∧
      p''.IsOver W'' Q'' ∧ (∀ m x, 0 < W'.time x → (p'.metric m).toFun x = 1) ∧
      (∀ m x, 0 < W''.time x → (p''.metric m).toFun x = 1) ∧
      ∃ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
        (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), ∀ k, B (.inl k) = B' (.inl k)
  · obtain ⟨p', p'', hp', hp'', h1', h1'', B, B', hB⟩ := h0
    obtain ⟨χ, hχ, h2⟩ := exist hp' hp'' h1' h1''
    refine ⟨χ, hχ, h2.isNeckSign hl hρ₀ hQ hQl hQ₁ h1' h1'' (fun hP' hP'' h1' h1'' => ?_)
      fun {_ _} hp' hp'' h1' h1'' {_ _} h3 h4 =>
        h3.eventuallyEq hl hρ₀ hQ hQl hQ₁ hK hN hN' h1' h1'' h4 hB⟩
    obtain ⟨χ, -, h⟩ := exist hP' hP'' h1' h1''
    exact ⟨χ, h⟩
  · exact ⟨1, fun _ => rfl, fun {Λ' Λ''} _ _ _ _ _ _ P' P'' hP' hP'' h1' h1'' P _ _ _ _ B B' hB =>
      (h0 ⟨_, _, hP'.comp (f := fun _ => 0) contDiff_const,
        hP''.comp (f := fun _ => 0) contDiff_const, fun _ => h1' 0, fun _ => h1'' 0, B, B',
        hB⟩).elim⟩

end FurtherProofs.InstantonKnot.LongNeck
