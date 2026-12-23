/-
Signs of classes of operators are compatible with glueing at all connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldLabels

/-!
# Glueing of the linearised equations

Signs of classes of operators with limits orient the linearised equations at all connections.  If
the signs of the classes are multiplied when operators are glued, the orientations are compatible
with glueing.

## Main results

* `FurtherProofs.Orbifold.Family.exists_isGlued_signs`: a second orbifold is glued to an end.
* `FurtherProofs.Orbifold.Family.exists_isGlued_signs_swap`: the same with the second
  orbifold in the first place.
* `FurtherProofs.Orbifold.Family.isCoherent_signs`: **coherent** orientations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (AreGaugeSigns BorderFunction ImaginaryForm IsGlueing Multiplies Orientation Pieces)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (P : Family F Λ) {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {Z : Type*} [TopologicalSpace Z] {f : Λ → Z}
  {𝒟 : (∀ k, {B // (N k).term.IsCritical B}) → Z → Set (F.imaginaryForms.jets →L[ℝ] Lp
    (ImaginaryForm 4) 2 T.volume)}
  {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {σ : (∀ k, {B // (N k).term.IsCritical B}) → Z → BorderFunction F.imaginaryForms.jets (Lp
    (ImaginaryForm 4) 2 T.volume)}
  (h : AreGaugeSigns F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B}) D 𝒟 σ)
  (hf : Continuous f) (h𝒟 : ∀ l B (A : F.Field), A.1 ∈ W.near B → P.operator l A.1 ∈ 𝒟 B (f l))
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] [MeasurableSpace M₁] [BorelSpace M₁] {T₁ : MetricFrame I₁ M₁ 4}
  {F₁ : QuaternionBundle T₁} {Λ₁ : Type*} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  {P₁ : Family F₁ Λ₁} {κ₁ : Type*} {N₁ : κ₁ → SliceDatum J} {ε₁ : κ₁ → ℝ} {W₁ : F₁.Ends N₁ ε₁}
  {o₁ : ∀ x, P₁.Signs (W₁.withLimits x)} {U₁ : Set Λ₁} {B₁ : ∀ k, {B // (N₁ k).term.IsCritical B}}
  {𝒟₁ : Set (F₁.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T₁.volume)}
  {σ₁ : BorderFunction F₁.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T₁.volume)}
  (h₁ : ((W₁.nearSigns o₁ U₁ B₁).comap (continuous_subtype_val (p := fun y => F₁.theory.IsField
    y.1.2))).IsGivenBy (fun _ => 𝒟₁) fun _ => σ₁) {ι : Type*} {l : Filter ι} {c : ℤ}
  {B C : ∀ k, {B // (N k).term.IsCritical B}}
include h₁

/-- **The orientations are compatible with glueing** of a second orbifold. -/
theorem exists_isGlued_signs
    {Q : ι → Pieces F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)
      (F.imaginaryForms.jets × F₁.imaginaryForms.jets)
      (Lp (ImaginaryForm 4) 2 T.volume × Lp (ImaginaryForm 4) 2 T₁.volume)}
    (hQ : ∀ z, IsGlueing l Q (𝒟 C z) (𝒟 B z) 𝒟₁)
    (hc : ∀ z, Multiplies l Q c (𝒟 C z) (σ C z) (𝒟 B z) (σ B z) 𝒟₁ σ₁) (a : Λ) :
    ∃ U ∈ 𝓝 a, Orientation.IsGlued l Q (fun _ _ _ => c)
      (fun _ => W.nearSigns (P.signs W h hf h𝒟) U C) (W.nearSigns (P.signs W h hf h𝒟) U B)
        (W₁.nearSigns o₁ U₁ B₁) := by
  obtain ⟨V, hV, h2⟩ := (h.orientsMoving C).exists_nhds_isGlued hQ hc (f a)
  refine ⟨f ⁻¹' V, hf.continuousAt hV, .of_subtype (hQ (f a)).isExhausting
    (fun hS hi => P.isField_of_isInvertible hS hi) (fun hS hi => P.isField_of_isInvertible hS hi)
      (fun hS hi => P₁.isField_of_isInvertible hS hi) ?_⟩
  exact h2 (f := fun y => f y.1.1.1) (g := fun y _ => f y.1.1.1) (fun y => y.1.2.1)
    (fun y _ => y.1.2.1) (P.isGivenBy_signs W h hf h𝒟 _ C)
      (fun _ => P.isGivenBy_signs W h hf h𝒟 _ B) fun _ => h₁

/-- The same with the second orbifold in the first place. -/
theorem exists_isGlued_signs_swap
    {Q : ι → Pieces F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)
      (F₁.imaginaryForms.jets × F.imaginaryForms.jets)
      (Lp (ImaginaryForm 4) 2 T₁.volume × Lp (ImaginaryForm 4) 2 T.volume)}
    (hQ : ∀ z, IsGlueing l Q (𝒟 C z) 𝒟₁ (𝒟 B z))
    (hc : ∀ z, Multiplies l Q c (𝒟 C z) (σ C z) 𝒟₁ σ₁ (𝒟 B z) (σ B z)) (a : Λ) :
    ∃ U ∈ 𝓝 a, Orientation.IsGlued l Q (fun _ _ _ => c)
      (fun _ => W.nearSigns (P.signs W h hf h𝒟) U C) (W₁.nearSigns o₁ U₁ B₁)
        (W.nearSigns (P.signs W h hf h𝒟) U B) := by
  obtain ⟨V, hV, h2⟩ := (h.orientsMoving C).exists_nhds_isGlued hQ hc (f a)
  refine ⟨f ⁻¹' V, hf.continuousAt hV, .of_subtype (hQ (f a)).isExhausting
    (fun hS hi => P.isField_of_isInvertible hS hi) (fun hS hi => P₁.isField_of_isInvertible hS hi)
      (fun hS hi => P.isField_of_isInvertible hS hi) ?_⟩
  exact h2 (f := fun y => f y.1.1.1) (g := fun _ y => f y.1.1.1) (fun y => y.1.2.1)
    (fun _ y => y.1.2.1) (P.isGivenBy_signs W h hf h𝒟 _ C) (fun _ => h₁)
      fun _ => P.isGivenBy_signs W h hf h𝒟 _ B

omit h₁

open Classical in
/-- **The orientations are coherent** if the signs of the classes are multiplied when operators over
the cylinders are glued to the ends. -/
theorem isCoherent_signs {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (N k).Signs}
    {𝒟₀ : ∀ k, {B // (N k).term.IsCritical B} → {B // (N k).term.IsCritical B} →
      Set ((N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
        Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {σ₀ : ∀ k, {B // (N k).term.IsCritical B} → {B // (N k).term.IsCritical B} →
      BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (h₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k)
      j).term.IsCritical B}), (((N k).cylinder.nearSigns (o₀ k) univ x).comap
        (continuous_subtype_val
          (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
            (fun _ => 𝒟₀ k (x (.inl 0)) (x (.inr 0))) fun _ => σ₀ k (x (.inl 0)) (x (.inr 0)))
    (hin : ∀ {k}, ε k = -1 → ∀ B C z, IsGlueing atTop (W.pieces k) (𝒟 (update B k C) z) (𝒟 B z)
      (𝒟₀ k C (B k)) ∧ Multiplies atTop (W.pieces k) (W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧)
        (𝒟 (update B k C) z) (σ (update B k C) z) (𝒟 B z) (σ B z) (𝒟₀ k C (B k)) (σ₀ k C (B k)))
    (hout : ∀ {k}, ε k = 1 → ∀ B C z, IsGlueing atTop (W.piecesSwap k) (𝒟 (update B k C) z)
      (𝒟₀ k (B k) C) (𝒟 B z) ∧ Multiplies atTop (W.piecesSwap k)
        (W.changeSign r d (fun j => ⟦B j⟧) k ⟦C⟧) (𝒟 (update B k C) z) (σ (update B k C) z)
          (𝒟₀ k (B k) C) (σ₀ k (B k) C) (𝒟 B z) (σ B z)) :
    W.IsCoherent r d o₀ P (P.signs W h hf h𝒟) where
  isInvariant := P.isInvariant_signs W h hf h𝒟
  incoming l B k C hk := P.exists_isGlued_signs W h hf h𝒟 (h₀ k _)
    (fun z => (hin hk B C z).1) (fun z => (hin hk B C z).2) l
  outgoing l B k C hk := P.exists_isGlued_signs_swap W h hf h𝒟 (h₀ k _)
    (fun z => (hout hk B C z).1) (fun z => (hout hk B C z).2) l

end FurtherProofs.Orbifold.Family
