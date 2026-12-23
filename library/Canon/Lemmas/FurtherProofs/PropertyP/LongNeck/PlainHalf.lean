/-
Halves of twisted spaces with solutions and without insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LinearUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedNet

/-!
# Solutions without insertions

Two halves without insertions, with solutions which are equal on the neck, are glued.  Their sign is
the same for two data which are related by double-valued gauge transformations.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.plain`: a half without insertions.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_plain`: disjoint unions.
* `FurtherProofs.PropertyP.TwistedHalf.glues_plain`: solutions which are equal on the neck.
* `FurtherProofs.PropertyP.TwistedHalf.exists_hasSign_plain`: two data have the same sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- There is one family of no insertions. -/
instance Insertions.instUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G]
    [MulAction G M] {ι κ Φ : Type*} [IsEmpty ι] : Unique (Insertions e G ι κ Φ) where
  default := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  uniq C := by
    obtain ⟨b, -⟩ := C
    obtain rfl : b = isEmptyElim := Subsingleton.elim _ _
    congr <;> subsingleton

instance {α : Type*} : IsEmpty (Fin ([] : List α).length) := inferInstanceAs (IsEmpty (Fin 0))

namespace TwistedHalf

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The half `L` with the connection `D`, which is its own limit on the neck, and without
insertions. -/
abbrev plain (ϑ : Type) (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) (D : Fin 4 → L.toPiece → ℍ[ℝ]) :
    SolvedHalf ϑ f A c where
  toTwistedHalf := L
  places := []
  perturbation := P
  insertions := default
  form := D
  limit := D
  point := isEmptyElim
  gauge := 1

variable {ϑ : Type} [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {S : SliceTerm hf pairTwist} {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece]

section Sum

variable {α : Type} [Fintype α] [Nonempty α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
  {b : ∀ a, K a → ℍ[ℝ]} [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)] {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ}
  {S' : ∀ a, SliceTerm (he a) pairTwist} {M : ∀ a, TwistedHalf (e a) (B a) (b a)}
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece] {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}
  {P : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {D : ∀ a, Fin 4 → (M a).toPiece → ℍ[ℝ]}

/-- **Solutions on a disjoint union.** -/
theorem IsSum.exists_plain (h : L.IsSum M φ j)
    (hS : ∀ a D i y, S.toFun D i (φ a y) = (S' a).toFun (fun i y => D i (φ a y)) i y)
    (hS' : ∀ a D d i y, S.deriv D d i (φ a y) =
      (S' a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
    {V : ∀ a, Set (K a)} (hM : ∀ a, ((M a).plain ϑ (P a) (D a)).IsRegular (S' a) (V a)) :
    ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) (D' : Fin 4 → L.toPiece → ℍ[ℝ])
      (g : _), (L.plain ϑ P' D').IsSum (fun a => (M a).plain ϑ (P a) (D a)) φ j g ∧
        (L.plain ϑ P' D').IsRegular S (⋃ a, φ a '' V a) := by
  have : IsEmpty (Σ a, Fin ((M a).plain ϑ (P a) (D a)).places.length) :=
    ⟨fun x => x.2.elim0⟩
  obtain ⟨P', C, D', D'', p, w, h1, h2⟩ := TwistedHalf.IsSum.exists_solvedHalf
    (M := fun a => (M a).plain ϑ (P a) (D a)) h hS hS' hM (l := []) (Equiv.equivOfIsEmpty _ _)
    fun _ => isEmptyElim
  obtain rfl : C = default := Subsingleton.elim _ _
  obtain rfl : p = isEmptyElim := Subsingleton.elim _ _
  obtain rfl : w = 1 := by
    funext y
    obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 y
    exact h1.gauge_eq a y
  obtain rfl : D'' = D' := by
    funext i x
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma h.bijective x
    exact (h1.limit_eq a i x).trans (h1.form_eq a i x).symm
  exact ⟨P', D'', _, h1, h2⟩

end Sum

variable {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ} {S₁ : SliceTerm hf pairTwist}
  {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {P P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {Q Q₁ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {V V' V₁ V₁' : Set N}
  {ξ ξ₁ : Fin 4 → L.toPiece → ℍ[ℝ]} {η η₁ : Fin 4 → R.toPiece → ℍ[ℝ]}
  (hL : (L.plain ϑ P ξ).IsRegular S V) (hR : (R.plain ϑ Q η).IsRegular (S.reverse hf') V')
include hL hR

/-- Data without insertions on a union. -/
private theorem exists_isDataUnion_plain {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ} {T : ℝ} (hT : 2 ≤ T)
    (h : L.IsUnion R X i k T) (hσ : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame
      i k L.neckTime R.neckTime σ T) : ∃ P', L.IsDataUnion R X i k σ T P Q P'
        (default : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin (L.plain ϑ P ξ).places.length) ϑ ℂ)
        (default : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin (R.plain ϑ Q η).places.length) ϑ ℂ)
        default := by
  obtain ⟨D, hD⟩ := exists_abs_deriv_halfCut_le
  obtain ⟨P', h1, h2, h3, h4, -, h6⟩ := exists_perturbation_union SliceTerm.reverse_toFun_neg
    SliceTerm.reverse_deriv_neg hL.isCountData.isEndTerm hR.isCountData.isEndTerm
    hL.isCountData.exists_hasDomain hR.isCountData.exists_hasDomain hD hT hσ h.apply_neck
  exact ⟨P', hσ, h.apply_neck, h1, h2, h3, h4.1,
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, h6⟩

variable (h : ∀ n t t' y, 1 ≤ t → 1 ≤ t' → ξ n (L.neck (t, y)) = η n (R.neck (t', y)))
include h

private theorem isMatching_plain : (L.plain ϑ P ξ).IsMatching (R.plain ϑ Q η) 1 1 := by
  refine ⟨one_mem _, one_mem _, ?_, ?_, fun n t t' y ht ht' => ?_, fun y => ⟨1, fun _ _ _ _ => ?_⟩⟩
  · simpa only [gaugeTransform_one] using hL.isRegularToward
  · simpa only [gaugeTransform_one] using hR.isRegularToward
  · simpa only [gaugeTransform_one] using h n t t' y ht ht'
  · simp

/-- The glued solution. -/
private theorem gluedForm_plain {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ} {T : ℝ} (hT : 4 ≤ T)
    {P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin 0) ϑ ℂ}
    {C' : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin 0) ϑ ℂ} {C₀}
    (hX : L.IsDataUnion R X i k σ T P Q P' C C' C₀) :
    IsConnection (𝓡 4) pairTwist (gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ ξ η η) ∧
      (∃ K, ∀ n z, ‖gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ ξ η η n z‖ ≤ K) ∧
      (∀ x, L.neckTime x ≤ T → ∀ n,
        gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ ξ η η n (i x) = ξ n x) ∧
      ∀ x, R.neckTime x ≤ T → ∀ n,
        gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ ξ η η n (k x) = η n x := by
  have h1 : ∀ {M : Type} (s : M → ℝ) (a : Fin 4 → M → ℍ[ℝ]), truncate s (T / 4) a a = a :=
    fun s a => funext₂ fun i x => by simp [truncate, interpolate]
  have h2 := fun n z => hX.symm_eq_symm (h n) (z := z)
  have h3 := hL.isRegularToward.isSolution.isConnection
  have h4 := hR.isRegularToward.isSolution.isConnection
  obtain ⟨K, hK⟩ := hL.isRegularToward.exists_norm_le
  obtain ⟨K', hK'⟩ := hR.isRegularToward.exists_norm_le
  refine ⟨hX.isLongNeck.isConnection_gluedForm (by linarith) (by linarith) h2 h3 h3 h4 h4,
    ⟨max K K', norm_gluedForm_le (fun m z => ?_) fun m z => ?_⟩, fun x hx n => ?_, fun x hx n => ?_⟩
  · rw [h1]
    exact (hK m z).trans (le_max_left _ _)
  · rw [h1]
    exact (hK' m z).trans (le_max_right _ _)
  · rw [hX.isLongNeck.gluedForm_left (by linarith) (by linarith) h2 (by linarith), h1]
  · rw [hX.isLongNeck.gluedForm_right (by linarith) (by linarith) h2 (by linarith), h1]

variable [Nonempty N]

/-- **Solutions which are equal on the neck** are glued. -/
theorem glues_plain : (L.plain ϑ P ξ).Glues (R.plain ϑ Q η) := by
  refine ⟨⟨1, 1, isMatching_plain hL hR h⟩, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with T hT
  obtain ⟨X, i, k, hX⟩ := L.exists_isUnion R (one_le_two.trans hT)
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  obtain ⟨P', hP'⟩ := exists_isDataUnion_plain hL hR hT hX hσ
  exact ⟨X, i, k, σ, P', default, hP', hX.complexField_left, hX.complexField_right⟩

/-- **Two data have the same sign**, if they are related by double-valued gauge transformations. -/
theorem exists_hasSign_plain (hL₁ : (L.plain ϑ P₁ ξ₁).IsRegular S₁ V₁)
    (hR₁ : (R.plain ϑ Q₁ η₁).IsRegular (S₁.reverse hf') V₁')
    (h₁ : ∀ n t t' y, 1 ≤ t → 1 ≤ t' → ξ₁ n (L.neck (t, y)) = η₁ n (R.neck (t', y)))
    {w : L.toPiece → ℍ[ℝ]} {w' : R.toPiece → ℍ[ℝ]} (hw : IsLinearGauge P P₁ w ξ ξ₁)
    (hw' : IsLinearGauge Q Q₁ w' η η₁)
    (hww' : ∀ t t' y, 1 ≤ t → 1 ≤ t' → w (L.neck (t, y)) = w' (R.neck (t', y)) ∨
      w (L.neck (t, y)) = -w' (R.neck (t', y))) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) : ∃ s : ℤˣ,
      SolvedHalf.HasSign U (L.plain ϑ P ξ) (R.plain ϑ Q η) s ∧
      SolvedHalf.HasSign U (L.plain ϑ P₁ ξ₁) (R.plain ϑ Q₁ η₁) s := by
  obtain ⟨a, b, ha, hb, hs⟩ := SolvedHalf.exists_hasSign (κ := Unit) (κ' := Unit) hU (fun _ => hL)
    (fun _ => hR) fun _ _ => glues_plain hL hR h
  obtain ⟨a', b', -, -, hs'⟩ := SolvedHalf.exists_hasSign (κ := Unit) (κ' := Unit) hU
    (fun _ => hL₁) (fun _ => hR₁) fun _ _ => glues_plain hL₁ hR₁ h₁
  replace hs := hs () ()
  replace hs' := hs' () ()
  obtain ⟨s, hs0⟩ : ∃ s : ℤˣ, (s : ℤ) = a () * b () := by
    rcases ha () with h1 | h1 <;> rcases hb () with h2 | h2 <;> rw [h1, h2]
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩]
  rw [← hs0] at hs
  refine ⟨s, hs, ?_⟩
  obtain ⟨T, ⟨h2, h3⟩, hT⟩ := (((hs _ _ (isMatching_plain hL hR h)).and
    (hs' _ _ (isMatching_plain hL₁ hR₁ h₁))).and (hU (eventually_ge_atTop 4))).exists
  obtain ⟨X, i, k, hX⟩ := L.exists_isUnion R (T := T) (by linarith)
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  obtain ⟨P', hP⟩ := exists_isDataUnion_plain hL hR (by linarith) hX hσ
  obtain ⟨P₁', hP₁⟩ := exists_isDataUnion_plain hL₁ hR₁ (by linarith) hX hσ
  have h4 := (h2 ⟨X, i, k, σ, P', default, hP, hX.complexField_left, hX.complexField_right⟩).symm
  have h5 := h3 ⟨X, i, k, σ, P₁', default, hP₁, hX.complexField_left, hX.complexField_right⟩
  suffices h6 : (s : ℤ) = a' () * b' () by rwa [h6]
  refine h4.trans (Eq.trans ?_ h5)
  simp only [SolvedHalf.Union.sign, gaugeTransform_one]
  obtain ⟨h6, h7, h8, h9⟩ := gluedForm_plain hL hR h hT hP
  obtain ⟨h6', h7', h8', h9'⟩ := gluedForm_plain hL₁ hR₁ h₁ hT hP₁
  obtain ⟨W, hW⟩ := hP.exists_isLinearGauge hP₁ hX (by linarith) hw hw' hww'
    hL.isRegularToward.isSolution.isConnection hL₁.isRegularToward.isSolution.isConnection
    hR.isRegularToward.isSolution.isConnection hR₁.isRegularToward.isSolution.isConnection h6 h6'
    h8 h8' h9 h9'
  obtain ⟨N₀, hN₀⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  exact insertionSign_eq_of_isDoubleGauge X.isTwist hK₀ X.denseRange_smoothJet hP.isAdmissible
    hP₁.isAdmissible X.isComplexField hP.hasCompactDomain X.isExhaustion hN₀ h6 h6' h7 h7'
    hW.isDoubleGauge (fun a ha => hW.deriv_eq ha) isEmptyElim isEmptyElim (Subsingleton.elim _ _)

end TwistedHalf

end FurtherProofs.PropertyP
