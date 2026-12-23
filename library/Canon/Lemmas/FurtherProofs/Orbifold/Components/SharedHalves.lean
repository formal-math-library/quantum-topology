/-
Long necks whose ends are joined as a whole and in parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SerialDegree

/-!
# The signs over the halves of long necks

Two four-orbifolds are joined in long necks.  The ends at the neck are listed in two ways: as whole
ends, and as ends whose slices are the parts.  For both lists the signs over the halves have the
same products, those over the whole orbifolds.

## Main result

* `FurtherProofs.Orbifold.LongNeck.mul_eq_mul`: **the products of the signs over the halves.**
-/

open Filter MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm MultipliesAlong corner)

noncomputable section

namespace FurtherProofs.Orbifold

section Abstract

open FurtherProofs.InstantonKnot (Pieces)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ χ' : ι → ℤ}
  {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {σ : ∀ i, BorderFunction (E i) (F i)} {𝒟₁ 𝒟₁' : Set (E₁ →L[ℝ] F₁)}
  {σ₁ σ₁' : BorderFunction E₁ F₁} {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {σ₂ σ₂' : BorderFunction E₂ F₂}

/-- The signs on the halves of the same glued operators. -/
private theorem exists_mul_eq (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (h' : MultipliesAlong l P χ' 𝒟 σ 𝒟₁' σ₁' 𝒟₂' σ₂') {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (h₁ : corner S₁ ∈ 𝒟₁) (h₂ : corner S₂ ∈ 𝒟₂)
    (h₁' : corner S₁ ∈ 𝒟₁') (h₂' : corner S₂ ∈ 𝒟₂') (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    ∃ i, χ i * (σ₁ S₁ * σ₂ S₂) = χ' i * (σ₁' S₁ * σ₂' S₂) := by
  obtain ⟨ε, hε, f⟩ := h.exists_eq h₁ h₂ i₁ i₂
  obtain ⟨ε', hε', f'⟩ := h'.exists_eq h₁' h₂' i₁ i₂
  obtain ⟨i, g, g', T, hT, s⟩ :=
    (f.and (f'.and (h.exists_isSplit h₁ h₂ (lt_min hε hε')))).exists
  exact ⟨i, mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) ((g T hT
    (s.mono (min_le_left _ _))).symm.trans (g' T hT (s.mono (min_le_right _ _))))⟩

end Abstract

namespace LongNeck

section Halves

open SliceDatum (Label)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  [l.NeBot] {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {ρ : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η η' κ κ' : Type*}
  [Fintype η] [Fintype η'] [Fintype κ] [Fintype κ'] [DecidableEq η] [DecidableEq η']
  [DecidableEq κ] [DecidableEq κ'] {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {DK : ∀ k, (K k).NormalSigns}
  {DK' : ∀ k, (K' k).NormalSigns} {DN : ∀ k, (N k).NormalSigns} {DN' : ∀ k, (N' k).NormalSigns}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim (fun _ => -1) fun _ => 1)} {w' : F'.TwoForm}
  {w'' : F''.TwoForm} {w : ∀ i, (F i).TwoForm} {r : κ ⊕ κ' → ℕ}
  {σ : ∀ i, (∀ k, Label (bothSigns DN DN' k).unitForm) → (T i).Metric →
    BorderFunction (F i).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T i).volume)}

/-- **The products of the signs over the halves** do not depend on the parts in which their ends are
joined. -/
theorem mul_eq_mul (hρ : Tendsto ρ l atTop) (hK : ∀ k, (K k).term.IsRegular)
    (hK' : ∀ k, (K' k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) (hwX : ∀ᶠ i in l, AreGluedForms (X i) w' w'' (w i))
    (hw : ∀ i, (W i).IsAtEnds (fun k => (bothSigns DN DN' k).unitForm) (w i))
    (hσ : ∀ i, (W i).AreFormSigns (bothSigns DN DN') r (w i) (σ i))
    {W₁ : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W₂ : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) fun _ => 1)}
    (hX : ∀ i, (X i).JoinsEnds (F i) W₁ W₂) (hW : ∀ i, (X i).HasOuterEnds W₁ W₂ (W i))
    {W₁' : F'.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W₂' : F''.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) fun _ => 1)}
    (hX' : ∀ i, (X i).JoinsEnds (F i) W₁' W₂') (hW' : ∀ i, (X i).HasOuterEnds W₁' W₂' (W i))
    (hw₁ : W₁.IsAtEnds (fun k => (bothSigns DK DN k).unitForm) w')
    (hw₂ : W₂.IsAtEnds (fun k => (bothSigns DK DN' k).unitForm) w'')
    (hw₁' : W₁'.IsAtEnds (fun k => (bothSigns DK' DN k).unitForm) w')
    (hw₂' : W₂'.IsAtEnds (fun k => (bothSigns DK' DN' k).unitForm) w'')
    {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r₁' : η' ⊕ κ → ℕ} {r₂' : η' ⊕ κ' → ℕ}
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hη' : ∀ j k, r₁' (.inl j) < r₁' (.inl k) ↔ r₂' (.inl j) < r₂' (.inl k))
    (h₁ : ∀ j k, r (.inl j) < r (.inl k) ↔ r₁ (.inr j) < r₁ (.inr k))
    (h₁' : ∀ j k, r (.inl j) < r (.inl k) ↔ r₁' (.inr j) < r₁' (.inr k))
    (h₂ : ∀ j k, r (.inr j) < r (.inr k) ↔ r₂ (.inr j) < r₂ (.inr k))
    (h₂' : ∀ j k, r (.inr j) < r (.inr k) ↔ r₂' (.inr j) < r₂' (.inr k)) {σ₁ σ₂ σ₁' σ₂'}
    (hσ₁ : W₁.AreFormSigns (bothSigns DK DN) r₁ w' σ₁)
    (hσ₂ : W₂.AreFormSigns (bothSigns DK DN') r₂ w'' σ₂)
    (hσ₁' : W₁'.AreFormSigns (bothSigns DK' DN) r₁' w' σ₁')
    (hσ₂' : W₂'.AreFormSigns (bothSigns DK' DN') r₂' w'' σ₂')
    {x : ∀ k, Label (bothSigns DK DN k).unitForm} {y : ∀ k, Label (bothSigns DK DN' k).unitForm}
    {x' : ∀ k, Label (bothSigns DK' DN k).unitForm} {y' : ∀ k, Label (bothSigns DK' DN' k).unitForm}
    (hxy : ∀ k : η, x (.inl k) = y (.inl k)) (hxy' : ∀ k : η', x' (.inl k) = y' (.inl k))
    (hx : ∀ k : κ, x (.inr k) = x' (.inr k)) (hy : ∀ k : κ', y (.inr k) = y' (.inr k))
    {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : F'.imaginaryForms.jets × (Fin p₁ → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T'.volume × (Fin q₁ → ℝ)}
    {S₂ : F''.imaginaryForms.jets × (Fin p₂ → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T''.volume × (Fin q₂ → ℝ)}
    (h₃ : corner S₁ ∈ W₁.labelClass x 1) (h₃' : corner S₁ ∈ W₁'.labelClass x' 1)
    (h₄ : corner S₂ ∈ W₂.labelClass y 1) (h₄' : corner S₂ ∈ W₂'.labelClass y' 1)
    (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible) :
    σ₁ x 1 S₁ * σ₂ y 1 S₂ = σ₁' x' 1 S₁ * σ₂' y' 1 S₂ := by
  have hd : ∑ k, (DK k).degree (x (.inl k)) = ∑ k, (DK' k).degree (x' (.inl k)) := by
    have h5 := (hσ₁.hasParity x 1 h₃ i₁).symm.trans (hσ₁'.hasParity x' 1 h₃' i₁)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h5
    exact add_right_cancel (h5.trans (congrArg _
      (Finset.sum_congr rfl fun k _ => congrArg (DN k).degree (hx k).symm)))
  let z : ∀ k, Label (bothSigns DN DN' k).unitForm :=
    Sum.rec (fun k => x (.inr k)) fun k => y (.inr k)
  have h5 := multipliesAlong_labelClass hK hN hN' (isFormDegree_serial hη h₁ h₂) hρ hX hW
    hσ₁ hσ₂ hσ hw₁ hw₂ hw hwX (x := x) (y := y) (z := z) hxy (fun _ => rfl) fun _ => rfl
  have h5' := multipliesAlong_labelClass hK' hN hN' (isFormDegree_serial hη' h₁' h₂') hρ
    hX' hW' hσ₁' hσ₂' hσ hw₁' hw₂' hw hwX (x := x') (y := y') (z := z) hxy' hx hy
  obtain ⟨_, h6⟩ := exists_mul_eq h5 h5' h₃ h₄ h₃' h₄' i₁ i₂
  simp only [hd, hx, hy] at h6
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h6

end Halves

end LongNeck

end FurtherProofs.Orbifold
