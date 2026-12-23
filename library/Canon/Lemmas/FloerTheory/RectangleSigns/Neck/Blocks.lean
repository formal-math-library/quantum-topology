/-
The borders of the pieces as blocks of long necks.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.RelSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PatchedValue

/-!
# Blocks at a long neck

If each form of a piece is, on the good unknowns, a bounded form that sees a window of heights,
then all borders of the piece have blocks in the glued strips, up to every error, along any family
of necks whose lengths go to infinity.

## Main definitions

* `FloerTheory.RectangleSigns.HasWindows`: realisations whose forms see windows.

## Main results

* `FloerTheory.RectangleSigns.hasBlocks_neckPatching`: the blocks.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U₁ T₁ : Type*} [AddCommGroup U₁] [Module ℝ U₁]
  [AddCommGroup T₁] [Module ℝ T₁] {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁}
  {Q0₁ : Set (U₁ → ℝ)}

/-- Each form is, on the good unknowns, a bounded form that sees a window of heights. -/
def HasWindows {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀}
    (R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d hC₀ p)
      (Lp (Fin d → ℂ) p (puncturedMeasure C₀))) : Prop :=
  ∀ q ∈ Q0₁, ∃ (w : ℝ) (ℓ : PuncturedSections d hC₀ p →L[ℝ] ℝ),
    IsSeenWithin w ℓ ∧ ∀ u : U0₁, q u = ℓ (R₁.emb u)

/-- A window is seen within every larger one. -/
theorem IsSeenWithin.mono {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀} {w w' : ℝ}
    {φ : PuncturedSections d hC₀ p →L[ℝ] ℝ} (h : IsSeenWithin w φ) (hw : w ≤ w') :
    IsSeenWithin w' φ :=
  fun ξ hξ => h ξ fun x hx hxw => hξ x hx (hxw.trans hw)

/-- The equations of a border are forms that see one window. -/
theorem HasWindows.exists_isSeenWithin {C₀ : Finset ℝ} {hC₀ : IsSpaced C₀}
    {R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d hC₀ p)
      (Lp (Fin d → ℂ) p (puncturedMeasure C₀))} (h : HasWindows R₁) {n : ℕ}
    {Q : U₁ → Fin n → ℝ} (hQ : ∀ i, (fun u => Q u i) ∈ Q0₁) :
    ∃ (w : ℝ) (ℓ : Fin n → PuncturedSections d hC₀ p →L[ℝ] ℝ),
      (∀ i, IsSeenWithin w (ℓ i)) ∧ ∀ i, ∀ u : U0₁, Q u i = ℓ i (R₁.emb u) := by
  choose w ℓ hw hℓ using fun i => h _ (hQ i)
  exact ⟨∑ i, |w i|, ℓ, fun i => (hw i).mono ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))), hℓ⟩

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {ι : Type*} {l : Filter ι}

/-- **The borders of both pieces have blocks** along necks of lengths going to infinity. -/
theorem hasBlocks_neckPatching (hp' : p ≠ ⊤) {T : ι → ℝ} (hT : Tendsto T l atTop)
    {C' : ι → Finset ℝ} (hC' : ∀ k, IsSpaced (C' k)) (hN : ∀ k, IsLongNeck C (T k))
    (hG : ∀ k, gluePunctures C (T k) = C' k) :
    (∀ {R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d (hC false) p)
        (Lp (Fin d → ℂ) p (puncturedMeasure (C false)))}, HasWindows R₁ →
      HasBlocks (fun k (_ : ℝ) => neckPatching d p hC (hC' k) (hN k) (hG k)) l R₁
        fun _ => banachRealisation _ _) ∧
    ∀ {R₂ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d (hC true) p)
        (Lp (Fin d → ℂ) p (puncturedMeasure (C true)))}, HasWindows R₂ →
      HasBlocks (fun k (_ : ℝ) => (neckPatching d p hC (hC' k) (hN k) (hG k)).swap) l R₂
        fun _ => banachRealisation _ _ := by
  constructor
  · intro R₁ h₁ m n ψ Q hψ hQ
    obtain ⟨w, ℓ, hw, hℓ⟩ := h₁.exists_isSeenWithin hQ
    refine ⟨ℓ, hℓ, fun δ hδ => ?_⟩
    refine (exists_isBlock_neckPatching hC hp' (fun j => R₁.tgt ⟨ψ j, hψ j⟩)
      (e' := (Fin.elim0 : Fin 0 → _)) (ℓ' := (Fin.elim0 : Fin 0 → _)) hw (fun i => i.elim0)
      hδ).elim fun L hL => ?_
    filter_upwards [hT.eventually_ge_atTop L] with k hk
    exact ⟨_, _, _, _, continuousOn_const, continuousOn_const, fun τ _ =>
      ⟨isBorderBlock_pushBorder hψ (hL _ hk (hN k) (hC' k) (hG k)).1, fun j _ => rfl⟩⟩
  · intro R₂ h₂ m n ψ Q hψ hQ
    obtain ⟨w, ℓ, hw, hℓ⟩ := h₂.exists_isSeenWithin hQ
    refine ⟨ℓ, hℓ, fun δ hδ => ?_⟩
    refine (exists_isBlock_neckPatching hC hp' (Fin.elim0 : Fin 0 → _)
      (fun j => R₂.tgt ⟨ψ j, hψ j⟩) (ℓ := (Fin.elim0 : Fin 0 → _)) (fun i => i.elim0) hw
      hδ).elim fun L hL => ?_
    filter_upwards [hT.eventually_ge_atTop L] with k hk
    exact ⟨_, _, _, _, continuousOn_const, continuousOn_const, fun τ _ =>
      ⟨isBorderBlock_pushBorder hψ (hL _ hk (hN k) (hC' k) (hG k)).2, fun j _ => rfl⟩⟩

end FloerTheory.RectangleSigns

end
