/-
Signs at a long neck along paths of pieces and glued operators.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Blocks

/-!
# The neck law along paths

Two pieces and the strips glued from them at necks whose lengths go to infinity run along paths of
operators, each oriented along its path.  If the patchings of the necks commute with them up to
every error, the borders pushed from framings of the pieces have the same value at both ends of
the path: the orientation of the whole times those of the pieces and the sign of reordering.  So
the sign of gluing at a neck can be read at any configuration joined to a given one by such a path,
in particular at a normal form.

## Main definitions

* `FloerTheory.RectangleSigns.neckValue`: the value of a pair of pushed borders.

## Main results

* `FloerTheory.RectangleSigns.eventually_neckValue_eq`: it is the same at both ends of a path.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {X X' W Y Y' E U₁ T₁ U₂ T₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The orientation of the border pushed from two borders of the pieces, with vectors `e`, `e'`
and forms `ℓ`, `ℓ'` on their spaces, times the orientations of the pieces and the sign of
reordering. -/
def neckValue (P : Patching X X' W Y Y' E) (o : Border W E → ℤ) (o₁ : Border U₁ T₁ → ℤ)
    (o₂ : Border U₂ T₂ → ℤ) (f : Border U₁ T₁) (e : Fin f.m → Y) (ℓ : Fin f.n → X →L[ℝ] ℝ)
    (f' : Border U₂ T₂) (e' : Fin f'.m → Y') (ℓ' : Fin f'.n → X' →L[ℝ] ℝ) : ℤ :=
  o ((pushBorder P.cutE P.resW e ℓ f.M).append (pushBorder P.cutE' P.resW' e' ℓ' f'.M)) *
    pieceValue o₁ o₂ f f'

variable [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁] [AddCommGroup U₂]
  [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂] {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁}
  {Q0₁ : Set (U₁ → ℝ)} {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}
  {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d (hC false) p)
    (Lp (Fin d → ℂ) p (puncturedMeasure (C false)))}
  {R₂ : Realisation U0₂ T0₂ Q0₂ (PuncturedSections d (hC true) p)
    (Lp (Fin d → ℂ) p (puncturedMeasure (C true)))}
  {ι : Type*} {l : Filter ι} {T : ι → ℝ} {C' : ι → Finset ℝ} {hC' : ∀ k, IsSpaced (C' k)}
  {hN : ∀ k, IsLongNeck C (T k)} {hG : ∀ k, gluePunctures C (T k) = C' k} {c : ℝ}
  {D₁ : ℝ → U₁ → T₁}
  {L₁ : ℝ → PuncturedSections d (hC false) p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (C false))}
  {D₂ : ℝ → U₂ → T₂}
  {L₂ : ℝ → PuncturedSections d (hC true) p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (C true))}
  {L : ∀ k, ℝ → PuncturedSections d (hC' k) p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (C' k))}
  {o₁ : ℝ → Border U₁ T₁ → ℤ} {o₂ : ℝ → Border U₂ T₂ → ℤ}
  {o : ∀ k, ℝ → Border (PuncturedSections d (hC' k) p)
    (Lp (Fin d → ℂ) p (puncturedMeasure (C' k))) → ℤ}

/-- **The neck law along paths.**  Eventually, for framings of the pieces at both ends of the
paths whose forms see windows, the pushed borders have one value. -/
theorem eventually_neckValue_eq (hp : 2 < p) (hp' : p ≠ ⊤) (hT : Tendsto T l atTop)
    (hw₁ : HasWindows R₁) (hw₂ : HasWindows R₂) (hQ₁ : (fun _ => (0 : ℝ)) ∈ Q0₁)
    (hQ₂ : (fun _ => (0 : ℝ)) ∈ Q0₂)
    (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L₁ τ) ∧ IsFredholm (L₁ τ))
    (hc₁ : ContinuousOn L₁ (Icc 0 1))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L₂ τ) ∧ IsFredholm (L₂ τ))
    (hc₂ : ContinuousOn L₂ (Icc 0 1))
    (hL : ∀ᶠ k in l, (∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L k τ)) ∧
      ContinuousOn (L k) (Icc 0 1) ∧
      IsPathSign (⊤ : Submodule ℝ (PuncturedSections d (hC' k) p)) ⊤
        (boundedForms (PuncturedSections d (hC' k) p)) (fun τ => ⇑(L k τ)) (o k))
    (hP : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (neckPatching d p hC (hC' k) (hN k) (hG k)).IsPatched (L k τ) (L₁ τ) (L₂ τ) c ε)
    (ho₁ : IsPathSign U0₁ T0₁ Q0₁ D₁ o₁) (ho₂ : IsPathSign U0₂ T0₂ Q0₂ D₂ o₂)
    {f b : Border U₁ T₁} {f' b' : Border U₂ T₂}
    (hf : f.IsFraming (D₁ 0) U0₁ T0₁ Q0₁) (hb : b.IsFraming (D₁ 1) U0₁ T0₁ Q0₁)
    (hf' : f'.IsFraming (D₂ 0) U0₂ T0₂ Q0₂) (hb' : b'.IsFraming (D₂ 1) U0₂ T0₂ Q0₂)
    {ℓf : Fin f.n → PuncturedSections d (hC false) p →L[ℝ] ℝ}
    {ℓb : Fin b.n → PuncturedSections d (hC false) p →L[ℝ] ℝ}
    {ℓf' : Fin f'.n → PuncturedSections d (hC true) p →L[ℝ] ℝ}
    {ℓb' : Fin b'.n → PuncturedSections d (hC true) p →L[ℝ] ℝ}
    (hℓf : ∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u))
    (hℓb : ∀ i, ∀ u : U0₁, b.Q u i = ℓb i (R₁.emb u))
    (hℓf' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u))
    (hℓb' : ∀ i, ∀ u : U0₂, b'.Q u i = ℓb' i (R₂.emb u)) {w : ℝ}
    (hwf : ∀ i, IsSeenWithin w (ℓf i)) (hwb : ∀ i, IsSeenWithin w (ℓb i))
    (hwf' : ∀ i, IsSeenWithin w (ℓf' i)) (hwb' : ∀ i, IsSeenWithin w (ℓb' i)) :
    ∀ᶠ k in l,
      neckValue (neckPatching d p hC (hC' k) (hN k) (hG k)) (o k 0) (o₁ 0) (o₂ 0)
          f (fun j => R₁.tgt ⟨f.ψ j, hf.1 j⟩) ℓf f' (fun j => R₂.tgt ⟨f'.ψ j, hf'.1 j⟩) ℓf' =
        neckValue (neckPatching d p hC (hC' k) (hN k) (hG k)) (o k 1) (o₁ 1) (o₂ 1)
          b (fun j => R₁.tgt ⟨b.ψ j, hb.1 j⟩) ℓb b' (fun j => R₂.tgt ⟨b'.ψ j, hb'.1 j⟩) ℓb' := by
  have hX := completeSpace_puncturedSections (d := d) (hC := hC false) hp hp'
  have hX' := completeSpace_puncturedSections (d := d) (hC := hC true) hp hp'
  have hW : ∀ k, CompleteSpace (PuncturedSections d (hC' k) p) := fun k =>
    completeSpace_puncturedSections hp hp'
  have hB := hasBlocks_neckPatching (d := d) (U₁ := U₁) (T₁ := T₁) (U0₁ := U0₁) (T0₁ := T0₁) (Q0₁ := Q0₁)
    (hC := hC) hp' hT hC' hN hG
  have hB' := hasBlocks_neckPatching (d := d) (U₁ := U₂) (T₁ := T₂) (U0₁ := U0₂) (T0₁ := T0₂) (Q0₁ := Q0₂)
    (hC := hC) hp' hT hC' hN hG
  obtain ⟨η, hη, hval⟩ := exists_value_eq (Rv := fun _ => banachRealisation _ _)
    (P := fun k (_ : ℝ) => neckPatching d p hC (hC' k) (hN k) (hG k))
    (D := fun k τ => ⇑(L k τ)) hR₁ hc₁ hR₂ hc₂
    (hL.mono fun k hk => ⟨fun τ hτ => ⟨banachRealisation_realises _, hk.1 τ hτ⟩, hk.2⟩) hP
    (fun _ => ⟨0, rfl⟩) hQ₁ hQ₂ ho₁ ho₂ (hB.1 hw₁) (hB'.2 hw₂) hf hb hf' hb' hℓf hℓb hℓf' hℓb'
  refine (exists_isBlock_neckPatching hC hp' (fun j => R₁.tgt ⟨f.ψ j, hf.1 j⟩)
    (fun j => R₂.tgt ⟨f'.ψ j, hf'.1 j⟩) hwf hwf' hη).elim fun N₀ h₀ => ?_
  refine (exists_isBlock_neckPatching hC hp' (fun j => R₁.tgt ⟨b.ψ j, hb.1 j⟩)
    (fun j => R₂.tgt ⟨b'.ψ j, hb'.1 j⟩) hwb hwb' hη).elim fun N₁ h₁ => ?_
  filter_upwards [hval, hT.eventually_ge_atTop N₀, hT.eventually_ge_atTop N₁]
    with k hk hk₀ hk₁
  refine hk.elim fun z hz => ?_
  have b₀ := h₀ _ hk₀ (hN k) (hC' k) (hG k)
  have b₁ := h₁ _ hk₁ (hN k) (hC' k) (hG k)
  exact (hz.1 _ _ _ _ _ _ (isBorderBlock_pushBorder hf.1 b₀.1)
      (isBorderBlock_pushBorder hf'.1 b₀.2)).trans
    (hz.2 _ _ _ _ _ _ (isBorderBlock_pushBorder hb.1 b₁.1)
      (isBorderBlock_pushBorder hb'.1 b₁.2)).symm

end FloerTheory.RectangleSigns

end
