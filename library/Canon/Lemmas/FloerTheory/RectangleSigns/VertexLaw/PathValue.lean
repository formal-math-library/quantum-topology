/-
The sign of a column and an equation at the end of a path of patched operators.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.Columns

/-!
# The sign at the end of a path of patched operators

Two pieces and wholes patched from them run along paths of operators.  Where the orientations at
the start have the value `z₀` on fine blocks of all framings of the pieces, the border of the
whole at the end of the path by a column of the first piece and an equation of the second frames,
and its sign is minus the product of `z₀` and the signs of the two pieces.

## Main results

* `FloerTheory.RectangleSigns.exists_sign_coordinateBorder`: the sign.
-/

open Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {U₁ T₁ U₂ T₂ W E X Y X' Y' ι : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁]
  [Module ℝ T₁] [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [CompleteSpace Y']
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}
  {R₁ : Realisation U0₁ T0₁ Q0₁ X Y} {R₂ : Realisation U0₂ T0₂ Q0₂ X' Y'}
  {P : ι → ℝ → Patching X X' W Y Y' E} {l : Filter ι} {c : ℝ} {D₁ : ℝ → U₁ → T₁}
  {L₁ : ℝ → X →L[ℝ] Y} {D₂ : ℝ → U₂ → T₂} {L₂ : ℝ → X' →L[ℝ] Y'} {L : ι → ℝ → W →L[ℝ] E}
  {o₁ : ℝ → Border U₁ T₁ → ℤ} {o₂ : ℝ → Border U₂ T₂ → ℤ} {o : ι → ℝ → Border W E → ℤ}
  {s₀ s₁ : ι → Border W E → ℤ} {t₀ : Border U₁ T₁ → ℤ} {z₀ : ℤ}
  {ψ : Fin 1 → T₁} {Q : U₁ → Fin 0 → ℝ} {M : Matrix (Fin 0) (Fin 1) ℝ}
  {ψ' : Fin 0 → T₂} {Q' : U₂ → Fin 1 → ℝ} {M' : Matrix (Fin 1) (Fin 0) ℝ}
  {ℓ' : Fin 1 → X' →L[ℝ] ℝ}

/-- **The sign at the end of the path.**  The orientation of the pieces and the wholes are paths
that start at `t₀` and `s₀` and end at `s₁`.  Where all fine blocks at the start have the value
`z₀`, at the end the border by the column and the equation frames, with minus the product. -/
theorem exists_sign_coordinateBorder (hc : 0 ≤ c)
    (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L₁ τ) ∧ IsFredholm (L₁ τ))
    (hc₁ : ContinuousOn L₁ (Icc 0 1))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L₂ τ) ∧ IsFredholm (L₂ τ))
    (hc₂ : ContinuousOn L₂ (Icc 0 1))
    (hL : ∀ᶠ k in l, (∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L k τ)) ∧
      ContinuousOn (L k) (Icc 0 1) ∧
      IsPathSign ⊤ ⊤ (boundedForms W) (fun τ => ⇑(L k τ)) (o k) ∧
      (∀ f : Border W E, f.IsFraming (L k 0) ⊤ ⊤ (boundedForms W) → o k 0 f = s₀ k f) ∧
      ∀ f : Border W E, f.IsFraming (L k 1) ⊤ ⊤ (boundedForms W) → o k 1 f = s₁ k f)
    (hP : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (P k τ).IsPatched (L k τ) (L₁ τ) (L₂ τ) c ε)
    (hQ0₁ : (fun _ => (0 : ℝ)) ∈ Q0₁) (hQ0₂ : (fun _ => (0 : ℝ)) ∈ Q0₂)
    (ho₁ : IsPathSign U0₁ T0₁ Q0₁ D₁ o₁) (ho₂ : IsPathSign U0₂ T0₂ Q0₂ D₂ o₂)
    (ht₀ : ∀ g : Border U₁ T₁, g.IsFraming (D₁ 0) U0₁ T0₁ Q0₁ → o₁ 0 g = t₀ g)
    (hB : HasBlocks P l R₁ fun _ => banachRealisation W E)
    (hB' : HasBlocks (fun k τ => (P k τ).swap) l R₂ fun _ => banachRealisation W E)
    (hz : ∀ f f', f.IsFraming (D₁ 0) U0₁ T0₁ Q0₁ → f'.IsFraming (D₂ 0) U0₂ T0₂ Q0₂ →
      ∃ (ℓf : Fin f.n → X →L[ℝ] ℝ) (ℓf' : Fin f'.n → X' →L[ℝ] ℝ),
        (∀ i, ∀ u : U0₁, f.Q u i = ℓf i (R₁.emb u)) ∧
        (∀ i, ∀ u : U0₂, f'.Q u i = ℓf' i (R₂.emb u)) ∧
        ∀ δ > 0, ∀ᶠ k in l, ∃ Ψ QG ℓG Ψ' QG' ℓG',
          (P k 0).IsBorderBlock R₁ (banachRealisation W E) f.ψ ℓf Ψ QG ℓG δ ∧
          (P k 0).swap.IsBorderBlock R₂ (banachRealisation W E) f'.ψ ℓf' Ψ' QG' ℓG' δ ∧
          s₀ k (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : Border W E)
            ⟨f'.m, f'.n, Ψ', QG', f'.M⟩) * pieceValue t₀ (o₂ 0) f f' = z₀)
    (hf : Border.IsFraming (⟨1, 0, ψ, Q, M⟩ : Border U₁ T₁) (D₁ 1) U0₁ T0₁ Q0₁)
    (hf' : Border.IsFraming (⟨0, 1, ψ', Q', M'⟩ : Border U₂ T₂) (D₂ 1) U0₂ T0₂ Q0₂)
    (hℓ' : ∀ i, ∀ u : U0₂, Q' u i = ℓ' i (R₂.emb u)) :
    ∃ η > 0, ∀ᶠ k in l, ∀ (D : ℝ × W →L[ℝ] E) (g : W →L[ℝ] ℝ),
      D.comp (ContinuousLinearMap.inr ℝ ℝ W) = L k 1 →
      (P k 1).IsBorderBlock R₁ (banachRealisation W E) ψ Fin.elim0 (fun _ => D (1, 0))
        (fun _ => Fin.elim0) Fin.elim0 η →
      (P k 1).swap.IsBorderBlock R₂ (banachRealisation W E) ψ' ℓ' Fin.elim0 (fun w _ => g w)
        (fun _ => g) η →
      (coordinateBorder D 0 g).IsFraming (L k 1) ((⊤ : Submodule ℝ W) : Set W)
          (⊤ : Submodule ℝ E) (boundedForms W) ∧
        s₁ k (coordinateBorder D 0 g) =
          -(z₀ * (o₁ 1 ⟨1, 0, ψ, Q, M⟩ * o₂ 1 ⟨0, 1, ψ', Q', M'⟩)) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set R := banachRealisation W E
  have hR : ∀ᶠ k in l, (∀ τ ∈ Icc (0 : ℝ) 1,
        R.Realises ⇑(L k τ) (L k τ) ∧ IsFredholm (L k τ)) ∧
      ContinuousOn (L k) (Icc 0 1) ∧
      IsPathSign ⊤ ⊤ (boundedForms W) (fun τ => ⇑(L k τ)) (o k) :=
    hL.mono fun k hk => ⟨fun τ hτ => ⟨banachRealisation_realises _, hk.1 τ hτ⟩, hk.2.1, hk.2.2.1⟩
  obtain ⟨b, hb⟩ := R₁.exists_framing (hR₁ 0 m0).1 (hR₁ 0 m0).2
  obtain ⟨b', hb'⟩ := R₂.exists_framing (hR₂ 0 m0).1 (hR₂ 0 m0).2
  obtain ⟨ℓb, ℓb', hℓb, hℓb', hzv⟩ := hz b b' hb hb'
  obtain ⟨η₁, hη₁, hval⟩ := exists_value_eq (Rv := fun _ => R) (D := fun k τ => ⇑(L k τ)) (o := o)
    hR₁ hc₁ hR₂ hc₂ hR hP (fun _ => ⟨0, rfl⟩) hQ0₁ hQ0₂ ho₁ ho₂ hB hB' hb hf hb' hf'
    (ℓb := Fin.elim0) hℓb (fun i => i.elim0) hℓb' hℓ'
  obtain ⟨η₃, hη₃, hframe⟩ := exists_isFraming_coordinateBorder_of_patched (W := W) (E := E)
    (hR₁ 1 m1).1 (hR₁ 1 m1).2 (hR₂ 1 m1).1 (hR₂ 1 m1).2 hf hf' (ℓ := Fin.elim0) hℓ' hc
  obtain ⟨η₄, hη₄, hstart⟩ := exists_append_isFraming (Rv := fun _ => R) (D := fun k τ => ⇑(L k τ)) (o := o)
    hR₁ hc₁ hR₂ hc₂ hR hP isCompact_singleton (singleton_subset_iff.2 m0) (f := b) (f' := b')
    (fun τ hτ => by rw [mem_singleton_iff] at hτ; subst hτ; exact hb)
    (fun τ hτ => by rw [mem_singleton_iff] at hτ; subst hτ; exact hb') hℓb hℓb'
  set η := min (min η₁ η₄) η₃
  have hη : 0 < η := lt_min (lt_min hη₁ hη₄) hη₃
  have le₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have le₄ : η ≤ η₄ := (min_le_left _ _).trans (min_le_right _ _)
  have le₃ : η ≤ η₃ := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  filter_upwards [hval, hzv η hη, hP η₃ hη₃, hL, hstart]
    with k ⟨z, hz0, hz1⟩ ⟨Ψ, QG, ℓG, Ψ', QG', ℓG', hb0, hb0', hz₀⟩ hPk hk hst D g hD hu hu'
  have hz0' := hz0 _ _ _ _ _ _ (isBorderBlock_mono hb0 le₁) (isBorderBlock_mono hb0' le₁)
  have e : z₀ = z := by
    rw [← hz0', ← hz₀, hk.2.2.2.1 _ (hst 0 rfl _ _ _ _ _ _ (isBorderBlock_mono hb0 le₄)
      (isBorderBlock_mono hb0' le₄)), pieceValue, pieceValue, ht₀ b hb]
  have hfr : (coordinateBorder D 0 g).IsFraming (L k 1) ((⊤ : Submodule ℝ W) : Set W)
      (⊤ : Submodule ℝ E) (boundedForms W) := by
    rw [← hD]
    exact hframe (P k 1) D g (by rw [hD]; exact hk.1 1 m1) (by rw [hD]; exact hPk 1 m1)
      (isBorderBlock_mono hu le₃) (isBorderBlock_mono hu' le₃)
  refine ⟨hfr, ?_⟩
  rw [← hk.2.2.2.2 _ hfr, e, sign_coordinateBorder_of_hasValue hz1 (ho₁.eq_one_or 1 m1 _ hf)
    (ho₂.eq_one_or 1 m1 _ hf') (isBorderBlock_mono hu le₁) (isBorderBlock_mono hu' le₁)]

end FloerTheory.RectangleSigns

end
