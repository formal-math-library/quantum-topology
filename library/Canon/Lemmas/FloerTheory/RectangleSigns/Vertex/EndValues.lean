/-
Values of gluings at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.Near
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPaths
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSign

/-!
# Values of gluings at an infinite end

Potentials with given ends are convex and patchings are kept by convex combinations.  So at a long
window two configurations, each of two framed pieces and a potential patched from them, have one
value, and it is a sign where there are blocks.  Borders of the pieces have common blocks for two
long windows at the same time.

## Main results

* `FloerTheory.RectangleSigns.exists_value_eq_end`: two configurations have one value.
* `FloerTheory.RectangleSigns.exists_common_block_main`,
  `FloerTheory.RectangleSigns.exists_common_block_strip`: blocks for two windows.
-/

open Set Filter Topology MeasureTheory
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Value

variable {U T U₁ T₁ U₂ T₂ W E X Y X' Y' : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup T] [Module ℝ T] [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}
  {P P' : Patching X X' W Y Y' E} {R₁ : Realisation U0₁ T0₁ Q0₁ X Y}
  {R₂ : Realisation U0₂ T0₂ Q0₂ X' Y'} {R : Realisation U0 T0 Q0 W E} {o : Border U T → ℤ}
  {o₁ : Border U₁ T₁ → ℤ} {o₂ : Border U₂ T₂ → ℤ} {f : Border U₁ T₁} {f' : Border U₂ T₂}
  {ℓ : Fin f.n → X →L[ℝ] ℝ} {ℓ' : Fin f'.n → X' →L[ℝ] ℝ} {η η' : ℝ} {z z' : ℤ}

/-- A value stays one for smaller errors. -/
theorem HasValue.mono (h : HasValue P R₁ R₂ R o o₁ o₂ f f' ℓ ℓ' η z) (hη : η' ≤ η) :
    HasValue P R₁ R₂ R o o₁ o₂ f f' ℓ ℓ' η' z := fun _ _ _ _ _ _ u v =>
  h _ _ _ _ _ _ (isBorderBlock_mono u hη) (isBorderBlock_mono v hη)

/-- Values for two patchings with common blocks agree. -/
theorem HasValue.eq_of_block (h : HasValue P R₁ R₂ R o o₁ o₂ f f' ℓ ℓ' η z)
    (h' : HasValue P' R₁ R₂ R o o₁ o₂ f f' ℓ ℓ' η' z') {Ψ : Fin f.m → T} {QG : U → Fin f.n → ℝ}
    {ℓG : Fin f.n → W →L[ℝ] ℝ} {Ψ' : Fin f'.m → T} {QG' : U → Fin f'.n → ℝ}
    {ℓG' : Fin f'.n → W →L[ℝ] ℝ}
    (hb : P.IsBorderBlock R₁ R f.ψ ℓ Ψ QG ℓG η ∧ P'.IsBorderBlock R₁ R f.ψ ℓ Ψ QG ℓG η')
    (hb' : P.swap.IsBorderBlock R₂ R f'.ψ ℓ' Ψ' QG' ℓG' η ∧
      P'.swap.IsBorderBlock R₂ R f'.ψ ℓ' Ψ' QG' ℓG' η') : z = z' :=
  (h _ _ _ _ _ _ hb.1 hb'.1).symm.trans (h' _ _ _ _ _ _ hb.2 hb'.2)

end Value

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ} {σ : ℤˣ}
  {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}

/-- The ends of the strip are generic. -/
theorem IsGluedEnds.isGeneric (he : IsGluedEnds σ φ φ' e e') (hφ : IsGenericEnds φ)
    (hφ' : IsGenericEnds φ') : IsGeneric e ∧ IsGeneric e' := by
  have h₁ := he.inner
  have h₂ := he.outer
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [if_true] at h₁ h₂
    exact ⟨h₁ ▸ hφ _, h₂ ▸ hφ' _⟩
  · simp only [show ((-1 : ℤˣ) = 1) = False by decide, if_false] at h₁ h₂
    exact ⟨h₂ ▸ hφ' _, h₁ ▸ hφ _⟩

/-- **An orientation of rectangle potentials orients their segments**, for evaluations. -/
theorem rectangle_segment (hr : IsRectangleModelSign hh φ sgn) (hφ : IsGenericEnds φ)
    {B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB₁ : IsRectanglePotential h φ B₁)
    (hB₂ : IsRectanglePotential h φ B₂) :
    (∀ τ ∈ Icc (0 : ℝ) 1, (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top).Realises
        (⇑(rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)))
        (rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)) ∧
      IsFredholm (rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂))) ∧
    ContinuousOn (fun τ : ℝ => rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)) (Icc 0 1) ∧
    IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh))
      (fun τ : ℝ => ⇑(rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)))
      fun τ : ℝ => sgn ((1 - τ) • B₁ + τ • B₂) := by
  have hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ ((1 - τ) • B₁ + τ • B₂) := fun τ hτ =>
    convex_isRectanglePotential h φ hB₁ hB₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hc : ContinuousOn (fun τ : ℝ => rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)) (Icc 0 1) :=
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
      (continuous_const (y := rectangleModelMap hh B₁))).add
      (continuous_id.smul (continuous_const (y := rectangleModelMap hh B₂)))).continuousOn.congr
      fun τ hτ => rectangleModelMap_combination hB₁ hB₂ hh (sub_add_cancel 1 τ)
        (sub_nonneg.2 hτ.2) hτ.1
  exact ⟨fun τ hτ => ⟨pointRealisation_realises _ _ _, ((hB τ hτ).isFredholm_index hφ hh).1⟩, hc,
    isPathSign_rectangle hr hφ hB hc⟩

/-- **An orientation of strip potentials orients their segments.** -/
theorem strip_segment (hs : IsModelSign e e' s) (he : IsGeneric e) (he' : IsGeneric e')
    {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS₁ : IsPotential e e' S₁)
    (hS₂ : IsPotential e e' S₂) :
    (∀ τ ∈ Icc (0 : ℝ) 1, (stripSpaces d).Realises (modelOperator ((1 - τ) • S₁ + τ • S₂))
        (spacedStripMap ((1 - τ) • S₁ + τ • S₂)) ∧
      IsFredholm (spacedStripMap (p := 4) ((1 - τ) • S₁ + τ • S₂))) ∧
    ContinuousOn (fun τ : ℝ => spacedStripMap (p := 4) ((1 - τ) • S₁ + τ • S₂)) (Icc 0 1) ∧
    IsPathSign (sectionSubmodule d) (targetSubmodule d) (stripForms d)
      (fun τ : ℝ => modelOperator ((1 - τ) • S₁ + τ • S₂))
      fun τ : ℝ => s ((1 - τ) • S₁ + τ • S₂) := by
  have hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential e e' ((1 - τ) • S₁ + τ • S₂) := fun τ hτ =>
    convex_isPotential e e' hS₁ hS₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hc : ContinuousOn (fun τ : ℝ => spacedStripMap (p := 4) ((1 - τ) • S₁ + τ • S₂)) (Icc 0 1) :=
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
      (continuous_const (y := spacedStripMap (p := 4) S₁))).add
      (continuous_id.smul (continuous_const (y := spacedStripMap (p := 4) S₂)))).continuousOn.congr
      fun τ hτ => spacedStripMap_combination hS₁ hS₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  obtain ⟨M₁, hM₁⟩ := hS₁.exists_bound
  obtain ⟨M₂, hM₂⟩ := hS₂.exists_bound
  exact ⟨fun τ hτ => realises_stripModelMap he he' (hS τ hτ), hc, isPathSign_strip hs hS
    (Orientation.isSupContinuous_segment (c := id) continuousOn_id (C := M₂ + M₁)
      fun p hp => (norm_sub_le _ _).trans (add_le_add (hM₂ p hp) (hM₁ p hp)))⟩

/-- Segments of configurations patched at one window stay patched. -/
theorem isPatched_segment
    {P : Patching (RectangleW d hh) (FarFloer.Signs.StripW d) (RectangleW d hh) (RectangleE d h)
      (FarFloer.Signs.StripE d) (RectangleE d h)}
    {B₁ B₂ S₁ S₂ B₁' B₂' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB₁ : IsRectanglePotential h φ B₁) (hB₂ : IsRectanglePotential h φ B₂)
    (hS₁ : IsPotential e e' S₁) (hS₂ : IsPotential e e' S₂)
    (hB₁' : IsRectanglePotential h φ' B₁') (hB₂' : IsRectanglePotential h φ' B₂') {c η : ℝ}
    (p₁ : P.IsPatched (rectangleModelMap hh B₁') (rectangleModelMap hh B₁) (spacedStripMap S₁) c η)
    (p₂ : P.IsPatched (rectangleModelMap hh B₂') (rectangleModelMap hh B₂) (spacedStripMap S₂) c η)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    P.IsPatched (rectangleModelMap hh ((1 - τ) • B₁' + τ • B₂'))
      (rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂))
      (spacedStripMap ((1 - τ) • S₁ + τ • S₂)) c η := by
  rw [rectangleModelMap_combination hB₁' hB₂' hh (sub_add_cancel 1 τ) (sub_nonneg.2 hτ.2) hτ.1,
    rectangleModelMap_combination hB₁ hB₂ hh (sub_add_cancel 1 τ) (sub_nonneg.2 hτ.2) hτ.1,
    spacedStripMap_combination hS₁ hS₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)]
  exact isPatched_combination p₁ p₂ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)

/-- An orientation of a framed whole times those of framed pieces is a sign. -/
theorem eq_one_or_mul_pieceValue (hs : IsModelSign e e' s) (hr : IsRectangleModelSign hh φ sgn)
    (hr' : IsRectangleModelSign hh φ' sgn') {B B' S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential h φ B) (hB' : IsRectanglePotential h φ' B')
    (hS : IsPotential e e' S) {f F : RectangleBorder d hh} {g : StripBorder d}
    (hF : F.IsFraming (rectangleModelMap hh B') ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hf : f.IsFraming (rectangleModelMap hh B) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hg : IsModelFraming g S) :
    sgn' B' F * pieceValue (sgn B) (s S) f g = 1 ∨
      sgn' B' F * pieceValue (sgn B) (s S) f g = -1 := by
  have hF' : IsRectangleFraming F (rectangleModelMap hh B') :=
    isFraming_mono (U0 := ⊤) (T0 := ⊤) hF (pointForms_subset two_lt_four four_ne_top)
  have hf' : IsRectangleFraming f (rectangleModelMap hh B) :=
    isFraming_mono (U0 := ⊤) (T0 := ⊤) hf (pointForms_subset two_lt_four four_ne_top)
  exact Int.isUnit_iff.1 ((Int.isUnit_iff.2 (hr'.eq_one_or _ _ hB' hF')).mul
    ((isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hr.eq_one_or _ _ hB hf')).mul
      (Int.isUnit_iff.2 (hs.eq_one_or _ _ hS hg)))))

-- The patchings of function spaces make the instance searches long.
set_option maxHeartbeats 400000 in
/-- Along segments between two families of patched configurations there is one value, a sign where
there are blocks. -/
theorem exists_value_eq_end_index (hs : IsModelSign e e' s) (hr : IsRectangleModelSign hh φ sgn)
    (hr' : IsRectangleModelSign hh φ' sgn') (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
    (he : IsGeneric e) (he' : IsGeneric e')
    {B₁ B₂ S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB₁ : IsRectanglePotential h φ B₁)
    (hB₂ : IsRectanglePotential h φ B₂) (hS₁ : IsPotential e e' S₁) (hS₂ : IsPotential e e' S₂)
    {f₁ f₂ : RectangleBorder d hh} {g₁ g₂ : StripBorder d}
    (hf₁ : f₁.IsFraming (rectangleModelMap hh B₁) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hf₂ : f₂.IsFraming (rectangleModelMap hh B₂) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hg₁ : IsModelFraming g₁ S₁) (hg₂ : IsModelFraming g₂ S₂)
    {ℓ₁ : Fin f₁.n → RectangleW d hh →L[ℝ] ℝ} {ℓ₂ : Fin f₂.n → RectangleW d hh →L[ℝ] ℝ}
    {ℓ₁' : Fin g₁.n → FarFloer.Signs.StripW d →L[ℝ] ℝ}
    {ℓ₂' : Fin g₂.n → FarFloer.Signs.StripW d →L[ℝ] ℝ}
    (hℓ₁ : ∀ i u, f₁.Q u i = ℓ₁ i u) (hℓ₂ : ∀ i u, f₂.Q u i = ℓ₂ i u)
    (hℓ₁' : ∀ i, ∀ u : sectionSubmodule d, g₁.Q u i = ℓ₁' i ((stripSpaces d).emb u))
    (hℓ₂' : ∀ i, ∀ u : sectionSubmodule d, g₂.Q u i = ℓ₂' i ((stripSpaces d).emb u))
    {ι : Type} {l : Filter ι} {T : ι → ℝ} (hT : ∀ k, 4 ≤ T k)
    (hF : ∀ k, IsFarBelow ({0, h} : Finset ℝ) (T k)) (hlim : Tendsto T l atTop)
    {W₁ W₂ : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hW₁ : ∀ k, IsRectanglePotential h φ' (W₁ k)) (hW₂ : ∀ k, IsRectanglePotential h φ' (W₂ k))
    {c : ℝ}
    (hP : ∀ ε > 0, ∀ᶠ k in l,
      (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k)).IsPatched
        (rectangleModelMap hh (W₁ k)) (rectangleModelMap hh B₁) (spacedStripMap S₁) c ε ∧
      (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k)).IsPatched
        (rectangleModelMap hh (W₂ k)) (rectangleModelMap hh B₂) (spacedStripMap S₂) c ε) :
    ∃ η > 0, ∀ᶠ k in l, ∃ z : ℤ,
      HasValue (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k))
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' (W₁ k)) (sgn B₁) (s S₁) f₁ g₁ ℓ₁ ℓ₁' η z ∧
      HasValue (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k))
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' (W₂ k)) (sgn B₂) (s S₂) f₂ g₂ ℓ₂ ℓ₂' η z ∧
      ∀ Ψ QG ℓG Ψ' QG' ℓG',
        (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k)).IsBorderBlock
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) f₁.ψ ℓ₁ Ψ QG ℓG η →
        (endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k)).swap.IsBorderBlock
            (stripSpaces d) (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            g₁.ψ ℓ₁' Ψ' QG' ℓG' η → z = 1 ∨ z = -1 := by
  have h0 : ∀ X Y : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (0 : ℝ)) • X + (0 : ℝ) • Y = X :=
    fun X Y => by funext x; ext v : 1; simp
  have h1 : ∀ X Y : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (1 - (1 : ℝ)) • X + (1 : ℝ) • Y = Y :=
    fun X Y => by funext x; ext v : 1; simp
  obtain ⟨hR₁, hc₁, ho₁⟩ := rectangle_segment hr hφ hB₁ hB₂
  obtain ⟨hR₂, hc₂, ho₂⟩ := strip_segment hs he he' hS₁ hS₂
  let WP : ι → ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k τ =>
    (1 - τ) • W₁ k + τ • W₂ k
  let P : ι → ℝ → _ := fun k (_ : ℝ) =>
    endPatching d 4 σ (isSpaced_pair hh) (le_refl (T k)) (hT k) (hF k)
  let R := pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top
  have hR : ∀ᶠ k in l, (∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (⇑(rectangleModelMap hh (WP k τ)))
        (rectangleModelMap hh (WP k τ)) ∧ IsFredholm (rectangleModelMap hh (WP k τ))) ∧
      ContinuousOn (fun τ => rectangleModelMap hh (WP k τ)) (Icc 0 1) ∧
      IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh))
        (fun τ => ⇑(rectangleModelMap hh (WP k τ))) fun τ => sgn' (WP k τ) :=
    Eventually.of_forall fun k => rectangle_segment hr' hφ' (hW₁ k) (hW₂ k)
  have hP' : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1, (P k τ).IsPatched
      (rectangleModelMap hh (WP k τ)) (rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂))
      (spacedStripMap ((1 - τ) • S₁ + τ • S₂)) c ε :=
    fun ε hε => (hP ε hε).mono fun k hk τ hτ =>
      isPatched_segment hB₁ hB₂ hS₁ hS₂ (hW₁ k) (hW₂ k) hk.1 hk.2 hτ
  have hW : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) :=
    instCompleteRectangleW (hh := hh)
  have hWι : ∀ _ : ι, CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) := fun _ => hW
  have hB : HasBlocks P l R fun _ => R :=
    hasBlocks_main (fun k => le_refl (T k)) hT hF hlim two_lt_four four_ne_top R
      fun q hq => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top hq
  have hB' : HasBlocks (fun k τ => (P k τ).swap) l (stripSpaces d) fun _ => R :=
    hasBlocks_strip (fun k => le_refl (T k)) hT hF hlim two_lt_four four_ne_top (stripSpaces d)
      fun q hq => exists_eval_of_stripForms two_lt_four four_ne_top hq
  have hf₁0 : f₁.IsFraming (rectangleModelMap hh ((1 - (0 : ℝ)) • B₁ + (0 : ℝ) • B₂)) ⊤ ⊤
      (pointForms d 4 (isSpaced_pair hh)) := by rw [h0]; exact hf₁
  have hg₁0 : g₁.IsFraming (modelOperator ((1 - (0 : ℝ)) • S₁ + (0 : ℝ) • S₂))
      (sectionSubmodule d) (targetSubmodule d) (stripForms d) := by rw [h0]; exact hg₁
  obtain ⟨η₁, hη₁, H⟩ := exists_value_eq (P := P) (l := l) (c := c) (R₁ := R)
    (R₂ := stripSpaces d) (Rv := fun _ => R)
    (D₁ := fun τ : ℝ => ⇑(rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)))
    (L₁ := fun τ : ℝ => rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂))
    (D₂ := fun τ : ℝ => modelOperator ((1 - τ) • S₁ + τ • S₂))
    (L₂ := fun τ : ℝ => spacedStripMap (p := 4) ((1 - τ) • S₁ + τ • S₂))
    (D := fun k τ => ⇑(rectangleModelMap hh (WP k τ)))
    (L := fun k τ => rectangleModelMap hh (WP k τ)) (o := fun k τ => sgn' (WP k τ))
    (o₁ := fun τ : ℝ => sgn ((1 - τ) • B₁ + τ • B₂))
    (o₂ := fun τ : ℝ => s ((1 - τ) • S₁ + τ • S₂))
    hR₁ hc₁ hR₂ hc₂ hR hP' (fun _ => zero_mem_pointForms) zero_mem_pointForms
    zero_mem_stripForms ho₁ ho₂
    hB hB' (f := f₁) (b := f₂) (f' := g₁) (b' := g₂) hf₁0
    (by rw [h1]; exact hf₂) hg₁0 (by rw [h1]; exact hg₂)
    (fun i u => hℓ₁ i u) (fun i u => hℓ₂ i u) hℓ₁' hℓ₂'
  obtain ⟨η₂, hη₂, hfr⟩ := exists_append_isFraming (P := P) (l := l) (c := c) (R₁ := R)
    (R₂ := stripSpaces d) (Rv := fun _ => R)
    (D₁ := fun τ : ℝ => ⇑(rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂)))
    (L₁ := fun τ : ℝ => rectangleModelMap hh ((1 - τ) • B₁ + τ • B₂))
    (D₂ := fun τ : ℝ => modelOperator ((1 - τ) • S₁ + τ • S₂))
    (L₂ := fun τ : ℝ => spacedStripMap (p := 4) ((1 - τ) • S₁ + τ • S₂))
    (D := fun k τ => ⇑(rectangleModelMap hh (WP k τ)))
    (L := fun k τ => rectangleModelMap hh (WP k τ)) (o := fun k τ => sgn' (WP k τ))
    hR₁ hc₁ hR₂ hc₂ hR hP'
    (isCompact_singleton (x := (0 : ℝ))) (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one))
    (f := f₁) (f' := g₁) (by rintro _ rfl; exact hf₁0) (by rintro _ rfl; exact hg₁0)
    (fun i u => hℓ₁ i u) hℓ₁'
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  filter_upwards [H, hfr] with k ⟨z, z₁, z₂⟩ hk
  simp only [WP, P, h0, h1] at z₁ z₂ hk
  refine ⟨z, z₁.mono (min_le_left _ _), z₂.mono (min_le_left _ _),
    fun Ψ QG ℓG Ψ' QG' ℓG' hb hb' => ?_⟩
  have hF₁ := hk 0 rfl _ _ _ _ _ _ (isBorderBlock_mono hb (min_le_right _ _))
    (isBorderBlock_mono hb' (min_le_right _ _))
  rw [h0] at hF₁
  rw [← z₁ _ _ _ _ _ _ (isBorderBlock_mono hb (min_le_left _ _))
    (isBorderBlock_mono hb' (min_le_left _ _))]
  exact eq_one_or_mul_pieceValue hs hr hr' hB₁ (hW₁ k) hS₁ hF₁ hf₁ hg₁

/-- **Two configurations at a long window have one value**, a sign where there are blocks. -/
theorem exists_value_eq_end (hs : IsModelSign e e' s) (hr : IsRectangleModelSign hh φ sgn)
    (hr' : IsRectangleModelSign hh φ' sgn') (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
    (he : IsGeneric e) (he' : IsGeneric e')
    {B₁ B₂ S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB₁ : IsRectanglePotential h φ B₁)
    (hB₂ : IsRectanglePotential h φ B₂) (hS₁ : IsPotential e e' S₁) (hS₂ : IsPotential e e' S₂)
    {f₁ f₂ : RectangleBorder d hh} {g₁ g₂ : StripBorder d}
    (hf₁ : f₁.IsFraming (rectangleModelMap hh B₁) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hf₂ : f₂.IsFraming (rectangleModelMap hh B₂) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hg₁ : IsModelFraming g₁ S₁) (hg₂ : IsModelFraming g₂ S₂)
    {ℓ₁ : Fin f₁.n → RectangleW d hh →L[ℝ] ℝ} {ℓ₂ : Fin f₂.n → RectangleW d hh →L[ℝ] ℝ}
    {ℓ₁' : Fin g₁.n → FarFloer.Signs.StripW d →L[ℝ] ℝ}
    {ℓ₂' : Fin g₂.n → FarFloer.Signs.StripW d →L[ℝ] ℝ}
    (hℓ₁ : ∀ i u, f₁.Q u i = ℓ₁ i u) (hℓ₂ : ∀ i u, f₂.Q u i = ℓ₂ i u)
    (hℓ₁' : ∀ i, ∀ u : sectionSubmodule d, g₁.Q u i = ℓ₁' i ((stripSpaces d).emb u))
    (hℓ₂' : ∀ i, ∀ u : sectionSubmodule d, g₂.Q u i = ℓ₂' i ((stripSpaces d).emb u)) (c : ℝ) :
    ∃ η > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T) B₁' B₂',
      IsRectanglePotential h φ' B₁' → IsRectanglePotential h φ' B₂' →
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh B₁')
        (rectangleModelMap hh B₁) (spacedStripMap S₁) c η →
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh B₂')
        (rectangleModelMap hh B₂) (spacedStripMap S₂) c η →
      ∃ z : ℤ,
        HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' B₁') (sgn B₁) (s S₁) f₁ g₁ ℓ₁ ℓ₁' η z ∧
        HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' B₂') (sgn B₂) (s S₂) f₂ g₂ ℓ₂ ℓ₂' η z ∧
        ∀ Ψ QG ℓG Ψ' QG' ℓG', (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) f₁.ψ ℓ₁ Ψ QG ℓG η →
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock (stripSpaces d)
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            g₁.ψ ℓ₁' Ψ' QG' ℓG' η → z = 1 ∨ z = -1 := by
  let ι := {k : ℝ × ℝ × (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) //
    ∃ (hT : 4 ≤ k.1) (hF : IsFarBelow ({0, h} : Finset ℝ) k.1),
      IsRectanglePotential h φ' k.2.2.1 ∧ IsRectanglePotential h φ' k.2.2.2 ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched
        (rectangleModelMap hh k.2.2.1) (rectangleModelMap hh B₁) (spacedStripMap S₁) c k.2.1 ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched
        (rectangleModelMap hh k.2.2.2) (rectangleModelMap hh B₂) (spacedStripMap S₂) c k.2.1}
  let T' : ι → ℝ := fun k => k.1.1
  have hT' : ∀ k, 4 ≤ T' k := fun k => k.2.1
  have hF' : ∀ k, IsFarBelow ({0, h} : Finset ℝ) (T' k) := fun k => k.2.2.1
  let l : Filter ι := comap (fun k : ι => (k.1.1, k.1.2.1)) (atTop ×ˢ 𝓝 (0 : ℝ))
  have hl : Tendsto (fun k : ι => (k.1.1, k.1.2.1)) l (atTop ×ˢ 𝓝 (0 : ℝ)) := tendsto_comap
  have hlim : Tendsto T' l atTop :=
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 (0 : ℝ)) atTop).comp hl
  have hsmall : ∀ ε > 0, ∀ᶠ k : ι in l, k.1.2.1 ≤ ε := fun ε hε =>
    ((tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 (0 : ℝ)) (𝓝 0)).comp hl).eventually
      (Iic_mem_nhds hε)
  obtain ⟨η₀, hη₀, H⟩ := exists_value_eq_end_index hs hr hr' hφ hφ' he he' hB₁ hB₂ hS₁ hS₂ hf₁ hf₂
    hg₁ hg₂ hℓ₁ hℓ₂ hℓ₁' hℓ₂' (σ := σ) (c := c) hT' hF' hlim (W₁ := fun k => k.1.2.2.1)
    (W₂ := fun k => k.1.2.2.2) (fun k => k.2.2.2.1) (fun k => k.2.2.2.2.1)
    fun ε hε => (hsmall ε hε).mono fun k hk =>
      ⟨Patching.IsPatched.mono k.2.2.2.2.2.1 hk, Patching.IsPatched.mono k.2.2.2.2.2.2 hk⟩
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (eventually_comap.1 H)
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨min (r / 2) η₀, lt_min (half_pos hr0) hη₀, ?_⟩
  filter_upwards [hpa] with T hpT hT hF B₁' B₂' hk₁ hk₂ p₁ p₂
  obtain ⟨z, z₁, z₂, hz⟩ := hab hpT (hball (y := min (r / 2) η₀) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr0) hη₀)]
    exact (min_le_left _ _).trans_lt (half_lt_self hr0)))
    ⟨(T, min (r / 2) η₀, B₁', B₂'), hT, hF, hk₁, hk₂, p₁, p₂⟩ rfl
  exact ⟨z, z₁.mono (min_le_right _ _), z₂.mono (min_le_right _ _),
    fun _ _ _ _ _ _ hb hb' => hz _ _ _ _ _ _ (isBorderBlock_mono hb (min_le_right _ _))
      (isBorderBlock_mono hb' (min_le_right _ _))⟩

section Windows

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}
  {U₁ T₁ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)} {m n : ℕ} {ψ : Fin m → T₁}

/-- **Borders of the punctured strip have common blocks** for two long windows at one time. -/
theorem exists_common_block_main (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d hC p)
      (Lp (Fin d → ℂ) p (puncturedMeasure C))) (hψ : ∀ j, ψ j ∈ T0₁) {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip C) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (U W W' : ℝ), L ≤ W → L ≤ W' → ∀ (hU : W ≤ U) (hW : 4 ≤ W)
      (hF : IsFarBelow C W) (hU' : W' ≤ U) (hW' : 4 ≤ W') (hF' : IsFarBelow C W'),
      ∃ Ψ QG ℓG,
        (endPatching d p σ hC hU hW hF).IsBorderBlock R₁ (pointRealisation d hC hp hp') ψ
          (fun i => (a i).comp (pointEval hp hp' (x i))) Ψ QG ℓG δ ∧
        (endPatching d p σ hC hU' hW' hF').IsBorderBlock R₁ (pointRealisation d hC hp hp') ψ
          (fun i => (a i).comp (pointEval hp hp' (x i))) Ψ QG ℓG δ := by
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_main (hC := hC) hp hp'
    (fun j => R₁.tgt ⟨ψ j, hψ j⟩) hx a hδ
  choose M hM using fun j => exists_norm_cutE_main_sub_le (hC := hC) hp' (R₁.tgt ⟨ψ j, hψ j⟩) hb
  have hj : ∀ {W : ℝ}, max L (∑ j, |M j|) ≤ W → ∀ j, M j ≤ W := fun h j =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans h))
  refine ⟨max L (∑ j, |M j|), fun σ U W W' hl hl' hU hW hF hU' hW' hF' =>
    ⟨fun j => R₁.tgt ⟨ψ j, hψ j⟩, fun u i => a i (rep u (x i)),
      fun i => (a i).comp (pointEval hp hp' (x i)),
      ⟨hψ, fun j => trivial, fun i => ⟨x i, hx i, a i, rfl⟩, fun i u => rfl,
        hL σ U W ((le_max_left _ _).trans hl) hU hW hF _ fun j => hM j σ U W (hj hl j) hU hW hF⟩,
      ⟨hψ, fun j => trivial, fun i => ⟨x i, hx i, a i, rfl⟩, fun i u => rfl,
        hL σ U W' ((le_max_left _ _).trans hl') hU' hW' hF' _
          fun j => hM j σ U W' (hj hl' j) hU' hW' hF'⟩⟩⟩

/-- **Borders of the strip have common blocks** for two long windows at one time. -/
theorem exists_common_block_strip (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₂ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d isSpaced_empty p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)))) (hψ : ∀ j, ψ j ∈ T0₁)
    {x : Fin n → ℝ × ℝ} (hx : ∀ i, x i ∈ strip) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (U W W' : ℝ), L ≤ W → L ≤ W' → ∀ (hU : W ≤ U) (hW : 4 ≤ W)
      (hF : IsFarBelow C W) (hU' : W' ≤ U) (hW' : 4 ≤ W') (hF' : IsFarBelow C W'),
      ∃ Ψ QG ℓG,
        (endPatching d p σ hC hU hW hF).swap.IsBorderBlock R₂ (pointRealisation d hC hp hp') ψ
          (fun i => (a i).comp (pointEval hp hp' (x i))) Ψ QG ℓG δ ∧
        (endPatching d p σ hC hU' hW' hF').swap.IsBorderBlock R₂ (pointRealisation d hC hp hp') ψ
          (fun i => (a i).comp (pointEval hp hp' (x i))) Ψ QG ℓG δ := by
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_strip (hC := hC) hp hp'
    (fun j => R₂.tgt ⟨ψ j, hψ j⟩) hx a hδ
  choose M hM using fun j =>
    exists_norm_cutE_strip_sub_le (hC := hC) hp' (R₂.tgt ⟨ψ j, hψ j⟩) hb
  set N : ℝ := max L ((∑ j, |M j|) + 4 * ∑ i, |(x i).2|)
  have hj : ∀ {W : ℝ}, N ≤ W → L ≤ W ∧ (∀ j, M j ≤ W) ∧ ∀ i, |(x i).2| ≤ W / 4 := fun h => by
    have h' := (le_max_right _ _).trans h
    have s₁ : 0 ≤ ∑ j, |M j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have s₂ : 0 ≤ ∑ i, |(x i).2| := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine ⟨(le_max_left _ _).trans h, fun j => ?_, fun i => ?_⟩
    · linarith [le_abs_self (M j), Finset.single_le_sum (f := fun j => |M j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)]
    · linarith [Finset.single_le_sum (f := fun i => |(x i).2|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)]
  refine ⟨N, fun σ U W W' hl hl' hU hW hF hU' hW' hF' => ?_⟩
  have hz : ∀ i, ((x i).1, (x i).2 + sideShift σ U) ∈ puncturedStrip C := fun i =>
    (moved_mem_puncturedStrip hU hW hF (hx i) ((hj hl).2.2 i)).1
  exact ⟨fun j => (endPatching d p σ hC hU hW hF).cutE' (R₂.tgt ⟨ψ j, hψ j⟩),
    fun u i => a i (rep u ((x i).1, (x i).2 + sideShift σ U)),
    fun i => (a i).comp (pointEval hp hp' ((x i).1, (x i).2 + sideShift σ U)),
    ⟨hψ, fun j => trivial, fun i => ⟨_, hz i, a i, rfl⟩, fun i u => rfl,
      hL σ U W (hj hl).1 hU hW hF _
        fun j => le_of_eq_of_le (norm_eq_zero.2 (sub_self _)) hb.le⟩,
    ⟨hψ, fun j => trivial, fun i => ⟨_, hz i, a i, rfl⟩, fun i u => rfl,
      hL σ U W' (hj hl').1 hU' hW' hF' _
        fun j => hM j σ U W W' ((hj hl).2.1 j) ((hj hl').2.1 j) hU hW hF hU' hW' hF'⟩⟩

end Windows

end FloerTheory.RectangleSigns

end
