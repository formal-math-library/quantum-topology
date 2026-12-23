/-
The sign of a framed strip patched from two pieces is the product of the signs of these.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.PathLaw
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PathSign

/-!
# The neck law for framed strips

Two framed strips with one puncture are oriented along their scalings, and strips with two
punctures whose operators along the scaling are patched from theirs, as finely as wished for long
necks, by the sign of framed strips.  If at the parameter zero, that is for the potentials, borders
pushed from the pieces have the value one, then, for pieces framed by the empty border at the
parameter one, so is the patched strip for long necks, and its sign is the product of theirs.

## Main results

* `FloerTheory.RectangleSigns.eventually_isFraming_patched`: pushed borders frame patched strips.
* `FloerTheory.RectangleSigns.eventually_rectangleFramedSign_patched`: the law.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching IsLeadMap)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The border pushed from two empty borders is the empty one. -/
theorem pushBorder_append_empty {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Y →L[ℝ] E) (i' : Y' →L[ℝ] E) (r : W →L[ℝ] X)
    (r' : W →L[ℝ] X') (e : Fin 0 → Y) (ℓ : Fin 0 → X →L[ℝ] ℝ) (e' : Fin 0 → Y')
    (ℓ' : Fin 0 → X' →L[ℝ] ℝ) (M M' : Matrix (Fin 0) (Fin 0) ℝ) :
    (pushBorder i r e ℓ M).append (pushBorder i' r' e' ℓ' M') = emptyColumns := by
  have h : ∀ (a : Fin 0 → E) (b : W → Fin 0 → ℝ) (c : Matrix (Fin 0) (Fin 0) ℝ),
      (⟨0, 0, a, b, c⟩ : Border W E) = emptyColumns := fun a b c => by
    obtain rfl : a = Fin.elim0 := funext fun i => i.elim0
    obtain rfl : b = fun _ => Fin.elim0 := funext fun _ => funext fun i => i.elim0
    obtain rfl : c = 0 := Matrix.ext fun i => i.elim0
    rfl
  exact h _ _ _

variable {d : ℕ} {φ : Fin 4 → Fin d → ℝ}
  {U₁ T₁ U₂ T₂ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂] [Module ℝ T₂]
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}
  {R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d isSpaced_zero 4)
    (Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ)))}
  {R₂ : Realisation U0₂ T0₂ Q0₂ (PuncturedSections d isSpaced_zero 4)
    (Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ)))}
  {D₁ : ℝ → U₁ → T₁} {D₂ : ℝ → U₂ → T₂}
  {L : Bool → ℝ → PuncturedSections d isSpaced_zero 4 →L[ℝ]
    Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ))}
  {o₁ : ℝ → Border U₁ T₁ → ℤ} {o₂ : ℝ → Border U₂ T₂ → ℤ}
  {sgn : ∀ h : ℝ, ∀ hh : 1 / 5 ≤ h,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
  {Kg : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Bg : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Borders pushed from framings of the pieces frame strips patched
from them** at every parameter of the scaling, for long necks. -/
theorem eventually_isFraming_patched (hφ : IsGenericEnds φ)
    (hLc : ∀ k, ContinuousOn (L k) (Icc 0 1))
    (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L false τ) ∧ IsFredholm (L false τ))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L true τ) ∧ IsFredholm (L true τ))
    (hG : ∀ᶠ T in atTop, IsFramedStrip ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T) (φ 3) (φ 0)
      (cornerEnds (2 * T) φ))
    (hpat : ∃ c : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T)
      (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
        (gluePunctures_pair T)).IsPatched
          (rectangleFramedMap hh (Kg T) (Bg T) τ) (L false τ) (L true τ) c ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : Border U₁ T₁} {u' : Border U₂ T₂}
    (hu : u.IsFraming (D₁ τ) U0₁ T0₁ Q0₁) (hu' : u'.IsFraming (D₂ τ) U0₂ T0₂ Q0₂)
    {ℓ : Fin u.n → PuncturedSections d isSpaced_zero 4 →L[ℝ] ℝ}
    {ℓ' : Fin u'.n → PuncturedSections d isSpaced_zero 4 →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ x : U0₁, u.Q x i = ℓ i (R₁.emb x))
    (hℓ' : ∀ i, ∀ x : U0₂, u'.Q x i = ℓ' i (R₂.emb x)) {w : ℝ}
    (hwℓ : ∀ i, IsSeenWithin w (ℓ i)) (hwℓ' : ∀ i, IsSeenWithin w (ℓ' i)) :
    ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T)
      (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T),
      IsRectangleFraming
        ((pushBorder (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
            (gluePunctures_pair T)).cutE
          (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
            (gluePunctures_pair T)).resW (fun j => R₁.tgt ⟨u.ψ j, hu.1 j⟩) ℓ u.M).append
        (pushBorder (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
            (gluePunctures_pair T)).cutE'
          (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
            (gluePunctures_pair T)).resW' (fun j => R₂.tgt ⟨u'.ψ j, hu'.1 j⟩) ℓ' u'.M))
        (rectangleFramedMap hh (Kg T) (Bg T) τ) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hX := completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bordered_bound (R₁ := R₁) (D₁ := D₁) (L₁ := L false)
    (isCompact_singleton (x := τ))
    (fun s hs => (mem_singleton_iff.1 hs).symm ▸ hR₁ τ hτ)
    ((hLc false).mono (singleton_subset_iff.2 hτ)) hu.1 hu.2.1 hℓ
    fun s hs => (mem_singleton_iff.1 hs).symm ▸ hu
  obtain ⟨C₂, -, hC₂⟩ := exists_bordered_bound (R₁ := R₂) (D₁ := D₂) (L₁ := L true)
    (isCompact_singleton (x := τ))
    (fun s hs => (mem_singleton_iff.1 hs).symm ▸ hR₂ τ hτ)
    ((hLc true).mono (singleton_subset_iff.2 hτ)) hu'.1 hu'.2.1 hℓ'
    fun s hs => (mem_singleton_iff.1 hs).symm ▸ hu'
  obtain ⟨a, ha, han⟩ := hC₁ τ rfl
  obtain ⟨a', ha', han'⟩ := hC₂ τ rfl
  obtain ⟨c, hpat'⟩ := hpat
  set M₀ := max C₁ C₂
  have hM₀ : 0 ≤ M₀ := hC₁0.trans (le_max_left _ _)
  obtain ⟨η, hη, hsmall⟩ := FarFloer.Signs.exists_pos_forall_mul_lt
    (K := 2 * |c| * M₀ * (1 + (u.m : ℝ) + u'.m)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hblk⟩ := exists_isBlock_neckPatching (fun _ : Bool => isSpaced_zero) hp'
    (fun j => R₁.tgt ⟨u.ψ j, hu.1 j⟩) (fun j => R₂.tgt ⟨u'.ψ j, hu'.1 j⟩) hwℓ hwℓ' hη
  filter_upwards [hpat' η hη, eventually_ge_atTop N, hG] with T hT hTN hG hh hN
  have hW : CompleteSpace (PuncturedSections d (isSpaced_pair hh) 4) :=
    completeSpace_puncturedSections hp hp'
  have hP := hT hh hN τ hτ
  obtain ⟨hb, hb'⟩ := hblk T hTN hN (isSpaced_pair hh) (gluePunctures_pair T)
  refine (isFraming_pushBorder_append hP (isFredholm_index_rectangleFramedMap hG hφ hh hτ).1 hb hb'
    a a' ha ha' (han.trans (le_max_left _ _)) (han'.trans (le_max_right _ _)) hη.le hη.le ?_).1
  have h1 : (0 : ℝ) ≤ c := zero_le_one.trans hP.one_le
  have h2 := hsmall η le_rfl
  rw [abs_of_nonneg h1] at h2
  calc 2 * c * M₀ * (η + ((u.m : ℝ) + u'.m) * η)
      = 2 * c * M₀ * (1 + (u.m : ℝ) + u'.m) * η := by ring
    _ ≤ 1 / 2 := h2.le

/-- **The neck law for patched strips.** If at the parameter zero borders pushed from framings of
the pieces have the value one, and the empty borders frame the pieces at the parameter one, then
for long necks the empty border frames the patched strip and its sign is the product of those of
the pieces. -/
theorem eventually_rectangleFramedSign_patched (hφ : IsGenericEnds φ)
    (hs : ∀ h hh, IsRectangleModelSign hh φ (sgn h hh))
    (hLc : ∀ k, ContinuousOn (L k) (Icc 0 1))
    (hR₁ : ∀ τ ∈ Icc (0 : ℝ) 1, R₁.Realises (D₁ τ) (L false τ) ∧ IsFredholm (L false τ))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, R₂.Realises (D₂ τ) (L true τ) ∧ IsFredholm (L true τ))
    (hw₁ : HasWindows R₁) (hw₂ : HasWindows R₂) (hQ₁ : (fun _ => (0 : ℝ)) ∈ Q0₁)
    (hQ₂ : (fun _ => (0 : ℝ)) ∈ Q0₂) (ho₁ : IsPathSign U0₁ T0₁ Q0₁ D₁ o₁)
    (ho₂ : IsPathSign U0₂ T0₂ Q0₂ D₂ o₂) {f : Border U₁ T₁} {f' : Border U₂ T₂}
    (hf : f.IsFraming (D₁ 0) U0₁ T0₁ Q0₁) (hf' : f'.IsFraming (D₂ 0) U0₂ T0₂ Q0₂)
    {ℓ : Fin f.n → PuncturedSections d isSpaced_zero 4 →L[ℝ] ℝ}
    {ℓ' : Fin f'.n → PuncturedSections d isSpaced_zero 4 →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0₁, f.Q u i = ℓ i (R₁.emb u))
    (hℓ' : ∀ i, ∀ u : U0₂, f'.Q u i = ℓ' i (R₂.emb u)) {w : ℝ} (hwℓ : ∀ i, IsSeenWithin w (ℓ i))
    (hwℓ' : ∀ i, IsSeenWithin w (ℓ' i))
    (hG : ∀ᶠ T in atTop, IsFramedStrip ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T) (φ 3) (φ 0)
      (cornerEnds (2 * T) φ))
    (hpat : ∃ c : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T)
      (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
        (gluePunctures_pair T)).IsPatched
          (rectangleFramedMap hh (Kg T) (Bg T) τ) (L false τ) (L true τ) c ε)
    (hnorm : ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T)
      (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T),
      neckValue (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
          (gluePunctures_pair T))
        (sgn (2 * T) hh (scaledTerm ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T) 0)) (o₁ 0) (o₂ 0)
        f (fun j => R₁.tgt ⟨f.ψ j, hf.1 j⟩) ℓ f' (fun j => R₂.tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' = 1)
    {b : Border U₁ T₁} {b' : Border U₂ T₂}
    (hb0 : b = ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    (hb0' : b' = ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    (hb : b.IsFraming (D₁ 1) U0₁ T0₁ Q0₁) (hb' : b'.IsFraming (D₂ 1) U0₂ T0₂ Q0₂) :
    ∀ᶠ T in atTop, ∀ hh : 1 / 5 ≤ 2 * T,
      IsRectangleFraming emptyColumns (rectangleFramedMap hh (Kg T) (Bg T) 1) ∧
        rectangleFramedSign hh (sgn (2 * T) hh) (Kg T) (Bg T) emptyColumns =
          o₁ 1 b * o₂ 1 b' := by
  subst hb0 hb0'
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hG
  -- the family of long necks
  let ι := {T : ℝ // 4 < T ∧ T₀ ≤ T}
  set l : Filter ι := comap Subtype.val atTop
  have hN : ∀ k : ι, IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) k.1 := fun k =>
    ⟨k.2.1.le, fun _ c hc => by rw [Finset.mem_singleton.1 hc]; simpa using k.2.1⟩
  have hh : ∀ k : ι, 1 / 5 ≤ 2 * k.1 := fun k => by linarith [k.2.1]
  have hGι : ∀ k : ι, IsFramedStrip ({0, 2 * k.1} : Finset ℝ) (Kg k.1)
      (Bg k.1) (φ 3) (φ 0) (cornerEnds (2 * k.1) φ) := fun k =>
    hT₀ k.1 k.2.2
  choose o ho ho₀ ho₁' using fun k : ι =>
    exists_isPathSign_rectangleFramedMap hφ (hGι k) (hs (2 * k.1) (hh k))
  have hT : Tendsto (Subtype.val : ι → ℝ) l atTop := tendsto_comap
  obtain ⟨c, hpat'⟩ := hpat
  have hP : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair (hh k)) (hN k)
        (gluePunctures_pair k.1)).IsPatched
        (rectangleFramedMap (hh k) (Kg k.1) (Bg k.1) τ)
        (L false τ) (L true τ) c ε := fun ε hε =>
    (hT.eventually (hpat' ε hε)).mono fun k hk τ hτ => hk (hh k) (hN k) τ hτ
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hX := completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hW : ∀ k : ι, CompleteSpace (PuncturedSections d (isSpaced_pair (hh k)) 4) := fun k =>
    completeSpace_puncturedSections hp hp'
  have hLev : ∀ᶠ k : ι in l, (∀ τ ∈ Icc (0 : ℝ) 1,
      IsFredholm (rectangleFramedMap (hh k) (Kg k.1)
        (Bg k.1) τ)) ∧
      ContinuousOn (rectangleFramedMap (hh k) (Kg k.1)
        (Bg k.1)) (Icc 0 1) ∧
      IsPathSign ⊤ ⊤ (boundedForms (RectangleW d (hh k))) (fun τ => ⇑(rectangleFramedMap (hh k)
        (Kg k.1) (Bg k.1) τ)) (o k) :=
    Eventually.of_forall fun k =>
      ⟨fun τ hτ => (isFredholm_index_rectangleFramedMap (hGι k) hφ (hh k) hτ).1,
        continuousOn_rectangleFramedMap (hGι k) (hh k), ho k⟩
  have key := eventually_neckValue_eq (T := Subtype.val) (hC := fun _ : Bool => isSpaced_zero)
    (hC' := fun k => isSpaced_pair (hh k)) (hN := hN) (hG := fun k => gluePunctures_pair k.1)
    hp hp' hT hw₁ hw₂ hQ₁ hQ₂ hR₁ (hLc false) hR₂ (hLc true) hLev hP ho₁ ho₂ hf hb hf' hb' hℓ
    (ℓb := Fin.elim0) (fun i => i.elim0) hℓ' (ℓb' := Fin.elim0) (fun i => i.elim0) hwℓ
    (fun i => i.elim0) hwℓ' fun i => i.elim0
  have hfr₀ := hT.eventually (eventually_isFraming_patched hφ hLc hR₁ hR₂ hG ⟨c, hpat'⟩
    (left_mem_Icc.2 zero_le_one) hf hf' hℓ hℓ' hwℓ hwℓ')
  have hfr₁ := hT.eventually (eventually_isFraming_patched hφ hLc hR₁ hR₂ hG ⟨c, hpat'⟩
    (right_mem_Icc.2 zero_le_one) hb hb' (ℓ := Fin.elim0) (ℓ' := Fin.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (w := 0) (fun i => i.elim0) fun i => i.elim0)
  have hfin : ∀ᶠ k : ι in l, IsRectangleFraming emptyColumns
      (rectangleFramedMap (hh k) (Kg k.1) (Bg k.1) 1) ∧
      rectangleFramedSign (hh k) (sgn (2 * k.1) (hh k)) (Kg k.1)
        (Bg k.1) emptyColumns =
        o₁ 1 ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ *
          o₂ 1 ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ := by
    filter_upwards [key, hT.eventually hnorm, hfr₀, hfr₁] with k hk hk0 hF₀ hF₁
    have hfr0 := hF₀ (hh k) (hN k)
    have hfr1 := hF₁ (hh k) (hN k)
    replace hk0 := hk0 (hh k) (hN k)
    rw [pushBorder_append_empty] at hfr1
    refine ⟨hfr1, ?_⟩
    simp only [neckValue] at hk hk0
    change _ * _ = _ * _ at hk
    rw [ho₀ k _ hfr0, hk0, pushBorder_append_empty, ho₁' k _ hfr1] at hk
    have hpv : pieceValue (o₁ 1) (o₂ 1) (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border U₁ T₁)
        (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border U₂ T₂) =
        o₁ 1 ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ *
          o₂ 1 ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ := by
      show (-1 : ℤ) ^ (0 * (0 + 0)) * _ = _
      simp
    rw [hpv] at hk
    rcases ho₁.eq_one_or 1 (right_mem_Icc.2 zero_le_one) _ hb with e | e <;>
      rcases ho₂.eq_one_or 1 (right_mem_Icc.2 zero_le_one) _ hb' with e' | e' <;>
      rw [e, e'] at hk ⊢ <;> omega
  filter_upwards [eventually_comap.1 hfin, eventually_gt_atTop 4,
    eventually_ge_atTop T₀] with T hT' h4 hT₀' hh'
  exact hT' ⟨T, h4, hT₀'⟩ rfl

end FloerTheory.RectangleSigns

end
