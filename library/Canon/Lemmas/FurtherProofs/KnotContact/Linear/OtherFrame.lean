/-
The linearised equation on weighted sections in another complex frame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoMultiplier
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMultiplier

/-!
# Another frame

Two complex frames of one almost complex structure whose quotient is bounded at the scale along a
map give one linearised equation on weighted sections, with a border.

## Main results

* `KnotContact.FramedTarget.IsComplex.isInvertible_iff`
* `KnotContact.FramedTarget.IsComplex.isFredholm_iff`,
  `KnotContact.FramedTarget.IsComplex.isOnto_iff`
-/

open Set
open scoped ContDiff
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area scale)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace KnotContact.FramedTarget

variable {F₁ F₂ : FramedTarget} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {X : Finset ℂ} {C : ℝ}
  {w : ℂ → ℝ}

/-- The vectors of the frame `F₂` in the frame `F₁`, along the map `u`. -/
def change (F₁ F₂ : FramedTarget) (u : ℂ → Phase) (z : ℂ) : Vec →L[ℝ] Vec :=
  (F₁.frame (u z)).inverse.comp (F₂.frame (u z))

/-- The change of frame is bounded at the scale. -/
def IsBoundedChange (F₁ F₂ : FramedTarget) (X : Finset ℂ) (C : ℝ) (u : ℂ → Phase) : Prop :=
  ∀ z ∈ upperHalf \ X, ‖change F₁ F₂ u z‖ ≤ C ∧
    scale X z * ‖fderivWithin ℝ (change F₁ F₂ u) upperHalf z‖ ≤ C

theorem IsComplex.change_change (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex) {z : ℂ} (hz : (u z).2 ≠ 0) :
    (change F₁ F₂ u z).comp (change F₂ F₁ u z) = .id ℝ _ := by
  ext1 v
  simp only [change, ContinuousLinearMap.comp_apply, (h₂.isInvertible hz).self_apply_inverse,
    (h₁.isInvertible hz).inverse_apply_self]
  rfl

theorem IsComplex.contDiffOn_change (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) :
    ContDiffOn ℝ ∞ (change F₁ F₂ u) (puncturedHalf x) :=
  (h₁.contDiffOn_inverse hu h0).clm_comp (h₂.contDiffOn_frame.comp hu h0)

/-- The change of frame carries one linearised equation to the other. -/
theorem IsComplex.map_potential (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex) (h : F₁.acs = F₂.acs)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) {z : ℂ}
    (hz : z ∈ puncturedHalf x) (v : Vec) :
    change F₁ F₂ u z (Complex.I • v) = Complex.I • change F₁ F₂ u z v ∧
      fderivWithin ℝ (change F₁ F₂ u) upperHalf z 1 v +
        Complex.I • fderivWithin ℝ (change F₁ F₂ u) upperHalf z Complex.I v +
          F₁.potential u z (change F₁ F₂ u z v) = change F₁ F₂ u z (F₂.potential u z v) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_gauge h₁ h₂ h hu h0
  have h1 : ∀ y ∈ puncturedHalf x, change F₁ F₂ u y = (Φ y).restrictScalars ℝ := fun y hy =>
    ContinuousLinearMap.ext fun v => by
      rw [change, ContinuousLinearMap.comp_apply, (hΦ y hy).2.1,
        (h₁.isInvertible (h0 y hy)).inverse_apply_self]
      rfl
  have h2 : fderivWithin ℝ (change F₁ F₂ u) upperHalf z =
      fderivWithin ℝ (fun y => (Φ y).restrictScalars ℝ) upperHalf z :=
    Filter.EventuallyEq.fderivWithin_eq
      (Filter.mem_of_superset (puncturedHalf_mem_nhdsWithin hz) h1) (h1 z hz)
  obtain ⟨⟨e, he⟩, h3, h4⟩ := restrictScalars_inverse (hΦ z hz).1
  rw [h1 z hz, h2, (hΦ z hz).2.2]
  refine ⟨map_smul (Φ z) _ _, ?_⟩
  change _ = (Φ z).restrictScalars ℝ ((Φ z).inverse.restrictScalars ℝ _)
  rw [← h4, h3.self_apply_inverse]
  rfl

/-- The change of frame multiplies sections. -/
private theorem isMultiplier_change (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
    (hX : IsMarking X) (hx : upperHalf \ X = puncturedHalf x) (hw : IsWeight X C w) {C' : ℝ}
    (hc : IsBoundedChange F₁ F₂ X C' u) {G₁ G₂ : ℝ → Submodule ℝ Vec}
    (hG : ∀ s : ℝ, (s : ℂ) ∉ X → ∀ v ∈ G₂ s, change F₁ F₂ u s v ∈ G₁ s) :
    ScaledHalfPlane.IsMultiplier X w G₂ X w G₁ (max C' 1) (change F₁ F₂ u) := by
  have hle {a : ℝ} {z : ℂ} (hz : z ∈ upperHalf \ X) (ha : a ≤ C') : w z * a ≤ max C' 1 * w z := by
    rw [mul_comm (max C' 1)]
    exact mul_le_mul_of_nonneg_left (ha.trans (le_max_left _ _)) (hw.pos z hz).le
  refine ⟨le_max_right _ _, hx ▸ h₁.contDiffOn_change h₂ hu h0, hG, fun z hz => ?_, fun z hz => ?_,
    fun z hz => .inr ⟨?_, ?_⟩⟩ <;> rw [Finset.union_self] at hz
  · exact hle hz (hc z hz).1
  · exact hle hz (hc z hz).2
  all_goals exact le_mul_of_one_le_left (ScaledHalfPlane.scale_pos hX.1 hz.2).le (le_max_right _ _)

/-- The term of order zero in the other frame is bounded at the scale. -/
private theorem exists_norm_potential_le (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex)
    (h : F₁.acs = F₂.acs) (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) (hX : IsMarking X)
    (hx : upperHalf \ X = puncturedHalf x) {C' : ℝ} (hc₁ : IsBoundedChange F₁ F₂ X C' u)
    (hc₂ : IsBoundedChange F₂ F₁ X C' u)
    (hp : ∀ z ∈ upperHalf \ X, scale X z * ‖F₁.potential u z‖ ≤ C') :
    ∃ C'', ∀ z ∈ upperHalf \ X, scale X z * ‖F₂.potential u z‖ ≤ C'' := by
  refine ⟨C' * (2 * C' + C' * C'), fun z hz => ?_⟩
  have hz' : z ∈ puncturedHalf x := hx ▸ hz
  have hs := ScaledHalfPlane.scale_pos hX.1 hz.2
  set D := fderivWithin ℝ (change F₁ F₂ u) upperHalf z
  have hC : 0 ≤ C' := (norm_nonneg _).trans (hc₁ z hz).1
  rw [← le_div_iff₀' hs]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : F₂.potential u z v = change F₂ F₁ u z (D 1 v + Complex.I • D Complex.I v +
      F₁.potential u z (change F₁ F₂ u z v)) := by
    rw [(h₁.map_potential h₂ h hu h0 hz' v).2]
    exact (DFunLike.congr_fun (h₂.change_change h₁ (h0 z hz')) _).symm
  have h2 (b : ℂ) (hb : ‖b‖ = 1) : ‖D b v‖ ≤ C' / scale X z * ‖v‖ :=
    ((D b).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((D.unit_le_opNorm b hb.le).trans
      ((le_div_iff₀' hs).2 (hc₁ z hz).2)) (norm_nonneg v))
  have h3 : ‖F₁.potential u z (change F₁ F₂ u z v)‖ ≤ C' / scale X z * (C' * ‖v‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((le_div_iff₀' hs).2 (hp z hz))
      (ContinuousLinearMap.le_of_opNorm_le _ (hc₁ z hz).1 v) (norm_nonneg _) (by positivity))
  rw [h1]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hc₂ z hz).1 _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h2 1 (by simp)) ((norm_smul_le _ _).trans_eq (by
      rw [Complex.norm_I, one_mul]) |>.trans (h2 Complex.I (by simp))))) h3)) hC).trans_eq ?_
  ring

section Weighted

variable (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex) (h : F₁.acs = F₂.acs)
  (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
  (hX : IsMarking X) (hx : upperHalf \ X = puncturedHalf x) (hw : IsWeight X C w) {C' : ℝ}
  (hc₁ : IsBoundedChange F₁ F₂ X C' u) (hc₂ : IsBoundedChange F₂ F₁ X C' u)
  (hp : ∀ z ∈ upperHalf \ X, scale X z * ‖F₁.potential u z‖ ≤ C') {G₁ G₂ : ℝ → Submodule ℝ Vec}
  (hG : ∀ s : ℝ, (s : ℂ) ∉ X → ∀ v, change F₁ F₂ u s v ∈ G₁ s ↔ v ∈ G₂ s)
  {B : ℂ → Vec →L[ℝ] Vec} (hB : ∀ z ∈ upperHalf \ X, B z = F₂.potential u z)
include h₁ h₂ h hu h0 hX hx hw hc₁ hc₂ hp hG hB

/-- The changes of frame multiply sections, and the terms of order zero are bounded. -/
private theorem isMultiplier_isBoundedField :
    ScaledHalfPlane.IsMultiplier X w G₂ X w G₁ (max C' 1) (change F₁ F₂ u) ∧
      ScaledHalfPlane.IsMultiplier X w G₁ X w G₂ (max C' 1) (change F₂ F₁ u) ∧
      GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X (F₁.potential u)) ∧
      GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X B) := by
  obtain ⟨C'', hC''⟩ := exists_norm_potential_le h₁ h₂ h hu h0 hX hx hc₁ hc₂ hp
  refine ⟨isMultiplier_change h₁ h₂ hu h0 hX hx hw hc₁ fun s hs v => (hG s hs v).2,
    isMultiplier_change h₂ h₁ hu h0 hX hx hw hc₂ fun s hs v hv => (hG s hs _).1 ?_,
    ScaledHalfPlane.isBoundedField_symbol hX (hx ▸ (h₁.contDiffOn_potential hu h0).continuousOn) hp,
    ScaledHalfPlane.isBoundedField_symbol hX ((hx ▸
      (h₂.contDiffOn_potential hu h0).continuousOn : ContinuousOn _ (upperHalf \ X)).congr hB)
      fun z hz => hB z hz ▸ hC'' z hz⟩
  have hs' : (s : ℂ) ∈ puncturedHalf x := hx ▸ ⟨by simp [upperHalf], hs⟩
  have h1 := DFunLike.congr_fun (h₁.change_change h₂ (h0 s hs')) v
  exact (h1 : change F₁ F₂ u s (change F₂ F₁ u s v) = v) ▸ hv

/-- **Another frame** gives a Fredholm operator, if the first one does. -/
theorem IsComplex.isFredholm_iff : (ScaledHalfPlane.operator X w G₁ (F₁.potential u)).IsFredholm ↔
    (ScaledHalfPlane.operator X w G₂ B).IsFredholm := by
  have h0' : ∀ z ∈ upperHalf \ (X : Set ℂ), (u z).2 ≠ 0 := hx ▸ h0
  obtain ⟨hm₁, hm₂, hB₁, hB₂⟩ :=
    isMultiplier_isBoundedField h₁ h₂ h hu h0 hX hx hw hc₁ hc₂ hp hG hB
  exact ⟨hm₂.isFredholm hm₁ hX hw (fun z hz => ⟨h₁.change_change h₂ (h0' z hz),
    h₂.change_change h₁ (h0' z hz)⟩) hB₁ hB₂ fun z hz v => hB z hz ▸
      h₂.map_potential h₁ h.symm hu h0 (hx ▸ hz) v,
    hm₁.isFredholm hm₂ hX hw (fun z hz => ⟨h₂.change_change h₁ (h0' z hz),
      h₁.change_change h₂ (h0' z hz)⟩) hB₂ hB₁ fun z hz v => hB z hz ▸
        h₁.map_potential h₂ h hu h0 (hx ▸ hz) v⟩

/-- **Another frame** gives an equation that is onto with its added unknowns, if the first one
does. -/
theorem IsComplex.isOnto_iff {U Q : Type*} [Fintype U] {ψ₁ ψ₂ : U → ℂ → Vec}
    (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ₁ j z = change F₁ F₂ u z (ψ₂ j z))
    {f₁ f₂ : Q → ℂ →₀ (Vec →L[ℝ] ℝ)} :
    (⟨X, w, G₁, F₁.potential u, ψ₁, f₁⟩ : BorderedOperator 3 U Q).IsOnto ↔
      (⟨X, w, G₂, B, ψ₂, f₂⟩ : BorderedOperator 3 U Q).IsOnto := by
  have h0' : ∀ z ∈ upperHalf \ (X : Set ℂ), (u z).2 ≠ 0 := hx ▸ h0
  obtain ⟨hm₁, hm₂, hB₁, hB₂⟩ :=
    isMultiplier_isBoundedField h₁ h₂ h hu h0 hX hx hw hc₁ hc₂ hp hG hB
  exact ⟨hm₂.isOnto hm₁ hX hw (fun z hz => ⟨h₁.change_change h₂ (h0' z hz),
    h₂.change_change h₁ (h0' z hz)⟩) hB₁ hB₂ (fun z hz v => hB z hz ▸
      h₂.map_potential h₁ h.symm hu h0 (hx ▸ hz) v) fun j z hz => by
        rw [hψ j z hz]
        exact (DFunLike.congr_fun (h₂.change_change h₁ (h0' z hz)) _).symm,
    hm₁.isOnto hm₂ hX hw (fun z hz => ⟨h₂.change_change h₁ (h0' z hz),
      h₁.change_change h₂ (h0' z hz)⟩) hB₂ hB₁ (fun z hz v => hB z hz ▸
        h₁.map_potential h₂ h hu h0 (hx ▸ hz) v) hψ⟩

end Weighted

/-- **Another frame** gives the same linearised equation. -/
theorem IsComplex.isInvertible_iff (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex) (h : F₁.acs = F₂.acs)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
    (hX : IsMarking X) (hx : upperHalf \ X = puncturedHalf x) (hw : IsWeight X C w) {C' : ℝ}
    (hc₁ : IsBoundedChange F₁ F₂ X C' u) (hc₂ : IsBoundedChange F₂ F₁ X C' u)
    (hp : ∀ z ∈ upperHalf \ X, scale X z * ‖F₁.potential u z‖ ≤ C') {U Q : Type*} [Fintype U]
    [Fintype Q] {G₁ G₂ : ℝ → Submodule ℝ Vec}
    (hG : ∀ s : ℝ, (s : ℂ) ∉ X → ∀ v, change F₁ F₂ u s v ∈ G₁ s ↔ v ∈ G₂ s)
    {B : ℂ → Vec →L[ℝ] Vec} (hB : ∀ z ∈ upperHalf \ X, B z = F₂.potential u z)
    {ψ₁ ψ₂ : U → ℂ → Vec} (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ₁ j z = change F₁ F₂ u z (ψ₂ j z))
    {f₁ f₂ : Q → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf₁ : ∀ i (v : ℂ → Vec), ((f₁ i).sum fun z ℓ => ℓ (change F₁ F₂ u z (v z))) =
      (f₂ i).sum fun z ℓ => ℓ (v z))
    (hf₂ : ∀ i (v : ℂ → Vec), ((f₂ i).sum fun z ℓ => ℓ (change F₂ F₁ u z (v z))) =
      (f₁ i).sum fun z ℓ => ℓ (v z)) :
    (∃ M, (⟨X, w, G₁, F₁.potential u, ψ₁, f₁⟩ : BorderedOperator 3 U Q).IsInvertible M) ↔
      ∃ M, (⟨X, w, G₂, B, ψ₂, f₂⟩ : BorderedOperator 3 U Q).IsInvertible M := by
  have h0' : ∀ z ∈ upperHalf \ (X : Set ℂ), (u z).2 ≠ 0 := hx ▸ h0
  obtain ⟨hm₁, hm₂, hB₁, hB₂⟩ :=
    isMultiplier_isBoundedField h₁ h₂ h hu h0 hX hx hw hc₁ hc₂ hp hG hB
  constructor
  · rintro ⟨M, hM⟩
    exact hM.of_multiplier hX hw hm₂ hm₁ (fun z hz => ⟨h₁.change_change h₂ (h0' z hz),
      h₂.change_change h₁ (h0' z hz)⟩) hB₁ hB₂ (fun z hz v => hB z hz ▸
        h₂.map_potential h₁ h.symm hu h0 (hx ▸ hz) v) (.refl _) (fun j z hz => by
          rw [Equiv.refl_apply, hψ j z hz]
          exact (DFunLike.congr_fun (h₂.change_change h₁ (h0' z hz)) _).symm) hf₁
  · rintro ⟨M, hM⟩
    exact hM.of_multiplier hX hw hm₁ hm₂ (fun z hz => ⟨h₂.change_change h₁ (h0' z hz),
      h₁.change_change h₂ (h0' z hz)⟩) hB₂ hB₁ (fun z hz v => hB z hz ▸
        h₁.map_potential h₂ h hu h0 (hx ▸ hz) v) (.refl _) hψ hf₂

end KnotContact.FramedTarget

end
