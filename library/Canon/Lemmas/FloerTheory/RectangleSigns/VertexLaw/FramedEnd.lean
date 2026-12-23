/-
The sign of the column and the value at a framed strip glued with a disc at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PathSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSign
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.EndNear
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.PathValue

/-!
# The law at an infinite end for framed strips

A framed strip over a rectangle that agrees on one side of a long window with a fixed one and is
near a strip with bounded fields moved out to an infinite end on the other is patched from them
all along the scaling.  So
if `κ` is the sign of the gluing of the potentials at the start, the border by a column seen by
the rectangle and an equation seen by the strip frames, and its sign is minus the product of `κ`
and the signs of the two pieces (Ozsváth and Szabó, proof of Theorem 8.16, with
signs).

## Main results

* `FloerTheory.RectangleSigns.exists_isPatched_framedEnd`: the patchings along the scaling.
* `FloerTheory.RectangleSigns.exists_start_value`: the value at the start, from the sign of the
  gluing of potentials.
* `FloerTheory.RectangleSigns.exists_rectangleFramedSign_coordinateBorder`: the sign.
-/

open Set Filter Topology MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured FarFloer.Signs
open HeegaardFloer (strip)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ φ₁ : Fin 4 → Fin d → ℝ} {φp φm : Fin d → ℝ}
  {σ : ℤˣ}
  {K₁ K₂ : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {K : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {L₂ : ℝ → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) (4 : ℝ≥0∞) →L[ℝ]
    Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))}

/-- A point far out at an end is far from both punctures. -/
theorem scaledTerm_of_end (hh : 1 / 5 ≤ h) {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {τ : ℝ} {x : ℝ × ℝ}
    (hx : h + 1 ≤ |x.2|) : scaledTerm ({0, h} : Finset ℝ) K B τ x = B x := by
  refine scaledTerm_of_far fun c hc => ?_
  by_contra! hlt
  have hc' : c = 0 ∨ c = h := by simpa using hc
  have h₁ : |x.2 - c| < 1 / 4 := by
    have h₀ := abs_sub_lt_of_cornerSize_lt (hlt.trans (by norm_num : (1 : ℝ) / 256 < 1 / 4))
    simpa [Complex.equivRealProdCLM_symm_apply] using h₀
  have h₂ : |c| ≤ h := by
    rcases hc' with rfl | rfl
    · rw [abs_zero]; linarith
    · rw [abs_of_nonneg (by linarith)]
  have h₃ := abs_sub_abs_le_abs_sub x.2 c
  linarith

/-- The fields along the scaling are continuous inside the strip. -/
theorem continuousOn_framed_fields {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) (hh : 1 / 5 ≤ h)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun x => K (τ, x)) (interior strip) ∧
      ContinuousOn (scaledTerm ({0, h} : Finset ℝ) K B τ) (interior strip) := by
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh hτ
  refine ⟨(hA.continuousOn.add (continuousOn_const (c := Gauge.mulI d))).congr fun x _ => by simp,
    ContinuousOn.congr (((continuousOn_scale (C := ({0, h} : Finset ℝ))).mono
      (interior_strip_eq_openStrip ▸ Subset.rfl)).inv₀
      (fun x _ => (scale_spec _ x).1.ne') |>.smul hB.continuousOn) fun x _ => ?_⟩
  simp [inv_smul_smul₀ (scale_spec _ x).1.ne']

/-- The sides of the window at an infinite end, in the values of both fields: the first is exact,
the second up to `e`. -/
structure IsEndGlued (σ : ℤˣ) (T e : ℝ) (K K₁ K₂ : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  main : ∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * T - T / 2 →
    B x = B₁ x ∧ ∀ τ ∈ Icc (0 : ℝ) 1, K (τ, x) = K₁ (τ, x)
  moved : ∀ x ∈ interior strip, 2 * T - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
    ‖B x - B₂ (moveTime (sideShift σ T) x)‖ ≤ e ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖K (τ, x) - K₂ (τ, moveTime (sideShift σ T) x)‖ ≤ e

/-- **The patchings along the scaling.**  Framed strips that agree on one side of long windows
with a fixed one and are close to another on the other side are, all along the scaling, finely
patched from them. -/
theorem exists_isPatched_framedEnd
    (hK₁ : IsFramedStrip ({0, h} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds h φ₁))
    (hK₂ : (∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip, ‖K₂ (τ, x)‖ ≤ M) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => K₂ (τ, x)) (interior strip)) ∧
      ContinuousOn B₂ (interior strip))
    (hL₂ : ∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (fun x => K₂ (τ, x)) B₂ (L₂ τ))
    (hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h} : Finset ℝ) (K T) (B T) (φ 3) (φ 0) (cornerEnds h φ) ∧
        IsEndGlued σ T e (K T) K₁ K₂ (B T) B₁ B₂) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hU : T ≤ T) (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched
        (rectangleFramedMap hh (K T) (B T) τ) (rectangleFramedMap hh K₁ B₁ τ) (L₂ τ) c ε := by
  have hC := isSpaced_pair hh
  obtain ⟨M₁, hM₁⟩ := exists_bound_family hK₁ hC
  obtain ⟨⟨M₂, hM₂⟩, hK₂c, hB₂c⟩ := hK₂
  set a := max (max M₁ M₂) 0 + 1
  have ha : 0 ≤ a := add_nonneg (le_max_right _ _) zero_le_one
  have ha₁ : M₁ ≤ a - 1 := by
    rw [add_sub_cancel_right]; exact (le_max_left _ _).trans (le_max_left _ _)
  have ha₂ : M₂ ≤ a - 1 := by
    rw [add_sub_cancel_right]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨c, Kc, hc, hKc, hp⟩ :=
    exists_isPatched_endPatching_near d (C := ({0, h} : Finset ℝ)) (p := 4) hC ha
  refine ⟨c, hc, fun ε hε => ?_⟩
  set e := min 1 (ε / (8 * c))
  have he : 0 < e := lt_min one_pos (by positivity)
  filter_upwards [hK e he, eventually_ge_atTop (2 * (h + 1)),
    eventually_ge_atTop (2 * Kc / ε + 1)] with T ⟨hKT, hgl⟩ hTh hTε hU hT hF τ hτ
  have hle' : Kc / T + 4 * c * e ≤ ε := by
    have h₁ : Kc / T ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hε).1 (show 2 * Kc / ε ≤ T by linarith)
      linarith
    have h₂ : 4 * c * e ≤ 4 * c * (ε / (8 * c)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    rw [show 4 * c * (ε / (8 * c)) = ε / 2 by field_simp; ring] at h₂
    linarith
  have hmove : ∀ x ∈ interior strip,
      moveTime (sideShift σ T) x ∈ interior strip := fun x hx => by
    rw [mem_interior_strip_iff] at hx ⊢
    simpa [moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hx
  have hA : ∀ x ∈ interior strip, ∀ v, ‖K T (τ, x) v‖ ≤ a * ‖v‖ ∧ ‖K₁ (τ, x) v‖ ≤ a * ‖v‖ ∧
      ‖K₂ (τ, x) v‖ ≤ a * ‖v‖ := fun x hx v => by
    have e₁ : ∀ y ∈ interior strip, ‖K₁ (τ, y)‖ ≤ a - 1 := fun y hy =>
      (hM₁ τ hτ y (interior_strip_subset hy)).trans ha₁
    have e₂ : ∀ y ∈ interior strip, ‖K₂ (τ, y)‖ ≤ a - 1 := fun y hy =>
      (hM₂ τ hτ y hy).trans ha₂
    refine ⟨ContinuousLinearMap.le_of_opNorm_le _ ?_ v,
      ContinuousLinearMap.le_of_opNorm_le _ (by linarith [e₁ x hx]) v,
      ContinuousLinearMap.le_of_opNorm_le _ (by linarith [e₂ x hx]) v⟩
    by_cases hs : ((σ : ℤ) : ℝ) * x.2 ≤ 2 * T - T / 2
    · rw [(hgl.main x hx hs).2 τ hτ]
      linarith [e₁ x hx]
    · have h' := norm_le_norm_add_norm_sub' (K T (τ, x)) (K₂ (τ, moveTime (sideShift σ T) x))
      linarith [e₂ _ (hmove x hx), min_le_left 1 (ε / (8 * c)),
        (hgl.moved x hx (by linarith)).2 τ hτ]
  have hmain : ∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * T - T / 2 →
      K T (τ, x) = K₁ (τ, x) ∧ scaledTerm ({0, h} : Finset ℝ) (K T) (B T) τ x =
        scaledTerm ({0, h} : Finset ℝ) K₁ B₁ τ x := fun x hx hs => by
    obtain ⟨hB, hKx⟩ := hgl.main x hx hs
    refine ⟨hKx τ hτ, ?_⟩
    simp only [scaledTerm, cornerShift, hB, hKx τ hτ, hKx 1 (right_mem_Icc.2 zero_le_one)]
  have hmoved : ∀ x ∈ interior strip, 2 * T - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
      ‖K T (τ, x) - K₂ (τ, moveTime (sideShift σ T) x)‖ ≤ e ∧
        ‖scaledTerm ({0, h} : Finset ℝ) (K T) (B T) τ x -
          B₂ (moveTime (sideShift σ T) x)‖ ≤ e := fun x hx hs => by
    obtain ⟨hB, hKx⟩ := hgl.moved x hx hs
    have hle : h + 1 ≤ |x.2| := by
      have h₁ : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
      linarith
    exact ⟨hKx τ hτ, by rwa [scaledTerm_of_end hh hle]⟩
  have hcont : ∀ {φ' : Fin 4 → Fin d → ℝ} {K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      IsFramedStrip ({0, h} : Finset ℝ) K' B' (φ' 3) (φ' 0) (cornerEnds h φ') →
        ContinuousOn (fun x => K' (τ, x)) (interior strip) ∧
          ContinuousOn (scaledTerm ({0, h} : Finset ℝ) K' B' τ) (interior strip) := fun hK' =>
    continuousOn_framed_fields hK' hh hτ
  exact (hp σ T T hU hT hF e _ _ _ _ _ _ _ _ _ (isLeadMap_rectangleFramedMap (hh := hh) hKT hτ)
    (isLeadMap_rectangleFramedMap (hh := hh) hK₁ hτ) (hL₂ τ hτ) he.le hA (hcont hKT) (hcont hK₁)
    ⟨hK₂c τ hτ, hB₂c⟩
    hmain hmoved).mono hle'

/-- A block with evaluations as forms is one with bounded forms. -/
theorem isBorderBlock_banach {U₁ T₁ X X' Y Y' : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup T₁] [Module ℝ T₁] {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁}
    {Q0₁ : Set (U₁ → ℝ)} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₁ : Realisation U0₁ T0₁ Q0₁ X Y}
    {P : Patching X X' (PuncturedSections d hC p) Y Y' (Lp (Fin d → ℂ) p (puncturedMeasure C))}
    {m n : ℕ} {ψ : Fin m → T₁} {ℓ : Fin n → X →L[ℝ] ℝ}
    {Ψ : Fin m → Lp (Fin d → ℂ) p (puncturedMeasure C)}
    {QG : PuncturedSections d hC p → Fin n → ℝ} {ℓG : Fin n → PuncturedSections d hC p →L[ℝ] ℝ}
    {δ : ℝ} (H : P.IsBorderBlock R₁ (pointRealisation d hC hp hp') ψ ℓ Ψ QG ℓG δ) :
    P.IsBorderBlock R₁ (banachRealisation _ _) ψ ℓ Ψ QG ℓG δ :=
  ⟨H.mem, H.mem_whole, fun i => pointForms_subset hp hp' (H.mem_forms i), H.forms_eq, H.block⟩

/-- Blocks with evaluations as forms are blocks with bounded forms. -/
theorem hasBlocks_banach {U₁ T₁ ι X X' Y Y' : Type*} [AddCommGroup U₁] [Module ℝ U₁]
    [AddCommGroup T₁] [Module ℝ T₁] {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁}
    {Q0₁ : Set (U₁ → ℝ)} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {R₁ : Realisation U0₁ T0₁ Q0₁ X Y}
    {P : ι → ℝ → Patching X X' (PuncturedSections d hC p) Y Y'
      (Lp (Fin d → ℂ) p (puncturedMeasure C))} {l : Filter ι}
    (H : HasBlocks P l R₁ fun _ => pointRealisation d hC hp hp') :
    HasBlocks P l R₁ fun _ => banachRealisation _ _ := fun m n ψ Q hψ hQ => by
  obtain ⟨ℓ, hℓ, hB⟩ := H m n ψ Q hψ hQ
  refine ⟨ℓ, hℓ, fun δ hδ => (hB δ hδ).mono ?_⟩
  rintro k ⟨Ψ, QG, e, ℓG, he, hc, hb⟩
  exact ⟨Ψ, QG, e, ℓG, he, hc, fun τ hτ =>
    ⟨isBorderBlock_banach hp hp' (hb τ hτ).1, (hb τ hτ).2⟩⟩

/-- A vector near an inserted one is a block with bounded forms for long necks. -/
theorem exists_isBorderBlock_column {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (ψ : Lp (Fin d → ℂ) p (puncturedMeasure C)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∃ A : ℝ, ∀ (σ : ℤˣ) (T : ℝ), A ≤ T → ∀ (hU : T ≤ T) (hT : 4 ≤ T)
      (hF : IsFarBelow C T) (Ψ : Lp (Fin d → ℂ) p (puncturedMeasure C)),
      ‖Ψ - (endPatching d p σ hC hU hT hF).cutE ψ‖ ≤ a →
        (endPatching d p σ hC hU hT hF).IsBorderBlock (pointRealisation d hC hp hp')
          (banachRealisation _ _) (fun _ : Fin 1 => ψ) Fin.elim0 (fun _ => Ψ)
          (fun _ => Fin.elim0) Fin.elim0 δ := by
  obtain ⟨a, ha, A, h⟩ := exists_isBlock_main (hC := hC) hp hp' (fun _ : Fin 1 => ψ)
    (x := (Fin.elim0 : Fin 0 → ℝ × ℝ)) (fun i => i.elim0) Fin.elim0 hδ
  refine ⟨a, ha, A, fun σ T hA hU hT hF Ψ hΨ => ?_⟩
  have hb := h σ T T hA hU hT hF (fun _ => Ψ) fun _ => hΨ
  exact ⟨fun _ => trivial, fun _ => trivial, fun i => i.elim0, fun i => i.elim0,
    ⟨hb.vec_cut, hb.vec_res, hb.vec_other, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩

/-- An evaluation at a moved point is a block with bounded forms for long necks. -/
theorem exists_isBorderBlock_eval {U₂ T₂ : Type*} [AddCommGroup U₂] [Module ℝ U₂] [AddCommGroup T₂]
    [Module ℝ T₂] {U0₂ : Submodule ℝ U₂} {T0₂ : Submodule ℝ T₂} {Q0₂ : Set (U₂ → ℝ)}
    {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₂ : Realisation U0₂ T0₂ Q0₂ (PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ (σ : ℤˣ) (T : ℝ), A ≤ T → ∀ (hU : T ≤ T) (hT : 4 ≤ T) (hF : IsFarBelow C T),
      (endPatching d p σ hC hU hT hF).swap.IsBorderBlock R₂
        (banachRealisation _ _) Fin.elim0 (fun _ : Fin 1 => ℓ.comp (pointEval hp hp' p₀)) Fin.elim0
        (fun w _ => ℓ.comp (pointEval hp hp' (p₀ + (0, sideShift σ T))) w)
        (fun _ => ℓ.comp (pointEval hp hp' (p₀ + (0, sideShift σ T)))) δ := by
  obtain ⟨a, -, A, h⟩ := exists_isBlock_strip (hC := hC) hp hp'
    (Fin.elim0 : Fin 0 → Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)))
    (x := fun _ : Fin 1 => p₀) (fun _ => hp₀) (fun _ => ℓ) hδ
  refine ⟨A, fun σ T hA hU hT hF => ?_⟩
  have hb := h σ T T hA hU hT hF Fin.elim0 fun j => j.elim0
  rw [show (p₀ + (0, sideShift σ T)) = (p₀.1, p₀.2 + sideShift σ T) by ext <;> simp]
  exact ⟨fun j => j.elim0, fun j => j.elim0, fun _ => ⟨_, rfl⟩, fun _ _ => rfl,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i x => hb.form_cut i x,
      fun i x => hb.form_other i x, fun i x => hb.form_res i x⟩⟩

/-- **Blocks of the value at the start.**  Where `κ` is the sign of the gluing for the potentials
at the start, framings of the pieces there have fine blocks of that value. -/
theorem exists_blocks_vertexSign
    {sgn sgn₁ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ} {κ : ℤ}
    (hv : IsVertexSign σ hh φ₁ φ φm φp s sgn₁ sgn κ)
    {B₀ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsRectanglePotential h φ₁ A)
    (hS : IsPotential φm φp S) {c : ℝ}
    (hB : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      IsRectanglePotential h φ (B₀ T) ∧
        (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh (B₀ T))
          (rectangleModelMap hh A) (spacedStripMap S) c ε)
    {f : RectangleBorder d hh} {g : HeegaardFloer.StripBorder d}
    (hf : f.IsFraming (rectangleModelMap hh A) ((⊤ : Submodule ℝ (RectangleW d hh)) : Set _)
      (⊤ : Submodule ℝ (RectangleE d h)) (pointForms d 4 (isSpaced_pair hh)))
    (hg : IsModelFraming g S) :
    ∃ (ℓ : Fin f.n → RectangleW d hh →L[ℝ] ℝ)
      (ℓ' : Fin g.n → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ] ℝ),
      (∀ i u, f.Q u i = ℓ i u) ∧
      (∀ i, ∀ u : sectionSubmodule d, g.Q u i =
        ℓ' i ((spacedStripRealisation two_lt_four four_ne_top).emb u)) ∧
      ∀ δ > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
        ∃ Ψ QG ℓG Ψ' QG' ℓG',
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) f.ψ ℓ Ψ QG ℓG δ ∧
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock
            (spacedStripRealisation two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) g.ψ ℓ' Ψ' QG' ℓG' δ ∧
          sgn (B₀ T) (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : RectangleBorder d hh)
            ⟨g.m, g.n, Ψ', QG', g.M⟩) * pieceValue (sgn₁ A) (s S) f g = κ := by
  have hp : (2 : ℝ≥0∞) < 4 := two_lt_four
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := four_ne_top
  let ι := {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T}
  let l : Filter ι := comap Subtype.val atTop
  have hlim : Tendsto (fun k : ι => k.1) l atTop := tendsto_comap
  obtain ⟨ℓ, hℓ, hb⟩ := hasBlocks_main (σ := σ) (hC := isSpaced_pair hh) (fun _ => le_rfl)
    (fun k : ι => k.2.1) (fun k => k.2.2) hlim hp hp' (pointRealisation d (isSpaced_pair hh) hp hp')
    (fun _ hq => exists_eval_of_pointForms (hh := hh) hp hp' hq) f.m f.n f.ψ f.Q hf.1 hf.2.1
  obtain ⟨ℓ', hℓ', hb'⟩ := hasBlocks_strip (σ := σ) (hC := isSpaced_pair hh) (fun _ => le_rfl)
    (fun k : ι => k.2.1) (fun k => k.2.2) hlim hp hp' (spacedStripRealisation hp hp')
    (fun _ hq => exists_eval_of_stripForms hp hp' hq) g.m g.n g.ψ g.Q hg.1 hg.2.1
  refine ⟨ℓ, ℓ', fun i u => hℓ i ⟨u, trivial⟩, hℓ', fun δ hδ => ?_⟩
  obtain ⟨η, hη, hval⟩ := hv A S hA hS f g hf hg ℓ ℓ' (fun i u => hℓ i ⟨u, trivial⟩) hℓ' c
  have key : ∀ᶠ k in l, ∃ Ψ QG ℓG Ψ' QG' ℓG',
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2).IsBorderBlock
        (pointRealisation d (isSpaced_pair hh) hp hp')
        (banachRealisation (RectangleW d hh) (RectangleE d h)) f.ψ ℓ Ψ QG ℓG δ ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2).swap.IsBorderBlock
        (spacedStripRealisation hp hp')
        (banachRealisation (RectangleW d hh) (RectangleE d h)) g.ψ ℓ' Ψ' QG' ℓG' δ ∧
      sgn (B₀ k.1) (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : RectangleBorder d hh)
        ⟨g.m, g.n, Ψ', QG', g.M⟩) * pieceValue (sgn₁ A) (s S) f g = κ := by
    have hb₁ := hb _ (lt_min hδ hη)
    have hb₂ := hb' _ (lt_min hδ hη)
    have hv₁ := hlim.eventually hval
    have hB₁ := hlim.eventually (hB η hη)
    refine (((hb₁.and hb₂).and hv₁).and hB₁).mono fun k hk₀ => ?_
    obtain ⟨⟨⟨⟨Ψ, QG, _, ℓG, _, _, u⟩, ⟨Ψ', QG', _, ℓG', _, _, u'⟩⟩, hk⟩, hk'⟩ := hk₀
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    refine ⟨Ψ 0, QG 0, ℓG 0, Ψ' 0, QG' 0, ℓG' 0,
      isBorderBlock_banach hp hp' (isBorderBlock_mono (u 0 m0).1 (min_le_left _ _)),
      isBorderBlock_banach hp hp' (isBorderBlock_mono (u' 0 m0).1 (min_le_left _ _)), ?_⟩
    exact hk k.2.1 k.2.2 (B₀ k.1) (hk' k.2.1 k.2.2).1 (hk' k.2.1 k.2.2).2 _ _ _ _ _ _
      (isBorderBlock_mono (u 0 m0).1 (min_le_right _ _))
      (isBorderBlock_mono (u' 0 m0).1 (min_le_right _ _))
  exact (eventually_comap.1 key).mono fun T hT' hT hF => hT' ⟨T, hT, hF⟩ rfl

/-- At the start of the scaling of framed strips patched along it the blocks have the value. -/
theorem exists_blocks_start
    {sgn sgn₁ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ} {κ : ℤ}
    (hK₁ : IsFramedStrip ({0, h} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds h φ₁))
    (hS : IsPotential φm φp B₂) (hL₀ : L₂ 0 = spacedStripMap B₂)
    (hv : IsVertexSign σ hh φ₁ φ φm φp s sgn₁ sgn κ)
    (hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h} : Finset ℝ) (K T) (B T) (φ 3) (φ 0) (cornerEnds h φ) ∧
        IsEndGlued σ T e (K T) K₁ K₂ (B T) B₁ B₂) {c : ℝ}
    (hpatch : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hU : T ≤ T) (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched
        (rectangleFramedMap hh (K T) (B T) τ) (rectangleFramedMap hh K₁ B₁ τ) (L₂ τ) c ε)
    {f : RectangleBorder d hh} {g : HeegaardFloer.StripBorder d}
    (hf : f.IsFraming (rectangleFramedMap hh K₁ B₁ 0)
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set _) (⊤ : Submodule ℝ (RectangleE d h))
      (pointForms d 4 (isSpaced_pair hh)))
    (hg : IsModelFraming g B₂) :
    ∃ (ℓ : Fin f.n → RectangleW d hh →L[ℝ] ℝ)
      (ℓ' : Fin g.n → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ] ℝ),
      (∀ i u, f.Q u i = ℓ i u) ∧
      (∀ i, ∀ u : sectionSubmodule d, g.Q u i =
        ℓ' i ((spacedStripRealisation two_lt_four four_ne_top).emb u)) ∧
      ∀ δ > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
        ∃ Ψ QG ℓG Ψ' QG' ℓG',
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) f.ψ ℓ Ψ QG ℓG δ ∧
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock
            (spacedStripRealisation two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) g.ψ ℓ' Ψ' QG' ℓG' δ ∧
          sgn (scaledTerm ({0, h} : Finset ℝ) (K T) (B T) 0)
              (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : RectangleBorder d hh)
                ⟨g.m, g.n, Ψ', QG', g.M⟩) *
            pieceValue (sgn₁ (scaledTerm ({0, h} : Finset ℝ) K₁ B₁ 0)) (s B₂) f g = κ := by
  rw [rectangleFramedMap_zero hK₁] at hf
  refine exists_blocks_vertexSign hv (isRectanglePotential_scaledTerm hK₁ hh) hS (c := c)
    (fun ε hε => ?_) hf hg
  filter_upwards [hK 1 one_pos, hpatch ε hε] with T hT' hP' hT hF
  have h0 := hP' le_rfl hT hF 0 (left_mem_Icc.2 zero_le_one)
  rw [rectangleFramedMap_zero hT'.1, rectangleFramedMap_zero hK₁, hL₀] at h0
  exact ⟨isRectanglePotential_scaledTerm hT'.1 hh, h0⟩

/-- Orientations along the scalings of a family of framed strips. -/
theorem exists_pathSigns {ι : Type*}
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {K : ι → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hφ : IsGenericEnds φ)
    (hs : IsRectangleModelSign hh φ sgn) :
    ∃ o : ι → ℝ → RectangleBorder d hh → ℤ, ∀ k,
      IsFramedStrip ({0, h} : Finset ℝ) (K k) (B k) (φ 3) (φ 0) (cornerEnds h φ) →
        IsPathSign ⊤ ⊤ (boundedForms (RectangleW d hh))
          (fun τ => ⇑(rectangleFramedMap hh (K k) (B k) τ)) (o k) ∧
        (∀ f, IsRectangleFraming f (rectangleFramedMap hh (K k) (B k) 0) →
          o k 0 f = sgn (scaledTerm ({0, h} : Finset ℝ) (K k) (B k) 0) f) ∧
        ∀ f, IsRectangleFraming f (rectangleFramedMap hh (K k) (B k) 1) →
          o k 1 f = rectangleFramedSign hh sgn (K k) (B k) f := by
  classical
  choose o ho using fun k => show ∃ o : ℝ → RectangleBorder d hh → ℤ,
      IsFramedStrip ({0, h} : Finset ℝ) (K k) (B k) (φ 3) (φ 0) (cornerEnds h φ) →
        IsPathSign ⊤ ⊤ (boundedForms (RectangleW d hh))
          (fun τ => ⇑(rectangleFramedMap hh (K k) (B k) τ)) o ∧
        (∀ f, IsRectangleFraming f (rectangleFramedMap hh (K k) (B k) 0) →
          o 0 f = sgn (scaledTerm ({0, h} : Finset ℝ) (K k) (B k) 0) f) ∧
        ∀ f, IsRectangleFraming f (rectangleFramedMap hh (K k) (B k) 1) →
          o 1 f = rectangleFramedSign hh sgn (K k) (B k) f by
    by_cases hk : IsFramedStrip ({0, h} : Finset ℝ) (K k) (B k) (φ 3) (φ 0) (cornerEnds h φ)
    · obtain ⟨o, ho⟩ := exists_isPathSign_rectangleFramedMap (hh := hh) hφ hk hs
      exact ⟨o, fun _ => ho⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  exact ⟨o, ho⟩

/-- Borders of the strip of a rectangle and of the smooth strip have blocks at an end. -/
theorem hasBlocks_endPatching (σ : ℤˣ) (hh : 1 / 5 ≤ h) :
    HasBlocks (fun (k : {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T}) (_ : ℝ) =>
        endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2) (comap Subtype.val atTop)
      (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
      (fun _ => banachRealisation (RectangleW d hh) (RectangleE d h)) ∧
    HasBlocks (fun (k : {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T}) (_ : ℝ) =>
        (endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2).swap) (comap Subtype.val atTop)
      (spacedStripRealisation two_lt_four four_ne_top)
      fun _ => banachRealisation (RectangleW d hh) (RectangleE d h) :=
  ⟨hasBlocks_banach two_lt_four four_ne_top (hasBlocks_main (fun _ => le_rfl) (fun k => k.2.1)
      (fun k => k.2.2) tendsto_comap two_lt_four four_ne_top _
      fun _ hq => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top hq),
    hasBlocks_banach two_lt_four four_ne_top (hasBlocks_strip (fun _ => le_rfl) (fun k => k.2.1)
      (fun k => k.2.2) tendsto_comap two_lt_four four_ne_top _
      fun _ hq => exists_eval_of_stripForms two_lt_four four_ne_top hq)⟩

/-- The value at the start of the scaling, along the long necks. -/
theorem exists_start_value
    {sgn sgn₁ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ} {κ : ℤ}
    {D₂ : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {o₂ : ℝ → HeegaardFloer.StripBorder d → ℤ}
    (hK₁ : IsFramedStrip ({0, h} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds h φ₁))
    (hS : IsPotential φm φp B₂) (hL₀ : L₂ 0 = spacedStripMap B₂)
    (hs₂ : ∀ g : HeegaardFloer.StripBorder d, g.IsFraming (D₂ 0)
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d)
      (HeegaardFloer.stripForms d) → IsModelFraming g B₂ ∧ o₂ 0 g = s B₂ g)
    (hv : IsVertexSign σ hh φ₁ φ φm φp s sgn₁ sgn κ)
    (hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h} : Finset ℝ) (K T) (B T) (φ 3) (φ 0) (cornerEnds h φ) ∧
        IsEndGlued σ T e (K T) K₁ K₂ (B T) B₁ B₂) {c : ℝ}
    (hpatch : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hU : T ≤ T) (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).IsPatched
        (rectangleFramedMap hh (K T) (B T) τ) (rectangleFramedMap hh K₁ B₁ τ) (L₂ τ) c ε)
    (f : RectangleBorder d hh) (g : HeegaardFloer.StripBorder d)
    (hf : f.IsFraming (rectangleFramedMap hh K₁ B₁ 0)
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set _) (⊤ : Submodule ℝ (RectangleE d h))
      (pointForms d 4 (isSpaced_pair hh)))
    (hg : g.IsFraming (D₂ 0) (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d)
      (HeegaardFloer.stripForms d)) :
    ∃ (ℓ : Fin f.n → RectangleW d hh →L[ℝ] ℝ)
      (ℓ' : Fin g.n → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ] ℝ),
      (∀ i, ∀ u : (⊤ : Submodule ℝ (RectangleW d hh)), f.Q u i =
        ℓ i ((pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top).emb u)) ∧
      (∀ i, ∀ u : sectionSubmodule d, g.Q u i =
        ℓ' i ((spacedStripRealisation two_lt_four four_ne_top).emb u)) ∧
      ∀ δ > 0, ∀ᶠ k : {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T} in
        comap Subtype.val atTop, ∃ Ψ QG ℓG Ψ' QG' ℓG',
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2).IsBorderBlock
            (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) f.ψ ℓ Ψ QG ℓG δ ∧
          (endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2).swap.IsBorderBlock
            (spacedStripRealisation two_lt_four four_ne_top)
            (banachRealisation (RectangleW d hh) (RectangleE d h)) g.ψ ℓ' Ψ' QG' ℓG' δ ∧
          sgn (scaledTerm ({0, h} : Finset ℝ) (K k) (B k) 0)
              (Border.append (⟨f.m, f.n, Ψ, QG, f.M⟩ : RectangleBorder d hh)
                ⟨g.m, g.n, Ψ', QG', g.M⟩) *
            pieceValue (sgn₁ (scaledTerm ({0, h} : Finset ℝ) K₁ B₁ 0)) (o₂ 0) f g = κ := by
  obtain ⟨hg₀, hsg⟩ := hs₂ g hg
  obtain ⟨ℓf, ℓg, hℓf, hℓg, H⟩ := exists_blocks_start hK₁ hS hL₀ hv hK hpatch hf hg₀
  refine ⟨ℓf, ℓg, fun i u => hℓf i u, hℓg, fun δ hδ => ?_⟩
  refine (tendsto_comap.eventually (H δ hδ)).mono fun k hk => ?_
  obtain ⟨Ψ, QG, ℓG, Ψ', QG', ℓG', b₁, b₂, hz⟩ := hk k.2.1 k.2.2
  exact ⟨Ψ, QG, ℓG, Ψ', QG', ℓG', b₁, b₂, by rwa [pieceValue, hsg, ← pieceValue]⟩

/-- **The sign of fine blocks at an infinite end.**  Fine blocks of the column of the first piece
and of the equation of the second frame a long glued framed strip, with minus the product of `κ`
and the signs of the two pieces. -/
theorem exists_rectangleFramedSign_blocks
    {sgn sgn₁ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ}
    {D₂ : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {o₂ : ℝ → HeegaardFloer.StripBorder d → ℤ}
    {κ : ℤ} {ψ : RectangleE d h} {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hφ : IsGenericEnds φ) (hs : IsRectangleModelSign hh φ sgn)
    (hφ₁ : IsGenericEnds φ₁) (hs₁ : IsRectangleModelSign hh φ₁ sgn₁)
    (hK₁ : IsFramedStrip ({0, h} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds h φ₁))
    (hK₂ : (∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip, ‖K₂ (τ, x)‖ ≤ M) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => K₂ (τ, x)) (interior strip)) ∧
      ContinuousOn B₂ (interior strip))
    (hL₂ : ∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (fun x => K₂ (τ, x)) B₂ (L₂ τ))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises (D₂ τ)
      (L₂ τ) ∧ IsFredholm (L₂ τ))
    (hc₂ : ContinuousOn L₂ (Icc 0 1))
    (ho₂ : IsPathSign (sectionSubmodule d) (targetSubmodule d) (HeegaardFloer.stripForms d) D₂ o₂)
    (hS : IsPotential φm φp B₂) (hL₀ : L₂ 0 = spacedStripMap B₂)
    (hs₂ : ∀ g : HeegaardFloer.StripBorder d, g.IsFraming (D₂ 0)
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d)
      (HeegaardFloer.stripForms d) → IsModelFraming g B₂ ∧ o₂ 0 g = s B₂ g)
    (hv : IsVertexSign σ hh φ₁ φ φm φp s sgn₁ sgn κ)
    (hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h} : Finset ℝ) (K T) (B T) (φ 3) (φ 0) (cornerEnds h φ) ∧
        IsEndGlued σ T e (K T) K₁ K₂ (B T) B₁ B₂)
    (hf₁ : IsRectangleFraming ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩
      (rectangleFramedMap hh K₁ B₁ 1))
    (hp₀ : p₀ ∈ strip)
    (hf₂ : Border.IsFraming (⟨0, 1, Fin.elim0, fun u _ => ℓ (u p₀), 0⟩ :
        HeegaardFloer.StripBorder d) (D₂ 1) (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
      (targetSubmodule d) (HeegaardFloer.stripForms d)) :
    ∃ η > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T)
      (D : ℝ × RectangleW d hh →L[ℝ] RectangleE d h) (γ : RectangleW d hh →L[ℝ] ℝ),
      D.comp (ContinuousLinearMap.inr ℝ ℝ (RectangleW d hh)) =
        rectangleFramedMap hh (K T) (B T) 1 →
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
        (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
        (banachRealisation (RectangleW d hh) (RectangleE d h)) (fun _ : Fin 1 => ψ) Fin.elim0
        (fun _ => D (1, 0)) (fun _ => Fin.elim0) Fin.elim0 η →
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock
        (spacedStripRealisation two_lt_four four_ne_top)
        (banachRealisation (RectangleW d hh) (RectangleE d h)) Fin.elim0
        (fun _ : Fin 1 => ℓ.comp (pointEval two_lt_four four_ne_top p₀)) Fin.elim0
        (fun w _ => γ w) (fun _ => γ) η →
      IsRectangleFraming (coordinateBorder D 0 γ) (rectangleFramedMap hh (K T) (B T) 1) ∧
      rectangleFramedSign hh sgn (K T) (B T) (coordinateBorder D 0 γ) =
        -(κ * (rectangleFramedSign hh sgn₁ K₁ B₁ ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ *
          o₂ 1 ⟨0, 1, Fin.elim0, fun u _ => ℓ (u p₀), 0⟩)) := by
  classical
  have hC := isSpaced_pair hh
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have : CompleteSpace (PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4) :=
    completeSpace_puncturedSections hp hp'
  have : CompleteSpace (PuncturedSections d (isSpaced_pair hh) (4 : ℝ≥0∞)) :=
    completeSpace_puncturedSections hp hp'
  have : CompleteSpace (Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))) := inferInstance
  have : CompleteSpace (RectangleE d h) := inferInstance
  let R₁ := pointRealisation d (isSpaced_pair hh) hp hp'
  let R₂ := spacedStripRealisation (d := d) hp hp'
  let ι := {T : ℝ // 4 ≤ T ∧ IsFarBelow ({0, h} : Finset ℝ) T}
  let l : Filter ι := comap Subtype.val atTop
  let P : ι → ℝ → Patching (RectangleW d hh)
      (PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4) (RectangleW d hh)
      (RectangleE d h) (Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ))) (RectangleE d h) :=
    fun k _ => endPatching d 4 σ (isSpaced_pair hh) le_rfl k.2.1 k.2.2
  have hlim : Tendsto (fun k : ι => k.1) l atTop := tendsto_comap
  obtain ⟨hB, hB'⟩ : HasBlocks P l R₁ (fun _ => banachRealisation _ _) ∧
      HasBlocks (fun k τ => (P k τ).swap) l R₂ (fun _ => banachRealisation _ _) :=
    hasBlocks_endPatching σ hh
  obtain ⟨o₁, ho₁, ho₁0, ho₁1⟩ := exists_isPathSign_rectangleFramedMap hφ₁ hK₁ hs₁
  obtain ⟨o, ho⟩ :=
    exists_pathSigns (hh := hh) (K := fun k : ι => K k) (B := fun k : ι => B k) hφ hs
  have hr₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      R₁.Realises ⇑(rectangleFramedMap hh K₁ B₁ τ) (rectangleFramedMap hh K₁ B₁ τ) ∧
        IsFredholm (rectangleFramedMap hh K₁ B₁ τ) := fun τ hτ =>
    ⟨pointRealisation_realises hp hp' _, (isFredholm_index_rectangleFramedMap hK₁ hφ₁ hh hτ).1⟩
  have hc₁ := continuousOn_rectangleFramedMap (hh := hh) hK₁
  have ho₁' : IsPathSign ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh))
      (fun τ => ⇑(rectangleFramedMap hh K₁ B₁ τ)) o₁ :=
    ho₁.mono_forms (banachRealisation _ _)
      (fun τ hτ => ⟨banachRealisation_realises _, (hr₁ τ hτ).2⟩) hc₁ (pointForms_subset hp hp')
  obtain ⟨c, hc, hpatch⟩ := exists_isPatched_framedEnd (hh := hh) hK₁ hK₂ hL₂ hK
  have hP : ∀ ε > 0, ∀ᶠ k in l, ∀ τ ∈ Icc (0 : ℝ) 1,
      (P k τ).IsPatched (rectangleFramedMap hh (K k.1) (B k.1) τ)
        (rectangleFramedMap hh K₁ B₁ τ) (L₂ τ) c ε := fun ε hε =>
    (hlim.eventually (hpatch ε hε)).mono fun k hk => hk le_rfl k.2.1 k.2.2
  let f₁ : RectangleBorder d hh := ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩
  let f₂ : HeegaardFloer.StripBorder d := ⟨0, 1, Fin.elim0, fun u _ => ℓ (u p₀), 0⟩
  obtain ⟨η, hη, hsign⟩ := exists_sign_coordinateBorder (W := RectangleW d hh)
    (E := RectangleE d h) (P := P) (l := l) (R₁ := R₁) (R₂ := R₂)
    (L := fun k : ι => rectangleFramedMap hh (K k.1) (B k.1)) (o := o) (o₁ := o₁) (o₂ := o₂)
    (s₀ := fun k : ι => sgn (scaledTerm ({0, h} : Finset ℝ) (K k.1) (B k.1) 0))
    (s₁ := fun k : ι => rectangleFramedSign hh sgn (K k.1) (B k.1))
    (t₀ := sgn₁ (scaledTerm ({0, h} : Finset ℝ) K₁ B₁ 0)) (z₀ := κ)
    (ψ := fun _ => ψ) (Q := fun _ => Fin.elim0) (M := 0) (ψ' := Fin.elim0)
    (Q' := fun u _ => ℓ (u p₀)) (M' := 0) (ℓ' := fun _ => ℓ.comp (pointEval hp hp' p₀))
    (show (0 : ℝ) ≤ c by linarith) hr₁ hc₁ hR₂ hc₂
    ((hlim.eventually (hK 1 one_pos)).mono fun k hk => ⟨fun τ hτ =>
      (isFredholm_index_rectangleFramedMap hk.1 hφ hh hτ).1,
      continuousOn_rectangleFramedMap (hh := hh) hk.1, ho k hk.1⟩)
    hP zero_mem_pointForms ⟨p₀, 0, hp₀, rfl⟩ ho₁' ho₂
    (fun g hg => ho₁0 g (isFraming_mono hg (pointForms_subset hp hp'))) hB hB'
    (exists_start_value hK₁ hS hL₀ hs₂ hv hK hpatch)
    ⟨hf₁.1, fun i => i.elim0, hf₁.2.2⟩ hf₂
    fun i u => congrArg ℓ (rep_spacedStrip_emb hp hp' u hp₀).symm
  refine ⟨η, hη, ?_⟩
  rw [← ho₁1 f₁ hf₁]
  exact (eventually_comap.1 hsign).mono fun T hT' hT hF => hT' ⟨T, hT, hF⟩ rfl

/-- **The sign at an infinite end.**  Where `κ` is the sign of the gluing for
the potentials at the start, the border of a long glued framed strip by a column near that of the
first piece and by the equation of the second at the moved point frames, and its sign is minus the
product of `κ` and the signs of the two pieces. -/
theorem exists_rectangleFramedSign_coordinateBorder
    {sgn sgn₁ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → HeegaardFloer.StripBorder d → ℤ}
    {D₂ : ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {o₂ : ℝ → HeegaardFloer.StripBorder d → ℤ}
    {κ : ℤ} {ψ : RectangleE d h} {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hφ : IsGenericEnds φ) (hs : IsRectangleModelSign hh φ sgn)
    (hφ₁ : IsGenericEnds φ₁) (hs₁ : IsRectangleModelSign hh φ₁ sgn₁)
    (hK₁ : IsFramedStrip ({0, h} : Finset ℝ) K₁ B₁ (φ₁ 3) (φ₁ 0) (cornerEnds h φ₁))
    (hK₂ : (∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ interior strip, ‖K₂ (τ, x)‖ ≤ M) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => K₂ (τ, x)) (interior strip)) ∧
      ContinuousOn B₂ (interior strip))
    (hL₂ : ∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (fun x => K₂ (τ, x)) B₂ (L₂ τ))
    (hR₂ : ∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises (D₂ τ)
      (L₂ τ) ∧ IsFredholm (L₂ τ))
    (hc₂ : ContinuousOn L₂ (Icc 0 1))
    (ho₂ : IsPathSign (sectionSubmodule d) (targetSubmodule d) (HeegaardFloer.stripForms d) D₂ o₂)
    (hS : IsPotential φm φp B₂) (hL₀ : L₂ 0 = spacedStripMap B₂)
    (hs₂ : ∀ g : HeegaardFloer.StripBorder d, g.IsFraming (D₂ 0)
      (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d)
      (HeegaardFloer.stripForms d) → IsModelFraming g B₂ ∧ o₂ 0 g = s B₂ g)
    (hv : IsVertexSign σ hh φ₁ φ φm φp s sgn₁ sgn κ)
    (hK : ∀ e > 0, ∀ᶠ T in atTop,
      IsFramedStrip ({0, h} : Finset ℝ) (K T) (B T) (φ 3) (φ 0) (cornerEnds h φ) ∧
        IsEndGlued σ T e (K T) K₁ K₂ (B T) B₁ B₂)
    (hf₁ : IsRectangleFraming ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩
      (rectangleFramedMap hh K₁ B₁ 1))
    (hp₀ : p₀ ∈ strip)
    (hf₂ : Border.IsFraming (⟨0, 1, Fin.elim0, fun u _ => ℓ (u p₀), 0⟩ :
        HeegaardFloer.StripBorder d) (D₂ 1) (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ))
      (targetSubmodule d) (HeegaardFloer.stripForms d)) :
    ∃ η > 0, ∀ᶠ T in atTop, ∀ (hU : T ≤ T) (hT : 4 ≤ T)
      (hF : IsFarBelow ({0, h} : Finset ℝ) T) (D : ℝ × RectangleW d hh →L[ℝ] RectangleE d h),
      D.comp (ContinuousLinearMap.inr ℝ ℝ (RectangleW d hh)) =
        rectangleFramedMap hh (K T) (B T) 1 →
      ‖D (1, 0) - (endPatching d 4 σ (isSpaced_pair hh) hU hT hF).cutE ψ‖ ≤ η →
      IsRectangleFraming (coordinateBorder D 0
          (ℓ.comp (rectangleEval hh (p₀ + (0, sideShift σ T)))))
        (rectangleFramedMap hh (K T) (B T) 1) ∧
      rectangleFramedSign hh sgn (K T) (B T) (coordinateBorder D 0
          (ℓ.comp (rectangleEval hh (p₀ + (0, sideShift σ T))))) =
        -(κ * (rectangleFramedSign hh sgn₁ K₁ B₁ ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ *
          o₂ 1 ⟨0, 1, Fin.elim0, fun u _ => ℓ (u p₀), 0⟩)) := by
  obtain ⟨η, hη, hsign⟩ := exists_rectangleFramedSign_blocks hφ hs hφ₁ hs₁ hK₁ hK₂ hL₂ hR₂ hc₂ ho₂
    hS hL₀ hs₂ hv hK hf₁ hp₀ hf₂
  obtain ⟨a, ha, A, hblk⟩ :=
    exists_isBorderBlock_column (hC := isSpaced_pair hh) two_lt_four four_ne_top ψ hη
  obtain ⟨A', hblk'⟩ :=
    exists_isBorderBlock_eval (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (spacedStripRealisation two_lt_four four_ne_top) hp₀ ℓ hη
  refine ⟨a, ha, ?_⟩
  filter_upwards [hsign, eventually_ge_atTop A, eventually_ge_atTop A']
    with T hT' hA hA' hU hT hF D hD hcol
  refine hT' hT hF D _ hD (hblk σ T hA hU hT hF (D (1, 0)) hcol) ?_
  exact hblk' σ T hA' hU hT hF

end FloerTheory.RectangleSigns

end
