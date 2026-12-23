/-
An orientation at the start of a path of operators extends along the path.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PatchedValue

/-!
# Orientations along a path

Along a path of realised Fredholm operators an orientation at the start extends to an orientation
along the path, by transport.  For a framed strip over a rectangle the orientation of the
potentials extends along the scaling, and at the end it is the sign of the framed strip.

## Main results

* `FloerTheory.RectangleSigns.exists_isPathSign`: the extension.
* `FloerTheory.RectangleSigns.exists_isPathSign_rectangleFramedMap`: that of a framed strip.
-/

open Set Filter Topology SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

section Path

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}

/-- **An orientation at the start extends along the path.**  It is compatible with transport
between any two times, and on the framings at the start it is the given one. -/
theorem exists_isPathSign (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1))
    {o₀ : Border U T → ℤ} (h₁ : ∀ f, f.IsFraming (D 0) U0 T0 Q0 → o₀ f = 1 ∨ o₀ f = -1)
    (h₂ : ∀ f g, f.IsFraming (D 0) U0 T0 Q0 → g.IsFraming (D 0) U0 T0 Q0 →
      o₀ g = o₀ f * relSign (D 0) (U0 : Set U) T0 Q0 f g) :
    ∃ o, IsPathSign U0 T0 Q0 D o ∧ ∀ f, f.IsFraming (D 0) U0 T0 Q0 → o 0 f = o₀ f := by
  classical
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨g, hg⟩ := R.exists_framing (hR 0 m0) (hL 0 m0)
  have hlin : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D τ u := fun τ hτ =>
    (hR τ hτ).isLinearMap
  have hseg : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      MapsTo (fun t : ℝ => t * τ) (Icc 0 1) (Icc 0 1) := fun hτ t ht =>
    ⟨mul_nonneg ht.1 hτ.1, mul_le_one₀ ht.2 hτ.1 hτ.2⟩
  have hsc : ∀ τ : ℝ, ContinuousOn (fun t : ℝ => t * τ) (Icc 0 1) := fun τ =>
    (continuous_id.mul continuous_const).continuousOn
  have hex : ∀ τ f, τ ∈ Icc (0 : ℝ) 1 →
      ∃ σ, TransportSign (fun t => D (t * τ)) (U0 : Set U) T0 Q0 g f σ := fun τ f hτ =>
    R.exists_transportSign (fun t ht => hR _ (hseg hτ ht)) (fun t ht => hL _ (hseg hτ ht))
      (hc.comp (hsc τ) (hseg hτ)) g f
  let o : ℝ → Border U T → ℤ := fun τ f =>
    if h : τ ∈ Icc (0 : ℝ) 1 then (hex τ f h).choose * o₀ g else 0
  have ho : ∀ {τ f}, τ ∈ Icc (0 : ℝ) 1 → ∃ σ, o τ f = σ * o₀ g ∧
      TransportSign (fun t => D (t * τ)) (U0 : Set U) T0 Q0 g f σ := fun {τ f} hτ =>
    ⟨_, by simp only [o, dif_pos hτ], (hex τ f hτ).choose_spec⟩
  have htr : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ (f f' : Border U T) (σ : ℤ),
      f.IsFraming (D a) U0 T0 Q0 → f'.IsFraming (D b) U0 T0 Q0 →
      TransportSign (fun t => D (a + t * (b - a))) (U0 : Set U) T0 Q0 f f' σ →
      o b f' = σ * o a f := by
    intro a ha b hb f f' σ hf hf' hσ
    obtain ⟨σa, ea, hσa⟩ := ho (f := f) ha
    obtain ⟨σb, eb, hσb⟩ := ho (f := f') hb
    have hcomp := TransportSign.trans (U0 := U0) (T0 := T0) (D := fun t => D (t * a))
      (D' := fun t => D (a + t * (b - a))) (by simpa using hlin a ha) (by simp) (f1 := f)
      (by simpa using hf) hσa hσ
    let γ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then 2 * t * a else a + (2 * t - 1) * (b - a)
    have hcont : Continuous γ :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => by
        subst ht
        ring
    have hmem : MapsTo γ (Icc 0 1) (Icc 0 1) := fun t ht => by
      simp only [γ]
      split_ifs with h
      · exact hseg ha ⟨by linarith [ht.1], by linarith⟩
      · have h0 : 0 ≤ 2 * t - 1 := by linarith
        have h1 : 2 * t - 1 ≤ 1 := by linarith [ht.2]
        exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
    have key := R.transportSign_eq_of_convex (convex_Icc (0 : ℝ) 1) (D := D) (L := L) hR hL hc
      (γ₀ := γ) (γ₁ := fun t => t * b) hcont.continuousOn (hsc b) hmem (hseg hb)
      (by simp [γ]) (by norm_num [γ]) (f0 := g) (f1 := f') (by simpa [γ] using hg)
      (by norm_num [γ]; exact hf') (transportSign_congr (fun t _ u _ => by
        simp only [γ]; split <;> rfl) hcomp) hσb
    rw [eb, ea, ← key]
    ring
  have hmul : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ f f' : Border U T, f.IsFraming (D τ) U0 T0 Q0 →
      f'.IsFraming (D τ) U0 T0 Q0 →
      o τ f' = o τ f * relSign (D τ) (U0 : Set U) T0 Q0 f f' := fun τ hτ f f' hf hf' => by
    rw [mul_comm]
    refine htr τ hτ τ hτ f f' _ hf hf' ?_
    simp only [sub_self, mul_zero, add_zero]
    exact FarFloer.Taubes.transportSign_const (hlin τ hτ) hf'
  have hz : o 0 g = o₀ g := by
    obtain ⟨σ, e, hσ⟩ := ho (f := g) m0
    have h : TransportSign (fun t => D (t * 0)) (U0 : Set U) T0 Q0 g g 1 := by
      simp only [mul_zero]
      rw [← relSign_self hg U0.zero_mem T0.zero_mem (hlin 0 m0).map_zero]
      exact FarFloer.Taubes.transportSign_const (hlin 0 m0) hg
    rw [e, R.transportSign_eq_of_convex (convex_Icc (0 : ℝ) 1) (D := D) (L := L) hR hL hc
      (γ₀ := fun t => t * 0) (γ₁ := fun t => t * 0) (hsc 0) (hsc 0) (hseg m0) (hseg m0) rfl rfl
      (f0 := g) (f1 := g) (by simpa using hg) (by simpa using hg) hσ h, one_mul]
  refine ⟨o, ⟨fun τ hτ f hf => ?_, hmul, htr⟩, fun f hf => ?_⟩
  · obtain ⟨σ, e, hσ⟩ := ho (f := f) hτ
    rcases Int.isUnit_iff.1 (TransportSign.isUnit (fun t ht => hlin _ (hseg hτ ht)) hσ
      (by simpa using hg) (by simpa using hf)) with hs | hs <;>
      rcases h₁ g hg with h | h <;> simp [e, hs, h]
  · rw [hmul 0 m0 g f hg hf, hz, ← h₂ g f hg hf]

end Path

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
  {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operators along the scaling of a framed strip are lead maps of the scaled fields. -/
theorem isLeadMap_rectangleFramedMap
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    FarFloer.Signs.IsLeadMap (fun x => K (τ, x)) (scaledTerm ({0, h} : Finset ℝ) K B τ)
      (rectangleFramedMap hh K B τ) := fun η =>
  coeFn_rectangleFieldMap (isPuncturedTerm_scaled hK hh hτ).1 (isPuncturedTerm_scaled hK hh hτ).2 η

/-- **The orientation along the scaling of a framed strip.**  It is that of the potential at the
parameter zero and the sign of the framed strip at the parameter one. -/
theorem exists_isPathSign_rectangleFramedMap (hφ : IsGenericEnds φ)
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
    (hs : IsRectangleModelSign hh φ sgn) :
    ∃ o, IsPathSign ⊤ ⊤ (boundedForms (RectangleW d hh))
        (fun τ => ⇑(rectangleFramedMap hh K B τ)) o ∧
      (∀ f, IsRectangleFraming f (rectangleFramedMap hh K B 0) →
        o 0 f = sgn (scaledTerm ({0, h} : Finset ℝ) K B 0) f) ∧
      ∀ f, IsRectangleFraming f (rectangleFramedMap hh K B 1) →
        o 1 f = rectangleFramedSign hh sgn K B f := by
  have hB := isRectanglePotential_scaledTerm hK hh
  have h0 := rectangleFramedMap_zero (hh := hh) hK
  obtain ⟨o, ho, ho₀⟩ := exists_isPathSign (R := banachRealisation _ _)
    (D := fun τ => ⇑(rectangleFramedMap hh K B τ)) (fun _ _ => banachRealisation_realises _)
    (fun τ hτ => (isFredholm_index_rectangleFramedMap hK hφ hh hτ).1)
    (continuousOn_rectangleFramedMap hK hh)
    (o₀ := sgn (scaledTerm ({0, h} : Finset ℝ) K B 0))
    (fun f hf => hs.eq_one_or _ f hB (by rw [← h0]; exact hf))
    fun f g hf hg => by
      rw [hs.mul_relSign _ f g hB (by rw [← h0]; exact hf) (by rw [← h0]; exact hg), h0]
  refine ⟨o, ho, ho₀, fun f hf => ?_⟩
  obtain ⟨g, σ, hg, hσ, e⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  have key := ho.transport 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) g f σ hg
    hf (transportSign_congr (fun t _ u _ => by simp) hσ)
  rw [key, ho₀ g hg, e]

end FloerTheory.RectangleSigns

end
