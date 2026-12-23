/-
Blocks of moving pieces in one whole.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.PatchedValue

/-!
# Blocks of moving pieces

When the first piece, its border and the blocks of both borders move continuously, with one bound
on the inverses of the bordered pieces and small errors, the blocks frame the whole all the time,
so its orientation is the same at both ends.  No reference is made to orientations of the pieces,
so the first piece may be one that is itself glued at a moving place.

## Main results

* `FloerTheory.RectangleSigns.isBlock_of_norm_sub_le`: blocks may be changed a little.
* `FloerTheory.RectangleSigns.sign_eq_of_moving_blocks`: the orientation at both ends.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (Patching)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E}

/-- **A block near a block is one.** -/
theorem isBlock_of_norm_sub_le {m n : ℕ} {e : Fin m → Y} {ℓ : Fin n → X →L[ℝ] ℝ}
    {eG eG' : Fin m → E} {ℓG : Fin n → W →L[ℝ] ℝ} {δ δ' c : ℝ} (hc : 1 ≤ c)
    (hres : ‖P.resE‖ ≤ c ∧ ‖P.resE'‖ ≤ c) (h : P.IsBlock e ℓ eG ℓG δ)
    (he : ∀ j, ‖eG' j - eG j‖ ≤ δ') : P.IsBlock e ℓ eG' ℓG (δ + c * δ') where
  vec_cut j := by
    rw [← sub_add_sub_cancel (eG' j) (eG j)]
    have := (norm_nonneg _).trans (he j)
    exact (norm_add_le _ _).trans (by nlinarith [h.vec_cut j, he j])
  vec_res j := by
    rw [show P.resE (eG' j) - e j = (P.resE (eG j) - e j) + P.resE (eG' j - eG j) by
      rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (h.vec_res j)
      ((P.resE.le_of_opNorm_le hres.1 _).trans (mul_le_mul_of_nonneg_left (he j) (by linarith))))
  vec_other j := by
    rw [show P.resE' (eG' j) = P.resE' (eG j) + P.resE' (eG' j - eG j) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (h.vec_other j)
      ((P.resE'.le_of_opNorm_le hres.2 _).trans (mul_le_mul_of_nonneg_left (he j) (by linarith))))
  form_cut := h.form_cut
  form_other := h.form_other
  form_res := h.form_res

/-- **The orientation at both ends of moving blocks.** -/
theorem sign_eq_of_moving_blocks [CompleteSpace W] [CompleteSpace E] {L : ℝ → W →L[ℝ] E}
    {o : ℝ → Border W E → ℤ}
    (ho : IsPathSign (⊤ : Submodule ℝ W) ⊤ (boundedForms W) (fun τ => ⇑(L τ)) o)
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1))
    {L₁ : ℝ → X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η δ M₀ : ℝ}
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, P.IsPatched (L τ) (L₁ τ) L₂ c η) {m n m' n' : ℕ}
    {e : ℝ → Fin m → Y} {ℓ : ℝ → Fin n → X →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {e' : Fin m' → Y'} {ℓ' : Fin n' → X' →L[ℝ] ℝ} {M' : Matrix (Fin n') (Fin m') ℝ}
    {eG : ℝ → Fin m → E} {ℓG : ℝ → Fin n → W →L[ℝ] ℝ} {eG' : ℝ → Fin m' → E}
    {ℓG' : ℝ → Fin n' → W →L[ℝ] ℝ}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, P.IsBlock (e τ) (ℓ τ) (eG τ) (ℓG τ) δ)
    (hb' : ∀ τ ∈ Icc (0 : ℝ) 1, P.swap.IsBlock e' ℓ' (eG' τ) (ℓG' τ) δ)
    (ha : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ a : (X × (Fin m → ℝ)) ≃L[ℝ] Y × (Fin n → ℝ),
      (∀ x, a x = bordered (L₁ τ) (e τ) (ℓ τ) M x) ∧ ‖a.symm.toContinuousLinearMap‖ ≤ M₀)
    (ha' : ∃ a : (X' × (Fin m' → ℝ)) ≃L[ℝ] Y' × (Fin n' → ℝ),
      (∀ x, a x = bordered L₂ e' ℓ' M' x) ∧ ‖a.symm.toContinuousLinearMap‖ ≤ M₀)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : 2 * c * M₀ * (η + (m + m') * δ) ≤ 1 / 2)
    (he : ContinuousOn eG (Icc 0 1)) (hℓ : ContinuousOn ℓG (Icc 0 1))
    (he' : ContinuousOn eG' (Icc 0 1)) (hℓ' : ContinuousOn ℓG' (Icc 0 1)) :
    o 1 (Border.append (⟨m, n, eG 1, fun w i => ℓG 1 i w, M⟩ : Border W E)
        ⟨m', n', eG' 1, fun w i => ℓG' 1 i w, M'⟩) =
      o 0 (Border.append (⟨m, n, eG 0, fun w i => ℓG 0 i w, M⟩ : Border W E)
        ⟨m', n', eG' 0, fun w i => ℓG' 0 i w, M'⟩) := by
  let G : ℝ → Border W E := fun τ =>
    Border.append (⟨m, n, eG τ, fun w i => ℓG τ i w, M⟩ : Border W E)
      ⟨m', n', eG' τ, fun w i => ℓG' τ i w, M'⟩
  have hfr : ∀ τ ∈ Icc (0 : ℝ) 1, (G τ).IsFraming (L τ) ⊤ ⊤ (boundedForms W) := fun τ hτ => by
    obtain ⟨a, haa, han⟩ := ha τ hτ
    obtain ⟨a', haa', han'⟩ := ha'
    exact Patching.isFraming_append (banachRealisation W E) (banachRealisation_realises (L τ))
      (hF τ hτ) (hP τ hτ) ⟨m, n, eG τ, fun w i => ℓG τ i w, M⟩
      ⟨m', n', eG' τ, fun w i => ℓG' τ i w, M'⟩ (fun _ => trivial) (fun _ => trivial)
      (fun i => ⟨ℓG τ i, rfl⟩) (fun i => ⟨ℓG' τ i, rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)
      (hb τ hτ) (hb' τ hτ) a a' haa haa' han han' hη hδ hsmall
  have hG : TransportSign (fun t => ⇑(L t)) ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E)
      (boundedForms W) (G 0) (G 1) 1 := by
    refine (banachRealisation W E).transportSign_of_varying
      (Dt := fun t => ⇑(L t)) (Lt := L) (ψ := fun t => Fin.append (eG t) (eG' t))
      (Q := fun t w => Fin.append (fun i => ℓG t i w) fun i => ℓG' t i w)
      (M := fun _ => (G 0).M) (eψ := fun t => Fin.append (eG t) (eG' t))
      (ℓ := fun t => Fin.append (ℓG t) (ℓG' t))
      (fun t _ => banachRealisation_realises (L t)) hF hc (fun t ht => hfr t ht)
      (fun t _ j _ => rfl) (continuousOn_pi.2 fun j => ?_) (fun t _ i u => ?_)
      (continuousOn_pi.2 fun i => ?_) continuousOn_const
    · induction j using Fin.addCases with
      | left j => simpa using continuousOn_pi.1 he j
      | right j => simpa using continuousOn_pi.1 he' j
    · induction i using Fin.addCases <;> simp [banachRealisation]
    · induction i using Fin.addCases with
      | left i => simpa using continuousOn_pi.1 hℓ i
      | right i => simpa using continuousOn_pi.1 hℓ' i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have := ho.transport 0 h0 1 h1 (G 0) (G 1) 1 (hfr 0 h0) (hfr 1 h1)
    (by simpa using hG)
  rwa [one_mul] at this

end FloerTheory.RectangleSigns

end
