/-
Kähler fields on `ℂ^d` and Kähler forms.
-/
import Canon.Lemmas.Links3.Proofs.Complex.GluedKahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerField

/-!
# Kähler fields

The proof of the Hodge–Riemann relations has a Kähler form on `ℂ^d` as a field of forms that are
given by their coefficients at the sets of real coordinates.  These fields are the Kähler forms on
`ℂ^d`.

## Main results

* `Published3.Links.KahlerField.isKahlerField_iff`: a field of degree two is a Kähler field exactly
  when its alternating forms are a Kähler form.
* `Published3.Links.KahlerField.existsUnique_isKahlerField`: every Kähler form comes from one field.
-/

open scoped Manifold ContDiff

namespace Published3.Links.KahlerField

open HodgeRiemann HodgeRiemann.Form CoordinateForms GluedAtlas

variable {d : ℕ}

/-- A form of degree `k` is determined by its alternating form of degree `k`. -/
theorem eq_of_alternating_eq {k : ℕ} {f g : Form d} (hf : f ∈ gr d k) (hg : g ∈ gr d k)
    (h : alternating k f = alternating k g) : f = g := by
  refine Form.ext fun s => ?_
  by_cases hs : s.card = k
  · subst hs
    rw [← alternating_apply_card f s, ← alternating_apply_card g s, h]
  · rw [hf s hs, hg s hs]

/-- A field of forms of degree `k` is smooth when its alternating forms of degree `k` are. -/
theorem contDiff_of_alternating {k : ℕ} {w : (Fin d → ℂ) → Form d} (hw : ∀ z, w z ∈ gr d k)
    (h : ContDiff ℝ ∞ fun z => alternating k (w z)) : ContDiff ℝ ∞ w := by
  refine contDiff_pi.2 fun s => ?_
  by_cases hs : s.card = k
  · subst hs
    simp_rw [← alternating_apply_card]
    exact (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ _).contDiff.comp h
  · simp_rw [fun z => hw z s hs]
    exact contDiff_const

/-- **Kähler fields are Kähler forms.**  A field of forms of degree two on `ℂ^d` is a Kähler field
in the sense of the proofs exactly when its alternating forms are a Kähler form on `ℂ^d`. -/
theorem isKahlerField_iff {w : (Fin d → ℂ) → Form d} (hw : ∀ z, w z ∈ gr d 2) :
    IsKahlerField w ↔ IsKahlerForm (X := Fin d → ℂ) fun z => alternating 2 (w z) := by
  have hD (h : ContDiff ℝ ∞ w) (z : Fin d → ℂ) : alternating 3 (extD w z) =
      Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) (fun z => alternating 2 (w z)) z :=
    alternating_extD (fun _ : Unit => w) () z (h.differentiable (by simp) z) 2
  constructor
  · intro h
    refine ⟨(Manifold.isSmoothForm_self_iff _).2
      ((alternating 2).toContinuousLinearMap.contDiff.comp h.contDiff), funext fun z => ?_,
      fun z u v => ?_, fun z v hv => ?_⟩
    · rw [← hD h.contDiff, h.closed, map_zero]
      rfl
    · have h1 := alternating_J (w z) ![u, v]
      rw [h.invariant] at h1
      refine Eq.trans (congrArg _ (funext fun i => ?_)) h1.symm
      fin_cases i <;> rfl
    · exact (h.positive z v hv).trans_eq (top_pullback_line _ v)
  · intro h
    have hs := contDiff_of_alternating hw ((Manifold.isSmoothForm_self_iff _).1 h.isSmoothForm)
    refine ⟨hs, hw, fun z => ?_, fun z => ?_, fun z v hv => ?_⟩
    · refine eq_of_alternating_eq (extD_mem_gr hw) (zero_mem _) ((hD hs z).trans ?_)
      rw [h.closed, map_zero]
      rfl
    · refine eq_of_alternating_eq (pullback_mem_gr _ (hw z)) (hw z)
        (ContinuousAlternatingMap.ext fun v => (alternating_J _ v).trans ?_)
      have h1 := h.invariant z (v 0) (v 1)
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (h1.trans (congrArg _ (funext fun i => ?_)))
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
    · rw [top_pullback_line]
      exact h.positive z v hv

/-- Every Kähler form on `ℂ^d` is given by exactly one Kähler field. -/
theorem existsUnique_isKahlerField {η : (z : Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm (X := Fin d → ℂ) η) :
    ∃! w : (Fin d → ℂ) → Form d, IsKahlerField w ∧ ∀ z, alternating 2 (w z) = η z := by
  obtain ⟨e, he⟩ := exists_alternating_equiv d
  let w (z : Fin d → ℂ) : Form d := e.symm (Pi.single 2 (η z))
  have h2 (z : Fin d → ℂ) : alternating 2 (w z) = η z := by
    rw [← he, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  have hw (z : Fin d → ℂ) : w z ∈ gr d 2 := fun s hs =>
    (alternating_apply_card (w z) s).symm.trans <| by
      rw [← he, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hs]
      rfl
  refine ⟨w, ⟨(isKahlerField_iff hw).2 ?_, h2⟩, fun w' h => funext fun z => ?_⟩
  · rwa [show (fun z => alternating 2 (w z)) = η from funext h2]
  · exact eq_of_alternating_eq (h.1.mem_gr z) (hw z) ((h.2 z).trans (h2 z).symm)

end Published3.Links.KahlerField
