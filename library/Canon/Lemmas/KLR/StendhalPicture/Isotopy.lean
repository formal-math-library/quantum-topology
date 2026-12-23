/-
Isotopy of drawn Stendhal diagrams is an equivalence relation.
-/
import Canon.Lemmas.KLR.StendhalPicture.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Isotopies of drawn Stendhal diagrams

Isotopies of the strip are run backwards and one after the other, so isotopy of the drawn diagrams
is an equivalence relation.

## Main results

* `KLR.StendhalPicture.Isotopic.refl`, `Isotopic.symm`, `Isotopic.trans`.
-/

universe u

open Set

namespace KLR.StendhalPicture

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {P P' P'' : StendhalPicture lam ν} {φ ψ : Strip ≃ₜ Strip}

variable (P) in
theorem IsImage.refl : IsImage (.refl Strip) P P :=
  ⟨rfl, fun _ => image_id _, fun _ => image_id _⟩

theorem IsImage.trans (h : IsImage φ P P') (h' : IsImage ψ P' P'') : IsImage (φ.trans ψ) P P'' :=
  ⟨h'.label_eq.trans h.label_eq,
    fun s => (image_comp ψ φ _).trans ((congrArg _ (h.image_points s)).trans (h'.image_points s)),
    fun a => (image_comp ψ φ _).trans
      ((congrArg _ (h.image_dotPoints a)).trans (h'.image_dotPoints a))⟩

theorem IsImage.symm (h : IsImage φ P P') : IsImage φ.symm P' P :=
  ⟨h.label_eq.symm,
    fun s => by rw [← h.image_points s, ← image_comp, φ.symm_comp_self, image_id],
    fun a => by rw [← h.image_dotPoints a, ← image_comp, φ.symm_comp_self, image_id]⟩

variable (P) in
@[refl]
theorem Isotopic.refl : P.Isotopic P :=
  ⟨fun _ => .refl Strip, continuous_snd, rfl, fun _ => ⟨P, .refl P⟩, .refl P⟩

@[symm]
theorem Isotopic.symm (h : P.Isotopic P') : P'.Isotopic P := by
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  refine ⟨fun t => (φ 1).symm.trans (φ (unitInterval.symm t)), ?_, ?_, fun t => ?_, ?_⟩
  · exact hφ.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((φ 1).symm.continuous.comp continuous_snd))
  · beta_reduce
    rw [unitInterval.symm_zero, Homeomorph.symm_trans_self]
  · obtain ⟨E, hE⟩ := hE (unitInterval.symm t)
    exact ⟨E, h1.symm.trans hE⟩
  · beta_reduce
    rw [unitInterval.symm_one, h0]
    exact h1.symm

@[trans]
theorem Isotopic.trans (h : P.Isotopic P') (h' : P'.Isotopic P'') : P.Isotopic P'' := by
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  obtain ⟨ψ, hψ, h0', hE', h1'⟩ := h'
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  refine ⟨fun t => (φ (p (2 * t))).trans (ψ (p (2 * t - 1))), ?_, ?_, fun t => ?_, ?_⟩
  · refine hψ.comp ((hp.comp (by fun_prop)).prodMk (hφ.comp ((hp.comp (by fun_prop)).prodMk
      continuous_snd)))
  · beta_reduce
    rw [show p (2 * ((0 : unitInterval) : ℝ)) = 0 from projIcc_of_le_left _ (by simp),
      show p (2 * ((0 : unitInterval) : ℝ) - 1) = 0 from projIcc_of_le_left _ (by simp), h0, h0']
    rfl
  · beta_reduce
    rcases le_total (2 * (t : ℝ)) 1 with ht | ht
    · rw [show p (2 * (t : ℝ) - 1) = 0 from projIcc_of_le_left _ (by linarith), h0']
      obtain ⟨E, hE⟩ := hE (p (2 * t))
      exact ⟨E, hE⟩
    · rw [show p (2 * (t : ℝ)) = 1 from projIcc_of_right_le _ ht]
      obtain ⟨E, hE⟩ := hE' (p (2 * t - 1))
      exact ⟨E, h1.trans hE⟩
  · beta_reduce
    rw [show p (2 * ((1 : unitInterval) : ℝ)) = 1 from projIcc_of_right_le _ (by simp),
      show p (2 * ((1 : unitInterval) : ℝ) - 1) = 1 from
        projIcc_of_right_le _ (by norm_num [Set.Icc.coe_one])]
    exact h1.trans h1'

end KLR.StendhalPicture
