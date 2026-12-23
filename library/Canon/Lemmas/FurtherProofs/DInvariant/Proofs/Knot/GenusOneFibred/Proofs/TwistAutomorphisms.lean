import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GenusOneFibred.PunctureTwists
import Canon.Lemmas.StableMappingClass.Closing.Proofs.RelatorCentraliser

/-!
# The monodromy group of the once-punctured torus

Only the powers of the commutator commute with it, so the automorphisms of the free group on `a`,
`b` that fix `a b a⁻¹ b⁻¹` are the products of the two twists.

## Main results

* `FurtherProofs.DInvariant.Knot.GenusOneFibred.range_twistAction_eq`: the twists generate the
  stabiliser. -/

namespace FurtherProofs.DInvariant.Knot.GenusOneFibred

open _root_.FreeGroup MulAut

/-- The commutator is not conjugate to its inverse. -/
theorem conj_boundaryWord_inv_ne (g : FreeGroup (Fin 2)) :
    g * boundaryWord⁻¹ * g⁻¹ ≠ boundaryWord := by
  intro h
  let ρ : FreeGroup (Fin 2) →* HeisenbergInt := lift ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]
  have hc := congrArg (fun x => (ρ x).c) h
  simp [ρ, boundaryWord, HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c,
    HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c] at hc
  linarith

/-- Only the powers of the commutator commute with it. -/
theorem exists_zpow_eq_of_commute_boundaryWord {g : FreeGroup (Fin 2)}
    (h : Commute g boundaryWord) : ∃ k : ℤ, g = boundaryWord ^ k := by
  let e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 1 ⊕ Fin 1) :=
    freeGroupCongr (finSumFinEquiv (m := 1) (n := 1)).symm
  have he : e boundaryWord = Surface.surfaceRelator 1 := by decide
  have h' := h.map e
  rw [he] at h'
  obtain ⟨k, hk⟩ :=
    StableMappingClass.Closing.exists_zpow_eq_of_commute_surfaceRelator one_ne_zero h'
  exact ⟨k, e.injective (by rw [_root_.map_zpow, he, hk])⟩

/-- **The twists generate the stabiliser of the commutator.** -/
theorem range_twistAction_eq {φ : MulAut (FreeGroup (Fin 2))} :
    φ ∈ twistAction.range ↔ φ boundaryWord = boundaryWord := by
  refine ⟨fun ⟨w, hw⟩ => hw ▸ twistAction_boundaryWord w, fun h => ?_⟩
  obtain ⟨g, w, e, rfl⟩ := exists_eq_conj_mul_twistAction φ
  cases e
  · rw [cond_false, mul_one, MulAut.mul_apply, twistAction_boundaryWord, MulAut.conj_apply,
      mul_inv_eq_iff_eq_mul] at h
    obtain ⟨k, rfl⟩ := exists_zpow_eq_of_commute_boundaryWord h
    rw [_root_.map_zpow, cond_false, mul_one]
    exact mul_mem (zpow_mem conj_boundaryWord_mem k) ⟨w, rfl⟩
  · have hs : exchange boundaryWord = boundaryWord⁻¹ := by decide
    rw [cond_true, MulAut.mul_apply, MulAut.mul_apply, hs, _root_.map_inv, twistAction_boundaryWord,
      MulAut.conj_apply] at h
    exact absurd h (conj_boundaryWord_inv_ne g)

end FurtherProofs.DInvariant.Knot.GenusOneFibred
