import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.GenusOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GenusOneFibred.Proofs.TwistAutomorphisms

/-!
# Generation in genus one

The automorphisms of the free group of rank two that fix the commutator are the products of the
twists of the punctured torus, which are the twists `alpha 0` and `(beta 0)⁻¹` of the handle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_top_of_twists_one`: the generation.
-/

open FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

open FurtherProofs.DInvariant.Knot.GenusOneFibred (boundaryWord twistAction range_twistAction_eq
  aut_ext)

open FreeGroup (freeGroupCongr)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

/-- The letters of the punctured torus are those of the handle. -/
def handleLetters : FreeGroup (Fin 2) ≃* FreeGroup (Fin 1 ⊕ Fin 1) :=
  freeGroupCongr oneHandleEquiv

/-- The twists of the punctured torus are those of the handle. -/
theorem handleLetters_twistAction (w y : FreeGroup (Fin 2)) :
    (oneHandleTwists w : Aut 1) (handleLetters y) = handleLetters (twistAction w y) := by
  obtain ⟨ha₀, hb₀, ha₁, hb₁⟩ := alpha_beta_gen (0 : Fin 1) 0
  rw [if_pos rfl] at hb₀ ha₁
  have hβ : ((beta (0 : Fin 1) : Aut 1))⁻¹ (genA 0) = genA 0 * (genB 0)⁻¹ := by
    apply (beta (0 : Fin 1) : Aut 1).injective
    rw [MulAut.apply_inv_self, map_mul, map_inv, ha₁, hb₁, mul_inv_cancel_right]
  have hβ' : ((beta (0 : Fin 1) : Aut 1))⁻¹ (genB 0) = genB 0 := by
    apply (beta (0 : Fin 1) : Aut 1).injective
    rw [MulAut.apply_inv_self, hb₁]
  have h : (wordStabilizer 1).subtype.comp oneHandleTwists =
      (MulAut.congr handleLetters).toMonoidHom.comp twistAction := by
    refine FreeGroup.ext_hom _ _ fun i => MulEquiv.ext fun z => ?_
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((((wordStabilizer 1).subtype.comp oneHandleTwists) (FreeGroup.of i)).toMonoidHom)
      (((MulAut.congr handleLetters).toMonoidHom.comp twistAction (FreeGroup.of i)).toMonoidHom)
      fun j => ?_) z
    rcases j with j | j <;> fin_cases j <;> fin_cases i <;>
      simp [oneHandleTwists, MulAut.congr, handleLetters, twistAction, oneHandleEquiv,
        finSumFinEquiv, Fin.addCases, Knot.GenusOneFibred.twistA, Knot.GenusOneFibred.twistB,
        show FreeGroup.of (Sum.inl (0 : Fin 1)) = genA 0 from rfl,
        show FreeGroup.of (Sum.inr (0 : Fin 1)) = genB 0 from rfl, ha₀, hb₀, hβ, hβ'] <;> rfl
  have := DFunLike.congr_fun (DFunLike.congr_fun h w) (handleLetters y)
  simpa [MulAut.congr] using this

/-- **Generation in genus one.** -/
theorem eq_top_of_twists_one (K : Subgroup (wordStabilizer 1)) (ha : alpha (0 : Fin 1) ∈ K)
    (hb : beta (0 : Fin 1) ∈ K) : K = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hB : handleLetters boundaryWord = Surface.surfaceRelator 1 := by decide
  set φ : MulAut (FreeGroup (Fin 2)) := MulAut.congr handleLetters.symm (x : Aut 1)
  have hφ : φ boundaryWord = boundaryWord := handleLetters.injective (by
    show handleLetters (handleLetters.symm ((x : Aut 1) (handleLetters boundaryWord))) = _
    rw [MulEquiv.apply_symm_apply, hB]
    exact x.2)
  obtain ⟨w, hw⟩ := range_twistAction_eq.2 hφ
  have hx : oneHandleTwists w = x := Subtype.ext (MulEquiv.ext fun z => by
    obtain ⟨y, rfl⟩ := handleLetters.surjective z
    rw [handleLetters_twistAction, hw]
    simp [φ])
  rw [← hx]
  suffices ∀ u, oneHandleTwists u ∈ K from this w
  intro u
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [oneHandleTwists, ha, hb]
  | inv_of i h => simpa using h
  | mul u v hu hv => simpa using mul_mem hu hv

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
