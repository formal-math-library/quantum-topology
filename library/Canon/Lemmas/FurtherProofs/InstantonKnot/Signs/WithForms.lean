/-
Operators with finitely many conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex

/-!
# Operators with conditions

A Fredholm operator of index `k` with `k` linear conditions is an isomorphism if no vector of its
kernel satisfies all of them.  So in a continuous family it is enough to know one invertible
operator and the kernels.

## Main definition

* `FurtherProofs.InstantonKnot.withForms L ℓ`: the operator `L` with the conditions `ℓ`.

## Main result

* `FurtherProofs.InstantonKnot.isInvertible_withForms`: the isomorphisms of a continuous family.
-/

open Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ}

/-- The operator `L` with the conditions `ℓ` as further equations. -/
def withForms (L : E →L[ℝ] F) (ℓ : E →L[ℝ] Fin k → ℝ) :
    E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ) :=
  L.prod ℓ ∘L .fst ℝ E _

theorem corner_withForms (L : E →L[ℝ] F) (ℓ : E →L[ℝ] Fin k → ℝ) : corner (withForms L ℓ) = L := rfl

variable {Z : Type*} [TopologicalSpace Z] {L : Z → E →L[ℝ] F} (hL : Continuous L)
  {ℓ : Z → E →L[ℝ] Fin k → ℝ}

include hL

theorem continuous_withForms (hℓ : Continuous ℓ) : Continuous fun z => withForms (L z) (ℓ z) :=
  (((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := Fin k → ℝ) ℝ).continuous.comp
    (hL.prodMk hℓ))).clm_comp continuous_const

/-- **Operators with `k` conditions** in a continuous family are invertible if one of them is the
corner of an invertible operator with `k` more equations than unknowns, and if no vectors of the
kernels satisfy the conditions. -/
theorem isInvertible_withForms [CompleteSpace E] [CompleteSpace F] [PreconnectedSpace Z]
    (hf : ∀ z, IsFredholm (L z)) {z₀ : Z} {n : ℕ}
    {R : E × (Fin n → ℝ) →L[ℝ] F × (Fin (n + k) → ℝ)} (hR : R.IsInvertible) (hc : corner R = L z₀)
    (h : ∀ z x, L z x = 0 → ℓ z x = 0 → x = 0) (z : Z) : (withForms (L z) (ℓ z)).IsInvertible := by
  have h1 : (L z).toLinearMap.index = k := by
    rw [(FloerAnalysis.isFredholm_index_eq_of_preconnected hL (fun z => ⟨(hf z).finite_ker,
      (hf z).isClosed_range⟩) (hf z₀) z).2, ← hc, index_corner hR]
    simp
  set A : E →L[ℝ] F × (Fin k → ℝ) := (L z).prod (ℓ z)
  obtain ⟨hA, hA'⟩ := ScaledHalfPlane.isFredholm_prod (hf z) (ℓ z)
  have h2 : A.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
    h z x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  have h3 : A.range = ⊤ := by
    have : Module.Finite ℝ ((F × (Fin k → ℝ)) ⧸ A.range) := hA.finite_coker
    rw [h1, LinearMap.index_of_injective (LinearMap.ker_eq_bot.1 h2), finrank_fin_fun] at hA'
    exact Submodule.Quotient.subsingleton_iff.1
      ((finrank_eq_zero_iff_of_free ℝ _).1 (by exact_mod_cast neg_eq_zero.1 (hA'.trans (by simp))))
  have h4 : A.IsInvertible := ⟨.ofBijective _ h2 h3, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact h4.comp ⟨ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ), rfl⟩

end FurtherProofs.InstantonKnot
