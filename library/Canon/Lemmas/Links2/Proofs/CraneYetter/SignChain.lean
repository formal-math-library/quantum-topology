/-
Chains of signed 4-simplices as alternating cochains.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Manifold
import Canon.Bridge.Proofs.CraneYetter.Moves.SignChain
import Canon.Published2.SimplicialCup.Alternating

/-!
# Chains of signed 4-simplices

A sign on each 4-simplex of a family gives a function on the quintuples of vertices, the sign of the
simplex times that of the ordering (`Canon.Pachner.IsSignChain`).  It is the official alternating
cochain of the cochain whose values are the signs, in every complex that contains the simplices.

## Main definitions and results

* `Published2.Links.SignChain.signCochain`: the cochain whose values are the signs.
* `Published2.Links.SignChain.isSignChain_iff`: chains of signs are alternating cochains.
-/

open Canon.Pachner CraneYetter.Bridge Published2.SimplicialCup

noncomputable section

namespace Published2.Links.SignChain

variable {V : Type*} [LinearOrder V]

/-- The simplicial cochain with the value `σ s` at the simplices `s` of the family `F` and zero at
the others. -/
def signCochain (K : AbstractSimplicialComplex V) (F : Finset (Finset V)) (σ : Finset V → ℤˣ) :
    (K.simplicialChainComplex ℤ).X 4 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun s : K.Simplex 4 =>
    if s.vertices ∈ F then (σ s.vertices : ℤ) else 0

/-- The values of the cochain of signs. -/
theorem signCochain_single (K : AbstractSimplicialComplex V) (F : Finset (Finset V))
    (σ : Finset V → ℤˣ) (s : K.Simplex 4) :
    signCochain K F σ (Finsupp.single s 1) = if s.vertices ∈ F then (σ s.vertices : ℤ) else 0 :=
  (Finsupp.linearCombination_single ℤ 1 s).trans (one_smul ℤ _)

/-- The sign of a tuple is that of the permutation that sorts it. -/
theorem tupleSign_eq_sign_sort {n : ℕ} {t : Fin n → V} (ht : Function.Injective t) :
    tupleSign t = Equiv.Perm.sign (Tuple.sort t) := by
  have h := tupleSign_comp ht (Tuple.sort t)
  rw [tupleSign_eq_one_of_strictMono ((Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp (Tuple.sort t).injective))] at h
  exact (eq_inv_of_mul_eq_one_right h.symm).trans (Int.units_inv_eq_self _)

/-- A chain has the signs `σ` on the simplices of `F` exactly when it is the official alternating
cochain of the signs, in any complex that contains these simplices, for instance in the complex of
all non-empty finite sets of vertices. -/
theorem isSignChain_iff {K : AbstractSimplicialComplex V} {F : Finset (Finset V)}
    (hF : ∀ s ∈ F, s.card = 5 → s ∈ K) (σ : Finset V → ℤˣ) (c : (Fin 5 → V) →₀ ℤ) :
    IsSignChain F σ c ↔ ⇑c = alternate (signCochain K F σ) := by
  have key : ∀ t : Fin 5 → V, (Function.Injective t ∧ Finset.univ.image t ∈ F →
      alternate (signCochain K F σ) t = ((tupleSign t * σ (Finset.univ.image t) : ℤˣ) : ℤ)) ∧
      (¬ (Function.Injective t ∧ Finset.univ.image t ∈ F) →
        alternate (signCochain K F σ) t = 0) := by
    intro t
    constructor
    · rintro ⟨ht, htF⟩
      have hK : Finset.univ.image t ∈ K :=
        hF _ htF (by rw [Finset.card_image_of_injective _ ht, Finset.card_fin])
      rw [alternate, dif_pos ⟨ht, hK⟩, tupleSign_eq_sign_sort ht, signCochain_single, if_pos htF]
      rfl
    · intro h
      rw [alternate]
      split_ifs with h'
      · have htF : Finset.univ.image t ∉ F := fun hF => h ⟨h'.1, hF⟩
        rw [signCochain_single, if_neg htF, smul_zero]
      · rfl
  constructor
  · refine fun h => funext fun t => ?_
    by_cases ht : Function.Injective t ∧ Finset.univ.image t ∈ F
    · rw [(h t).1 ht, (key t).1 ht]
    · rw [(h t).2 ht, (key t).2 ht]
  · exact fun h t => h ▸ key t

end Published2.Links.SignChain
