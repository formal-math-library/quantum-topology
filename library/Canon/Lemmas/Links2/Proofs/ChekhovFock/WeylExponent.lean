import Canon.Lemmas.QuantumTeichmuller.PuncturedRepresentation
import Canon.Lemmas.Skein.ChekhovFock

/-!
# The exponent of the Weyl ordering: the proofs' version and the official one

The proofs fix an order of the edges and attach an integer to every weight on the edges. Up to its
sign it is the exponent in the Weyl quantum ordering of the monomial with this weight.
-/

namespace Published2.Links.ChekhovFock

open Skein Skein.ChekhovFock

variable {F E R : Type*} [Fintype F] [Fintype E] [DecidableEq E] [LinearOrder E]
  [LocallyFiniteOrderTop E] [CommRing R]

/-- The monomial of the Chekhov–Fock algebra with the weight `k`, in its Weyl quantum ordering, is
the product of the powers `Z (e u) ^ k (e u)` in the increasing order of the edges, multiplied by
the power of the parameter whose exponent is minus the Weyl exponent of the proofs. Here `e` lists
the edges in increasing order; such a list exists and is unique. -/
theorem monomial_eq_smul_prod (q : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) {l : ℕ}
    (e : Fin l ≃o E) :
    monomial q side k =
      ((q ^ (-Skein.ChekhovFock.weylExponent side k) : Rˣ) : R) •
        (List.ofFn fun u => ((gen q side (e u) ^ k (e u) : (Skein.ChekhovFock R q side)ˣ) :
          Skein.ChekhovFock R q side)).prod := by
  have h : Skein.ChekhovFock.weylExponent side k =
      ∑ u, ∑ v ∈ Finset.Ioi u, k (e u) * k (e v) *
        Surface.edgeForm side (Pi.single (e u) 1) (Pi.single (e v) 1) := by
    refine (e.toEquiv.sum_comp _).symm.trans (Finset.sum_congr rfl fun u _ => ?_)
    refine (Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_).symm <;> simp [OrderIso.lt_symm_apply]
  rw [h]
  exact monomial_eq_weylOrdering_of_bijective q side e e.bijective k

end Published2.Links.ChekhovFock
