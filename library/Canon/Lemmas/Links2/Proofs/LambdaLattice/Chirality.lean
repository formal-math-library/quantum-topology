import Canon.Lemmas.Subfactor.Chirality.Branch
import Canon.Published2.LambdaLattice.LowWeight
import Canon.Published2.TemperleyLieb.JonesWenzlTrace

/-!
# The notions behind the chirality of a λ-lattice

The proofs find the first new element of a λ-lattice among the elements that all caps kill, and
compare traces with those of the Jones–Wenzl projections.  Both notions are official ones.

## Main results

* `Published2.Links.LambdaLattice.isCapless_iff`: the elements that all caps kill.
* `Published2.Links.LambdaLattice.wenzlTrace_eq`: the trace of the Jones–Wenzl projections.
-/

namespace Published2.Links.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
  {n : ℕ}

/-- At every positive depth the elements that all caps kill, in the sense of the proofs, are the
self-adjoint elements of the official low weight space.  At depth zero there are no caps, but the
proofs only allow the element zero. -/
theorem isCapless_iff (hn : 0 < n) {x : 𝔄} :
    L.IsCapless n x ↔ IsSelfAdjoint x ∧ x ∈ Published2.LambdaLattice.lowWeightSpace L 0 n :=
  ⟨fun h => ⟨h.star_eq, h.mem, fun _ hk hkn => ⟨h.e_mul hk hkn, h.mul_e _ hk hkn⟩,
    fun _ => ⟨h.cond_right, h.cond_left⟩⟩,
    fun ⟨h, hx, he, hc⟩ => ⟨hx, h, fun _ hk hkn => (he _ hk hkn).2, (hc hn).1, (hc hn).2⟩⟩

/-- The trace of the Jones–Wenzl projection of a λ-lattice in the proofs is the official one at the
modulus of the lattice. -/
theorem wenzlTrace_eq :
    L.wenzlTrace n = Published2.TemperleyLieb.jonesWenzlTrace L.modulus n :=
  rfl

end Published2.Links.LambdaLattice
