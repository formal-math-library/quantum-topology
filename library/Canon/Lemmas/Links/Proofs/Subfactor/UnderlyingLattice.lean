import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Published.Subfactor.UnderlyingLattice

/-!
# The λ-lattice of commuting squares under a tracial λ-lattice

`LambdaLattice.toCommutingSquareLattice` turns a tracial λ-lattice into a λ-lattice of commuting
squares. `Published.Subfactor.IsUnderlyingLattice` is the relation between a λ-lattice of commuting
squares and the tracial λ-lattices from which it comes by forgetting the trace. The relation is the
graph of the function.

## Main results

* `Published.Links.UnderlyingLattice.isUnderlyingLattice_iff`: the relation and the function agree.
-/

namespace Published.Links.UnderlyingLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The underlying lattice of a tracial λ-lattice.** A λ-lattice of commuting squares `G` is the
underlying lattice of the tracial λ-lattice `L` in the sense of
`Published.Subfactor.IsUnderlyingLattice` exactly when it is
`LambdaLattice.toCommutingSquareLattice L`. -/
theorem isUnderlyingLattice_iff (G : CommutingSquareLattice 𝔄) (L : LambdaLattice 𝔄) :
    Subfactor.IsUnderlyingLattice G L ↔ G = L.toCommutingSquareLattice := by
  constructor
  · rintro ⟨halg, he, hm, hR, hL⟩
    obtain ⟨alg, condR, condL, e, m⟩ := G
    obtain rfl : alg = L.alg := funext₂ halg
    obtain rfl : e = L.e := funext he
    obtain rfl : m = L.modulus := hm
    obtain rfl : condR = fun i j => L.restrictCond i (j + 1) i j :=
      funext₂ fun i j => LinearMap.ext fun x => Subtype.ext (hR i j x)
    obtain rfl : condL = fun i j => L.restrictCond i j (i + 1) j :=
      funext₂ fun i j => LinearMap.ext fun x => Subtype.ext (hL i j x)
    rfl
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Published.Links.UnderlyingLattice
