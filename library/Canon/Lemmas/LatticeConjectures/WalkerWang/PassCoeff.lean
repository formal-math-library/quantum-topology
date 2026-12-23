import Canon.FusionTheory.Braiding

/-!
# The coefficients of a passage

The exchange of two strands in either sense, and the channel sum with which the moving end of a
string passes the waiting one.

## Main definitions

* `LatticeConjectures.crossingCoeff`: the exchange, with the left factor over or under.
* `LatticeConjectures.passCoeff`: the channel sum of a passage.

## Main results

* `LatticeConjectures.crossingCoeff_hexagon`: the hexagon equation in either sense.
-/

open Matrix

namespace LatticeConjectures

universe w

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The matrix of the exchange of two strands in the bases of splittings, counterclockwise when
`above`, clockwise otherwise. -/
noncomputable def crossingCoeff (above : Bool) (a b c : M) :
    Matrix (T.V a b c) (T.V b a c) ℂ :=
  if above then B.R a b c else (B.R b a c)ᴴ

/-- The exchanges are unitary, on the rows. -/
theorem crossingCoeff_mul_conjTranspose (above : Bool) (a b c : M) :
    crossingCoeff B above a b c * (crossingCoeff B above a b c)ᴴ = 1 := by
  cases above
  · simp [crossingCoeff, B.conjTranspose_mul_R]
  · simp [crossingCoeff, B.R_mul_conjTranspose]

/-- The exchanges are unitary, on the columns. -/
theorem conjTranspose_mul_crossingCoeff (above : Bool) (a b c : M) :
    (crossingCoeff B above a b c)ᴴ * crossingCoeff B above a b c = 1 := by
  cases above
  · simp [crossingCoeff, B.R_mul_conjTranspose]
  · simp [crossingCoeff, B.conjTranspose_mul_R]

/-- The hexagon equation for either sense of the exchange. -/
theorem crossingCoeff_hexagon (above : Bool) (x y z u p q : M) (i : T.V x y p) (j : T.V p z u)
    (k : T.V y q u) (l : T.V z x q) :
    ∑ i' : T.V y x p, ∑ m : T.V x z q, crossingCoeff B above x y p i i' *
        T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * crossingCoeff B above x z q m l =
      ∑ r : M, ∑ g : T.V x r u, ∑ h : T.V y z r, ∑ g' : T.V r x u,
        T.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * crossingCoeff B above x r u g g' *
          T.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩ := by
  cases above
  · exact B.hexagon_clockwise x y z u p q i j k l
  · exact B.hexagon x y z u p q i j k l

/-- The amplitude of a passage, summed over the channels of the two strings: from the moving
junction `ψ` below the waiting one `ψ₀` to the moving one `ψ'` above the waiting one `ψ₀'`. -/
noncomputable def passCoeff (above : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') : ℂ :=
  ∑ e : M, ∑ ξ : T.V s s e, ∑ ξ' : T.V s s e, ∑ η : T.V e X X',
    star (T.F s s X X' ⟨e, ξ, η⟩ ⟨U, ψ₀', ψ⟩) * crossingCoeff B above s s e ξ ξ' *
      T.F s s X X' ⟨e, ξ', η⟩ ⟨W, ψ', ψ₀⟩

end LatticeConjectures
