import Canon.LinearAlgebra.BilinearForm.PoissonBracket
import Mathlib.Tactic.TFAE

/-!
# The value of the Poisson bracket

For a symplectic form `Ω` on the tangent space at a point let `H_f` be the value of the Hamiltonian
vector field of a function `f`, with `Ω (Y, H_f) = df Y` for every `Y`.  The Poisson bracket of `f`
and `h` is `Ω (H_f, H_h)`, the derivative of `h` along `H_f` and minus that of `f` along `H_h`.

See more: W. Goldman, Invent. Math. 85 (1986), 263–302, section 3.3.

## Main results

* `LinearMap.BilinForm.isPoissonBracket_tfae`
-/

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Ω : LinearMap.BilinForm R V}

/-- **The Poisson bracket of `f` and `h`** is `Ω (X, Y)` for the values `X` and `Y` of their
Hamiltonian vector fields, with `Ω (Z, X) = df Z` and `Ω (Z, Y) = dh Z` for every `Z`.  This is the
derivative of `h` along `X`, and minus the derivative of `f` along `Y`. -/
theorem isPoissonBracket_tfae (ha : Ω.IsAlt) (hn : Ω.Nondegenerate) {df dh : V →ₗ[R] R} {X Y : V}
    (hX : ∀ Z, Ω Z X = df Z) (hY : ∀ Z, Ω Z Y = dh Z) (b : R) :
    List.TFAE [Ω.IsPoissonBracket df dh b, b = Ω X Y, b = dh X, b = -df Y] := by
  tfae_have 2 ↔ 3 := by rw [hY]
  tfae_have 2 ↔ 4 := by rw [← hX, ha.neg_eq]
  tfae_have 1 ↔ 4 := by
    refine ⟨fun ⟨_, _, Z, hZ, hb⟩ => ?_, fun hb => ⟨ha, hn, -Y, fun Z => ?_, ?_⟩⟩
    · have h : Z = -Y := sub_eq_zero.1 (hn.1 _ fun W => by
        rw [map_sub, LinearMap.sub_apply, hZ, map_neg, LinearMap.neg_apply, ha.neg_eq, hY,
          sub_self])
      rw [← hb, h, map_neg]
    · rw [map_neg, LinearMap.neg_apply, ha.neg_eq, hY]
    · rw [map_neg, hb]
  tfae_finish

end LinearMap.BilinForm
