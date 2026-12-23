import Canon.Lemmas.KazhdanWenzl.TowerHecke
import Canon.Published3.Hecke.OfIdempotents

/-!
# The homomorphism from the Hecke algebra to a tower of algebras

The proofs map the Hecke algebra on `m` strands to the level `m` of a tower of algebras by
`KazhdanWenzl.Tower.heckeHom`.  This is the official homomorphism `Published3.Hecke.ofIdempotents`
that the idempotents of the tower give.
-/

namespace Published3.Links.TowerHecke

variable {F : Type*} [Field F] {A : ℕ → Type*} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]

/-- The idempotents of neighbouring strands in a level of a tower. -/
theorem ePos_braid (T : KazhdanWenzl.Tower F A) (m : ℕ) (i j : Fin (m - 1)) (h : (j : ℕ) = i + 1) :
    T.ePos m i * T.ePos m j * T.ePos m i - T.τ • T.ePos m i =
      T.ePos m j * T.ePos m i * T.ePos m j - T.τ • T.ePos m j := by
  rw [h]
  exact T.ePos_braid m (by omega)

/-- **The homomorphism from the Hecke algebra** to a level of a tower is the one that the
idempotents of the tower give. -/
theorem heckeHom_eq_ofIdempotents (T : KazhdanWenzl.Tower F A) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) : T.heckeHom q hq m =
      Hecke.ofIdempotents hq (fun i : Fin (m - 1) => T.ePos m i) (fun i => T.ePos_mul_self m i)
        (fun _ _ => T.ePos_comm m) (ePos_braid T m) :=
  rfl

end Published3.Links.TowerHecke
