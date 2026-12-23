/-
The Hecke generators on the tensor powers of the vector comodule of `O_q(SL_n)` as placed
endomorphisms, and the relation between the two copies of the antisymmetriser.
-/
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.KazhdanWenzl.ChainIdemUnique
import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower

/-!
# The Hecke generators as placed endomorphisms

Let `V` be the vector comodule of `O_q(SL_n)` over a field `k`, `t = q ^ 2` and `E` the exchange
operator of `V ⊗ V` (`QuantumGroup.OqSL.vectorExchange`). The action
`QuantumGroup.OqSL.lpowHecke` of the Hecke algebra with parameter `t` on the tensor powers
`KazhdanWenzl.lpow V m` is given on generators by placing `E` on two neighbouring factors:

* `QuantumGroup.OqSL.lpowHecke_T`: the generator `T i` acts by `KazhdanWenzl.ePlace E m i`;
* `QuantumGroup.OqSL.vectorAntisym`: the endomorphism `e = (1 + t)⁻¹ • (t • 1 - E)` of `V ⊗ V`,
  an idempotent when `1 + t ≠ 0`: the projection
  onto the eigenspace of `E` for the eigenvalue `-1`, along the eigenspace for the eigenvalue
  `t`; it is the action of the idempotent `(1 + t)⁻¹ • (t • 1 - T 0)` of the Hecke algebra on
  two strands;
* `QuantumGroup.OqSL.lpowHecke_T_eq`: when `1 + t ≠ 0`, the generator `T i` acts by
  `t • 1 - (1 + t) • ePlace e m i`;
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory

namespace HeckeAlgebraB.Quadratic

/-- An algebra homomorphism carries the element `(1 + q)⁻¹ • (q • 1 - g)` attached to `g` to the
one attached to the image of `g`. -/
theorem map_idemOf {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (f : A →ₐ[k] B) (q : k) (g : A) : f (idemOf q g) = idemOf q (f g) := by
  rw [idemOf, idemOf, map_smul, map_sub, map_smul, map_one]

end HeckeAlgebraB.Quadratic

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The generator `T i` of the Hecke algebra acts on the `m`-th tensor power of the vector
comodule by the exchange operator placed on the factors `i + 1`, `i + 2`. -/
theorem lpowHecke_T : ∀ (m : ℕ) (i : Fin (m - 1)),
    lpowHecke q n m (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) =
      KazhdanWenzl.ePlace (vectorExchange q n) m i
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    by_cases hi : i.val = m
    · have e : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      rw [e, lpowHecke_T_last, KazhdanWenzl.ePlace_last]
    · have him : i.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      have e : HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i =
          HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ (m + 1))
            (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 1) ⟨i.val, him⟩) := by
        rw [HeckeAlgebraB.incl_T]
        rfl
      rw [e, lpowHecke_incl, lpowHecke_T (m + 1) ⟨i.val, him⟩,
        KazhdanWenzl.ePlace_succ (vectorExchange q n) (by omega : i.val + 2 ≤ m + 1)]

/-- The endomorphism `(1 + q ^ 2)⁻¹ • (q ^ 2 • 1 - E)` of `V ⊗ V`, where `E` is the exchange
operator: when `1 + q ^ 2 ≠ 0` it is the projection onto the eigenspace of `E` for the
eigenvalue `-1` (the antisymmetric part of `V ⊗ V`) along the eigenspace for the eigenvalue
`q ^ 2`. -/
noncomputable def vectorAntisym : End (vectorComodule q n ⊗ vectorComodule q n) :=
  HeckeAlgebraB.Quadratic.idemOf ((q : k) ^ 2) (vectorExchange q n)

/-- The projection onto the antisymmetric part of `V ⊗ V`, placed on the factors `i + 1`,
`i + 2` of the `m`-th tensor power, is the idempotent of the action of the generator `T i` of
the Hecke algebra. -/
theorem ePlace_vectorAntisym : ∀ (m : ℕ) (i : Fin (m - 1)),
    KazhdanWenzl.ePlace (vectorAntisym q n) m i =
      HeckeAlgebraB.Quadratic.idemOf ((q : k) ^ 2)
        (lpowHecke q n m (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i))
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => by
    rw [lpowHecke_T]
    by_cases hi : i.val = m
    · rw [hi, KazhdanWenzl.ePlace_last, KazhdanWenzl.ePlace_last]
      exact HeckeAlgebraB.Quadratic.map_idemOf (KazhdanWenzl.lastTwoAlgHom k (vectorComodule q n)
        (KazhdanWenzl.lpow (vectorComodule q n) m)) _ (vectorExchange q n)
    · have him : i.val + 2 ≤ m + 1 := by
        have := i.isLt
        omega
      rw [KazhdanWenzl.ePlace_succ _ him, KazhdanWenzl.ePlace_succ _ him,
        ePlace_vectorAntisym (m + 1) ⟨i.val, by omega⟩, lpowHecke_T]
      exact HeckeAlgebraB.Quadratic.map_idemOf (KazhdanWenzl.whiskerRightAlgHom k
        (KazhdanWenzl.lpow (vectorComodule q n) (m + 1)) (vectorComodule q n)) _
        (KazhdanWenzl.ePlace (vectorExchange q n) (m + 1) i.val :
          End (KazhdanWenzl.lpow (vectorComodule q n) (m + 1)))

/-- When `1 + q ^ 2 ≠ 0`, the generator `T i` of the Hecke algebra acts on the `m`-th tensor
power of the vector comodule by `q ^ 2 • 1 - (1 + q ^ 2) • e`, with the projection `e` onto the
antisymmetric part of `V ⊗ V` placed on the factors `i + 1`, `i + 2`. -/
theorem lpowHecke_T_eq (ht : 1 + (q : k) ^ 2 ≠ 0) (m : ℕ) (i : Fin (m - 1)) :
    lpowHecke q n m (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) =
      (q : k) ^ 2 • 𝟙 (KazhdanWenzl.lpow (vectorComodule q n) m) -
        (1 + (q : k) ^ 2) • KazhdanWenzl.ePlace (vectorAntisym q n) m i := by
  rw [ePlace_vectorAntisym]
  exact HeckeAlgebraB.Quadratic.eq_sub_smul_idemOf ht _

end OqSL

end QuantumGroup
