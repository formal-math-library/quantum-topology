/-
The additive Jucys–Murphy elements of the Hecke algebra and the official ones.
-/
import Canon.Lemmas.KazhdanWenzl.WordPathElement
import Canon.Lemmas.Links3.Proofs.Hecke.JucysMurphyMul

/-!
# The additive Jucys–Murphy elements

The classification of the categories of type `SL` works with the Jucys–Murphy elements of the Hecke
algebra with the parameter `t = q ^ 2` in their additive form `L_i`.  The official elements `J_i`
are products of generators.  They are related by `J_i = t ^ i (1 + (t - 1) L_i)`, and so determine
each other for `t ≠ 1`.

## Main results

* `Published3.Links.PathJucysMurphy.heckeJucysMurphy_eq`
* `Published3.Links.PathJucysMurphy.pathJm_eq`
-/

namespace Published3.Links.PathJucysMurphy

open HeckeAlgebraB QuantumGroup.OqSL

variable {k : Type*} [Field k] (q : kˣ) {m : ℕ}

/-- **The Jucys–Murphy element** of the strand `i` in terms of the additive one. -/
theorem heckeJucysMurphy_eq (i : Fin m) :
    heckeJucysMurphy ((q : k) ^ 2 - 1) ((q : k) ^ 2) i =
      ((q : k) ^ 2) ^ (i : ℕ) • (1 + ((q : k) ^ 2 - 1) • pathJm q m i) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp [heckeJucysMurphy, pathJm]
  | succ i ih =>
    have hL : pathJm q m (i + 1) = ((q : k) ^ 2)⁻¹ •
        (T ((q : k) ^ 2 - 1) ((q : k) ^ 2) ⟨i, Nat.lt_sub_of_add_lt hi⟩ * pathJm q m i *
            T ((q : k) ^ 2 - 1) ((q : k) ^ 2) ⟨i, Nat.lt_sub_of_add_lt hi⟩ +
          T ((q : k) ^ 2 - 1) ((q : k) ^ 2) ⟨i, Nat.lt_sub_of_add_lt hi⟩) := by
      rw [pathJm, ContentRep.jm_succ, ContentRep.genN_of_lt _ _ (Nat.lt_sub_of_add_lt hi)]
      simp [pathJm]
    rw [HeckeJucysMurphyMul.heckeJucysMurphy_succ, ih, hL]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, T_mul_self,
      Algebra.algebraMap_eq_smul_one]
    match_scalars <;> field_simp <;> ring

/-- **The additive Jucys–Murphy elements** in terms of the official ones, for `q ^ 2 ≠ 1`. -/
theorem pathJm_eq (hq : (q : k) ^ 2 ≠ 1) (i : Fin m) :
    pathJm q m i = ((q : k) ^ 2 - 1)⁻¹ •
      ((((q : k) ^ 2) ^ (i : ℕ))⁻¹ • heckeJucysMurphy ((q : k) ^ 2 - 1) ((q : k) ^ 2) i - 1) := by
  rw [heckeJucysMurphy_eq, smul_smul, inv_mul_cancel₀ (by simp), one_smul, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hq), one_smul]

end Published3.Links.PathJucysMurphy
