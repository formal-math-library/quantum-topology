/-
Injectivity of the Schrader–Shapiro map for any two factors in front of the path sums.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingAssembly

/-!
# Injectivity of the rescaled Schrader–Shapiro map

`QuantumGroup.ClusterRealisation.injective_of_values_of_ne` takes both factors to be one square
root of `-1`.  Here they are arbitrary non-zero scalars, so that a field without such a root is
covered, and the rank `0` is allowed.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {n : ℕ}

/-- The Drinfeld double of rank `0` has no generators, so it is spanned by `1`. -/
theorem algebraMap_borelDouble_zero_surjective (q : kˣ) :
    Function.Surjective (algebraMap k (BorelDouble k q 0)) := by
  intro x
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (BorelDouble.Rel k q 0) x
  induction w using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, ((BorelDouble.mk k q 0).commutes r).symm⟩
  | grade1 g => rcases g with i | i | i | i | i | i <;> exact i.elim0
  | mul w z hw hz =>
    obtain ⟨r, hr⟩ := hw
    obtain ⟨s, hs⟩ := hz
    exact ⟨r * s, by rw [map_mul, hr, hs]; exact (map_mul _ w z).symm⟩
  | add w z hw hz =>
    obtain ⟨r, hr⟩ := hw
    obtain ⟨s, hs⟩ := hz
    exact ⟨r + s, by rw [map_add, hr, hs]; exact (map_add _ w z).symm⟩

/-- A homomorphism with non-zero multiples of the path sums on the `E i`, `F i` and the monomials
of p.13 on the `K i`, `K' i` is injective where `q = v ^ 2` has `q ^ 4 ≠ 1`. -/
theorem injective_of_scaled_values (v : kˣ) {c d : k} (hc : c ≠ 0) (hd : d ≠ 0)
    (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = d • pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) : Function.Injective ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x y h
    obtain ⟨r, rfl⟩ := algebraMap_borelDouble_zero_surjective (v ^ 2) x
    obtain ⟨s, rfl⟩ := algebraMap_borelDouble_zero_surjective (v ^ 2) y
    rw [AlgHom.commutes, AlgHom.commutes] at h
    exact congrArg _ ((algebraMap k (DiscTorus k v 0)).injective h)
  · have : NeZero n := ⟨hn.ne'⟩
    have hq : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0 := fun h => hv (by
      have hne : ((v ^ 2 : kˣ) : k) ≠ 0 := Units.ne_zero _
      field_simp at h
      linear_combination (((v ^ 2 : kˣ) : k) ^ 2 - 1) * h)
    exact injective_of_values (hasPathFormValues n)
      (fun h => hv (by linear_combination (((v ^ 2 : kˣ) : k) ^ 2 + 1) * h)) hq hc hd ι hι

end FurtherTheory.ClusterRealisation
