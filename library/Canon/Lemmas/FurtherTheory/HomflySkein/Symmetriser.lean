/-
The symmetrisers among the endomorphisms of upward points of the skein category.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.Faithful
import Canon.Lemmas.Hecke.SkeinSymmetrizer

/-!
# Symmetrisers

In the Hecke algebra with `T² = z T + 1` over a field let `c` be a root of the quadratic relation.
If the sum of the `c^{2 l(π)}` over all permutations `π` is not zero, there is exactly one non-zero
idempotent on which every generator is the scalar `c`, from the left and from the right.  On upward
points of the skein category with `z = s - s⁻¹`, the two roots `s` and `-s⁻¹` give the symmetriser
and the antisymmetriser as soon as the quantum factorial `[n]!` is not zero.

## Main results

* `FurtherTheory.HomflySkein.existsUnique_idempotent`: the idempotent of the Hecke algebra.
* `FurtherTheory.HomflySkein.existsUnique_symmetriser`: the idempotents on upward points.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB Garside.Perm

noncomputable section

namespace FurtherTheory.HomflySkein

open Homfly

section Algebra

variable {K : Type*} [Field K] {z c : K} {n : ℕ}

/-- The character of the Hecke algebra with the value `c` on the generators. -/
def character (hc : c * c = z * c + 1) (n : ℕ) : HeckeAlgebraB K z 1 n →ₐ[K] K :=
  HeckeAlgebraB.lift z 1 (fun _ => c) (fun _ => by simpa using hc) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- The value of the character on a generator. -/
theorem character_T (hc : c * c = z * c + 1) (i : Fin (n - 1)) :
    character hc n (HeckeAlgebraB.T z 1 i) = c :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- The algebra acts on a common eigenvector by the character. -/
theorem mul_eq_character_smul (hc : c * c = z * c + 1) {f : HeckeAlgebraB K z 1 n}
    (hf : ∀ i, HeckeAlgebraB.T z 1 i * f = c • f) (a : HeckeAlgebraB K z 1 n) :
    a * f = character hc n a • f := by
  induction a using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, ← Algebra.smul_def]; rfl
  | gen i => rw [character_T, hf]
  | add a b ha hb => rw [add_mul, map_add, add_smul, ha, hb]
  | mul a b ha hb => rw [mul_assoc, hb, mul_smul_comm, ha, smul_smul, map_mul, mul_comm]

/-- The algebra acts on a common eigenvector from the right by the character. -/
theorem mul_eq_character_smul' (hc : c * c = z * c + 1) {f : HeckeAlgebraB K z 1 n}
    (hf : ∀ i, f * HeckeAlgebraB.T z 1 i = c • f) (a : HeckeAlgebraB K z 1 n) :
    f * a = character hc n a • f := by
  induction a using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]; rfl
  | gen i => rw [character_T, hf]
  | add a b ha hb => rw [mul_add, map_add, add_smul, ha, hb]
  | mul a b ha hb => rw [← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, map_mul]

/-- **The idempotent of a root of the quadratic relation.** -/
theorem existsUnique_idempotent (hc : c * c = z * c + 1)
    (hN : ∑ π : Equiv.Perm (Fin (n - 1 + 1)), (c * c) ^ invCount π ≠ 0) :
    ∃! f : HeckeAlgebraB K z 1 n, f ≠ 0 ∧ f * f = f ∧
      ∀ i, HeckeAlgebraB.T z 1 i * f = c • f ∧ f * HeckeAlgebraB.T z 1 i = c • f := by
  have hT : BraidRel (fun i => (HeckeAlgebraB.T z 1 i : HeckeAlgebraB K z 1 n)) :=
    ⟨fun i j h => HeckeAlgebraB.T_comm _ _ i j h, fun i j h => HeckeAlgebraB.T_braid _ _ i j h.symm⟩
  have hq : ∀ i, (HeckeAlgebraB.T z 1 i : HeckeAlgebraB K z 1 n) * HeckeAlgebraB.T z 1 i =
      z • HeckeAlgebraB.T z 1 i + 1 := fun i => by rw [HeckeAlgebraB.T_mul_self, map_one]
  set N : K := ∑ π : Equiv.Perm (Fin (n - 1 + 1)), (c * c) ^ invCount π
  set e : HeckeAlgebraB K z 1 n := permSum (fun i => HeckeAlgebraB.T z 1 i) c
  have hχ : character hc n e = N := by
    refine (map_sum (character hc n) _ _).trans (Finset.sum_congr rfl fun π _ => ?_)
    have h : character hc n (permBraid (fun i => HeckeAlgebraB.T z 1 i) π) = c ^ invCount π :=
      (map_permBraid hT (character hc n : HeckeAlgebraB K z 1 n →* K) π).trans
        ((congrArg (permBraid · π) (funext fun i => character_T hc i)).trans (permBraid_const c π))
    rw [map_smul, h, smul_eq_mul, mul_pow]
  have he : ∀ i, HeckeAlgebraB.T z 1 i * N⁻¹ • e = c • N⁻¹ • e ∧
      N⁻¹ • e * HeckeAlgebraB.T z 1 i = c • N⁻¹ • e := fun i => by
    rw [mul_smul_comm, gen_mul_permSum hT hq hc i, smul_mul_assoc, permSum_mul_gen hT hq hc i,
      smul_comm]
    exact ⟨rfl, rfl⟩
  have he1 : character hc n (N⁻¹ • e) = 1 := by
    rw [map_smul, hχ, smul_eq_mul, inv_mul_cancel₀ hN]
  refine ⟨N⁻¹ • e, ⟨fun h => ?_, ?_, he⟩, fun f ⟨h0, hf, hi⟩ => ?_⟩
  · rw [h, map_zero] at he1
    exact zero_ne_one he1
  · rw [mul_eq_character_smul hc fun i => (he i).1, he1, one_smul]
  · have h1 : character hc n f = 1 := by
      have h := mul_eq_character_smul hc (fun i => (hi i).1) f
      rw [hf] at h
      exact smul_left_injective K h0 (h.symm.trans (one_smul K f).symm)
    have h2 := mul_eq_character_smul hc (fun i => (hi i).1) (N⁻¹ • e)
    have h3 := mul_eq_character_smul' hc (fun i => (he i).2) f
    rw [he1, one_smul] at h2
    rw [h1, one_smul] at h3
    exact h2.symm.trans h3

end Algebra

variable {k : Type} [Field k] (x V s : kˣ) {z δ : k}

/-- **The symmetriser and the antisymmetriser.**  If `z = s - s⁻¹` is not zero, a circle is
`(V⁻¹ - V) / z` and `[n]!` is not zero, then for either root `c` of `c² = z c + 1` there is exactly
one non-zero idempotent endomorphism of `n` upward points on which every crossing of neighbours is
`x c`, below and above. -/
theorem existsUnique_symmetriser (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0)
    (hδ : z * δ = (↑V⁻¹ : k) - V) (n : ℕ) (hn : QuantumGroup.qFactorial s n ≠ 0) {c : k}
    (hc : c = s ∨ c = -(↑s⁻¹ : k)) :
    ∃! f : tensorPow (SkeinCategory.obj x V z δ [false]) n ⟶
        tensorPow (SkeinCategory.obj x V z δ [false]) n,
      f ≠ 0 ∧ f ≫ f = f ∧ ∀ i : Fin (n - 1),
        (rep (SkeinCategory.obj x V z δ [false]) n (Braid.BraidGroup.σ i)).hom ≫ f =
            ((x : k) * c) • f ∧
          f ≫ (rep (SkeinCategory.obj x V z δ [false]) n (Braid.BraidGroup.σ i)).hom =
            ((x : k) * c) • f := by
  have hs : (s : k) * ↑s⁻¹ = 1 := Units.mul_inv s
  have hq : c * c = z * c + 1 := by
    rcases hc with rfl | rfl
    · rw [hz]
      linear_combination hs
    · rw [hz]
      linear_combination hs
  have hn' : QuantumGroup.qFactorial s (n - 1 + 1) ≠ 0 := by
    cases n with
    | zero =>
      rw [Nat.zero_sub, zero_add, QuantumGroup.qFactorial_one]
      exact one_ne_zero
    | succ n => exact hn
  have hN : ∑ π : Equiv.Perm (Fin (n - 1 + 1)), (c * c) ^ invCount π ≠ 0 := by
    rw [sum_pow_invCount]
    rcases hc with rfl | rfl
    · rw [← sq, QuantumGroup.prod_sum_sq_pow]
      exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hn'
    · rw [neg_mul_neg, ← sq, QuantumGroup.prod_sum_sq_pow, QuantumGroup.qFactorial_inv]
      exact mul_ne_zero (pow_ne_zero _ s⁻¹.ne_zero) hn'
  let φ := heckeEquiv x V s hz hz0 hδ n
  have hσ : ∀ i : Fin (n - 1), φ (HeckeAlgebraB.T z 1 i) = (↑x⁻¹ : k) •
      End.of (rep (SkeinCategory.obj x V z δ [false]) n (Braid.BraidGroup.σ i)).hom :=
    heckeEquiv_T x V s hz hz0 hδ n
  have key : ∀ f : HeckeAlgebraB k z 1 n, (f ≠ 0 ∧ f * f = f ∧
      ∀ i, HeckeAlgebraB.T z 1 i * f = c • f ∧ f * HeckeAlgebraB.T z 1 i = c • f) ↔
      (φ f ≠ 0 ∧ φ f * φ f = φ f ∧ ∀ i : Fin (n - 1),
        φ f * End.of (rep (SkeinCategory.obj x V z δ [false]) n (Braid.BraidGroup.σ i)).hom =
            ((x : k) * c) • φ f ∧
          End.of (rep (SkeinCategory.obj x V z δ [false]) n (Braid.BraidGroup.σ i)).hom * φ f =
            ((x : k) * c) • φ f) := by
    intro f
    have e1 : ∀ g : End (tensorPow (SkeinCategory.obj x V z δ [false]) n),
        (↑x⁻¹ : k) • g = c • φ f ↔ g = ((x : k) * c) • φ f := by
      intro g
      constructor
      · intro h
        have h' := congrArg ((x : k) • ·) h
        simpa [smul_smul] using h'
      · rintro rfl
        simp [smul_smul]
    refine and_congr (by simp) (and_congr ?_ (forall_congr' fun i => ?_))
    · rw [← map_mul, φ.injective.eq_iff]
    · rw [← φ.injective.eq_iff (a := _ * f), ← φ.injective.eq_iff (a := f * _), map_mul, map_mul,
        hσ, map_smul, smul_mul_assoc, mul_smul_comm, e1, e1]
      exact and_comm
  obtain ⟨f, hf, hu⟩ := existsUnique_idempotent (n := n) hq hN
  refine ⟨φ f, (key f).1 hf, fun g hg => ?_⟩
  obtain ⟨g, rfl⟩ := φ.surjective g
  exact congrArg φ (hu g ((key g).2 hg))

end FurtherTheory.HomflySkein

end
