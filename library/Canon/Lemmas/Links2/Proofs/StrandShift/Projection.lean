import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandShift
import Canon.TemperleyLieb.JonesWenzl

/-!
# Jones–Wenzl idempotents in an algebra with a strand shift

The proofs compute with Temperley–Lieb diagrams in an algebra with a strand shift
(`Canon.StrandShift`), in which the diagrams on all numbers of strands live together. The official
Temperley–Lieb algebra on `n` strands maps to such an algebra, and its Jones–Wenzl element goes to
the element `Canon.StrandShift.projection` of the proofs exactly when the loop value is `-[2]`, the
loop value for which that element is meant.

## Main statements

* `Published2.Links.StrandShift.tlHom`: the map of the Temperley–Lieb algebra on `n` strands.
* `Published2.Links.StrandShift.tlHom_jonesWenzl`: the image of the Jones–Wenzl element.
* `Published2.Links.StrandShift.forall_tlHom_jonesWenzl_iff`: no other loop value gives this image.
-/

noncomputable section

namespace Published2.Links.StrandShift

open TemperleyLiebB

universe u v

variable {K : Type u} [Field K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
  (S : Canon.StrandShift δ A)

/-- The generator of the Temperley–Lieb algebras in an algebra with a strand shift: a cap and a cup
with `i` strands on their left. -/
def gen (i : ℕ) : A := S.sh i (S.cup * S.cap)

/-- The square of a generator is the loop value times the generator. -/
theorem gen_mul_self (i : ℕ) : gen S i * gen S i = δ • gen S i := by
  rw [gen, ← map_mul, ← map_smul, mul_assoc, ← mul_assoc S.cap, S.cap_mul_cup, smul_mul_assoc,
    one_mul, mul_smul_comm]

/-- A generator absorbs a neighbour between two copies of it. -/
theorem gen_mul_gen_mul_gen {i j : ℕ} (h : i = j + 1 ∨ j = i + 1) :
    gen S i * gen S j * gen S i = gen S i := by
  simp only [gen, map_mul]
  rcases h with rfl | rfl
  · calc _ = S.sh (j + 1) S.cup * (S.sh (j + 1) S.cap * S.sh j S.cup) *
        (S.sh j S.cap * S.sh (j + 1) S.cup) * S.sh (j + 1) S.cap := by simp only [mul_assoc]
      _ = _ := by
        rw [S.sh_succ_cap_mul_sh_cup, S.sh_cap_mul_sh_cup_succ, mul_one, mul_one]
  · calc _ = S.sh i S.cup * (S.sh i S.cap * S.sh (i + 1) S.cup) *
        (S.sh (i + 1) S.cap * S.sh i S.cup) * S.sh i S.cap := by simp only [mul_assoc]
      _ = _ := by
        rw [S.sh_succ_cap_mul_sh_cup, S.sh_cap_mul_sh_cup_succ, mul_one, mul_one]

/-- Generators at distant places commute. -/
theorem gen_mul_gen_comm {i j : ℕ} (h : i + 1 < j) : gen S i * gen S j = gen S j * gen S i := by
  have he : S.IsHom (i + 2) (i + 2) (gen S i) :=
    ((Canon.StrandShift.isHom_cup S).mul (Canon.StrandShift.isHom_cap S)).sh i
  exact he.comm (S.cup * S.cap) (j := j - (i + 2)) (by omega) (by omega)

/-- The generators satisfy the relations of the Temperley–Lieb algebras, so that these algebras map
to the algebra with the strand shift. -/
theorem exists_tlHom (n : ℕ) : ∃ f : TL K δ n →ₐ[K] A,
    ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen K δ i hi) = gen S i :=
  TL.exists_algHom_of_relations (gen S) (fun i _ => gen_mul_self S i)
    (fun _ _ _ _ h => gen_mul_gen_mul_gen S h) (fun _ _ _ _ h => gen_mul_gen_comm S h)

/-- The homomorphism from the official Temperley–Lieb algebra on `n` strands to an algebra with a
strand shift that sends each generator to the cap and the cup at its place. -/
def tlHom (n : ℕ) : TL K δ n →ₐ[K] A := (exists_tlHom S n).choose

/-- The homomorphism on the generators, which determine it. -/
@[simp] theorem tlHom_gen {n i : ℕ} (hi : i + 1 < n) : tlHom S n (TL.gen K δ i hi) = gen S i :=
  (exists_tlHom S n).choose_spec i hi

/-- A strand added on the right does not change the image. -/
theorem tlHom_addStrand (n : ℕ) (x : TL K δ n) :
    tlHom S (n + 1) (TL.addStrand K δ n x) = tlHom S n x := by
  have h : (tlHom S (n + 1)).comp (TL.addStrandHom K δ n) = tlHom S n := by
    refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [AlgHom.comp_apply, TL.addStrandHom_apply, TL.addStrand_gen, tlHom_gen, tlHom_gen]
  exact DFunLike.congr_fun h x

/-- At the loop value `-[2]` the official Jones–Wenzl element on `n` strands goes to the element of
the proofs, for every `n`. -/
theorem tlHom_jonesWenzl (q : Kˣ) (hδ : δ = -Canon.qInt q 2) :
    ∀ n, tlHom S n (jonesWenzl K δ n) = S.projection q n
  | 0 => by rw [jonesWenzl, map_one, S.projection_zero]
  | 1 => by rw [jonesWenzl, map_one, S.projection_one]
  | n + 2 => by
    have hS (k : ℕ) :
        (Polynomial.Chebyshev.S K k).eval δ = (-1) ^ k * Canon.qInt q (k + 1 : ℕ) := by
      rw [hδ, show -Canon.qInt q 2 = -((q : K) + ((q⁻¹ : Kˣ) : K)) by
        simp [Canon.qInt, Canon.qNat, Finset.sum_range_succ], Canon.chebyshevS_eval_neg_eq_qInt]
    have hp : S.projection q (n + 2) = S.projection q (n + 1) +
        (Canon.qInt q (n + 1 : ℕ) / Canon.qInt q (n + 1 + 1 : ℕ)) •
          (S.projection q (n + 1) * gen S n * S.projection q (n + 1)) := rfl
    rw [jonesWenzl, map_sub, map_smul, map_mul, map_mul, tlHom_addStrand, tlHom_gen,
      tlHom_jonesWenzl q hδ (n + 1), hp, sub_eq_add_neg, ← neg_smul, ← Nat.cast_succ, hS, hS,
      Ring.inverse_eq_inv', mul_inv, ← inv_pow, show (-1 : K)⁻¹ = -1 by norm_num,
      div_eq_mul_inv, pow_succ]
    have h1 : (-1 : K) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    refine congrArg (fun c => S.projection q (n + 1) + c • _) ?_
    linear_combination Canon.qInt q (n + 1 : ℕ) * (Canon.qInt q (n + 1 + 1 : ℕ))⁻¹ * h1

/-- The official Jones–Wenzl elements go to the elements of the proofs exactly when the loop value
is `-[2]`. -/
theorem forall_tlHom_jonesWenzl_iff [Nontrivial A] (q : Kˣ) :
    (∀ n, tlHom S n (jonesWenzl K δ n) = S.projection q n) ↔ δ = -Canon.qInt q 2 := by
  refine ⟨fun h => ?_, fun hδ => tlHom_jonesWenzl S q hδ⟩
  have hne : gen S 0 ≠ 0 := fun h0 => one_ne_zero (α := A) (by
    calc (1 : A) = S.shift S.cap * S.cup * (S.cap * S.shift S.cup) := by
          rw [S.shift_cap_mul_cup, S.cap_mul_shift_cup, one_mul]
      _ = S.shift S.cap * gen S 0 * S.shift S.cup := by
          simp only [gen, S.sh_zero, mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul])
  have h2 := h 2
  have hp : S.projection q 2 = S.projection q 1 +
      (Canon.qInt q (1 : ℕ) / Canon.qInt q (1 + 1 : ℕ)) •
        (S.projection q 1 * gen S 0 * S.projection q 1) := rfl
  rw [jonesWenzl, map_sub, map_smul, map_mul, map_mul, tlHom_addStrand, tlHom_gen, jonesWenzl,
    map_one, hp, S.projection_one, sub_eq_add_neg, ← neg_smul] at h2
  have h3 : -δ⁻¹ = Canon.qInt q 1 / Canon.qInt q 2 := smul_left_injective K hne
    (show -δ⁻¹ • gen S 0 = _ • gen S 0 by rw [neg_smul]; simpa using h2)
  rw [show Canon.qInt q 1 = 1 by simp [Canon.qInt, Canon.qNat], one_div, ← inv_neg] at h3
  exact neg_eq_iff_eq_neg.1 (inv_injective h3)

end Published2.Links.StrandShift
