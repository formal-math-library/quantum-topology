import Canon.Lemmas.Hecke.IsOcneanuTrace
import Canon.Lemmas.Links2.Proofs.BMW.MarkovTrace

/-!
# The rules of a Markov trace on the Birman–Murakami–Wenzl algebras

`BWMAlgebra.MarkovRules tg te tr` collects rules for a family `tr` of linear forms with the values
`tg` and `te` at the generators, for all parameters of the algebras.  Over a field there are two
cases, if the skein parameter is a difference `q⁻¹ - q` that is not zero.

* If `te` is not zero, the parameters are those of Tuba and Wenzl and the family is their Markov
  trace, the official `BWMAlgebra.IsMarkovTrace`.
* If `te` is zero, the family is the Ocneanu trace of the Hecke algebras that vanishes at all
  generators.

The equivalence for the parameters of Tuba and Wenzl and the second case need no condition on the
skein parameter.

## Main statements

* `Published2.Links.BMW.markovRules_iff_isMarkovTrace`: the parameters of Tuba and Wenzl.
* `Published2.Links.BMW.markovRules_iff_of_ne_zero`: the rules with a value `te` that is not zero.
* `Published2.Links.BMW.markovRules_zero_iff`: the rules with the value `te = 0`.
-/

namespace Published2.Links.BMW

open BWMAlgebra

section Wenzl

variable {K : Type*} [Field K]

/-- **The rules with the values of Tuba and Wenzl are their Markov trace**, for all parameters `r`
and `q`: the trace property follows from the rules. -/
theorem markovRules_iff_isMarkovTrace (r q : Kˣ) (tr : ∀ n : ℕ, WenzlAlgebra r q n →ₗ[K] K) :
    MarkovRules ((r : K) / loopValue (r : K) q) (1 / loopValue (r : K) q) tr ↔
      IsMarkovTrace r q tr :=
  ⟨fun h => ⟨h.tr_mul_comm, h.tr_one, h.tr_g, h.tr_e, h.tr_mul_mul⟩,
    fun h => markovRules_of_rules h.map_one h.map_g h.map_e h.map_mul_mul⟩

/-- **The rules with a value `te` that is not zero** hold exactly for the Markov trace of Tuba and
Wenzl: the value of a loop is theirs, and so are the values at the generators. -/
theorem markovRules_iff_of_ne_zero {r q : Kˣ} {δ tg te : K} (hq : (q : K)⁻¹ - q ≠ 0) (hte : te ≠ 0)
    (tr : ∀ n : ℕ, BWMAlgebra K r δ ((q : K)⁻¹ - q) n →ₗ[K] K) :
    MarkovRules tg te tr ↔ ∃ hδ : loopValue (r : K) q = δ, tg = r / δ ∧ te = 1 / δ ∧
      IsMarkovTrace r q fun n => tr n ∘ₗ (paramEquiv rfl hδ rfl n).toLinearMap := by
  constructor
  · intro h
    have h1 : ((r⁻¹ : Kˣ) : K) - r - ((q : K)⁻¹ - q) * (δ - 1) = 0 :=
      (mul_eq_zero.1 h.defect_mul_te).resolve_right hte
    have h2 : 1 - δ * te = 0 := (mul_eq_zero.1 h.te_mul).resolve_left hte
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      simp at h2
    have hδ : loopValue (r : K) q = δ := by
      have hq' : (q : K) - (q : K)⁻¹ ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
      rw [Units.val_inv_eq_inv_val] at h1
      rw [loopValue, div_add_one hq', div_eq_iff hq']
      linear_combination -h1
    have hte' : te = 1 / δ := by
      rw [eq_div_iff hδ0]
      linear_combination -h2
    subst hδ
    have htg : tg = r / loopValue (r : K) q := by rw [h.tg_eq, hte', mul_one_div]
    refine ⟨rfl, htg, hte', (markovRules_iff_isMarkovTrace r q _).1 ?_⟩
    rw [htg, hte'] at h
    exact h
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact (markovRules_iff_isMarkovTrace r q tr).2 h

end Wenzl

section Hecke

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The generators of the Hecke algebra with the relation `T ^ 2 = 1 - z T` are units. -/
def heckeUnit {n : ℕ} (i : Fin (n - 1)) : (HeckeAlgebraB R (-z) 1 n)ˣ where
  val := HeckeAlgebraB.T (-z) 1 i
  inv := HeckeAlgebraB.T (-z) 1 i + z • 1
  val_inv := by
    rw [mul_add, mul_smul_comm, mul_one, HeckeAlgebraB.T_mul_self, map_one]
    module
  inv_val := by
    rw [add_mul, smul_mul_assoc, one_mul, HeckeAlgebraB.T_mul_self, map_one]
    module

/-- The quotient map onto the Hecke algebra that kills the cup-caps. -/
def toHecke (n : ℕ) : BWMAlgebra R lam δ z n →ₐ[R] HeckeAlgebraB R (-z) 1 n :=
  lift (G := heckeUnit z) (E := fun _ => 0)
    { e_mul_e := fun _ => by simp
      braid := fun i j h => HeckeAlgebraB.T_braid _ _ i j h.symm
      g_comm := fun i j h => HeckeAlgebraB.T_comm _ _ i j h
      g_e_comm := fun _ _ _ => by simp
      e_comm := fun _ _ _ => rfl
      e_e_e := fun _ _ _ => by simp
      g_g_e := fun _ _ _ => by simp
      e_g_g := fun _ _ _ => by simp
      skein := fun i => by
        change HeckeAlgebraB.T (-z) 1 i - (HeckeAlgebraB.T (-z) 1 i + z • 1) = _
        module
      g_mul_e := fun _ => by simp
      e_mul_g := fun _ => by simp
      e_g_e := fun _ _ _ => by simp }

/-- It sends crossings to the generators. -/
@[simp]
theorem toHecke_g {n : ℕ} (i : Fin (n - 1)) :
    toHecke lam δ z n (g lam δ z i : BWMAlgebra R lam δ z n) = HeckeAlgebraB.T (-z) 1 i :=
  lift_g _ i

/-- It kills the cup-caps. -/
@[simp]
theorem toHecke_e {n : ℕ} (i : Fin (n - 1)) : toHecke lam δ z n (e lam δ z i) = 0 :=
  lift_e _ i

/-- It commutes with the standard maps of the two towers. -/
theorem toHecke_incl {m n : ℕ} (h : m ≤ n) (x : BWMAlgebra R lam δ z m) :
    toHecke lam δ z n (incl lam δ z h x) = HeckeAlgebraB.incl (-z) 1 h (toHecke lam δ z m x) := by
  have key : (toHecke lam δ z n).comp (incl lam δ z h) =
      (HeckeAlgebraB.incl (-z) 1 h).comp (toHecke lam δ z m) :=
    BWMAlgebra.algHom_ext (fun i => by simp [HeckeAlgebraB.incl_T]) fun i => by simp
  exact DFunLike.congr_fun key x

variable {lam δ z}

/-- **The rules with the value `te = 0`** hold exactly for the Ocneanu trace of the Hecke algebras
that vanishes at all generators, over every commutative ring and for all parameters. -/
theorem markovRules_zero_iff (tr : ∀ n : ℕ, BWMAlgebra R lam δ z n →ₗ[R] R) :
    MarkovRules 0 0 tr ↔ ∃ F, HeckeAlgebraB.IsOcneanuTrace (-z) 1 0 F ∧
      ∀ n, tr n = F n ∘ₗ (toHecke lam δ z n).toLinearMap := by
  have key : ∀ {F}, HeckeAlgebraB.IsOcneanuTrace (-z) 1 0 F →
      MarkovRules 0 0 fun n => F n ∘ₗ (toHecke lam δ z n).toLinearMap := fun {F} hF => by
    have hT : ∀ (n : ℕ) (i : Fin (n - 1)), F n (HeckeAlgebraB.T (-z) 1 i) = 0 := fun n i => by
      have hi : i.val + 2 ≤ n := by omega
      have h := hF.apply_incl hi (HeckeAlgebraB.T (-z) 1 (n := i.val + 2) (Fin.last i.val))
      rw [hF.apply_T, HeckeAlgebraB.incl_T] at h
      exact h
    refine ⟨fun n => by simp [hF.map_one], fun n i => by simp [hT], fun n i => by simp,
      fun n A B χ hχ => ?_, by simp, by simp⟩
    rcases hχ with rfl | rfl | rfl
    · simp [toHecke_incl, gLast, hF.markov, hT]
    · simp [toHecke_incl, eLast]
    · simp [toHecke_incl, ← map_mul, hF.apply_incl, hF.map_one]
  constructor
  · intro h
    obtain ⟨F, hF⟩ := HeckeAlgebraB.exists_isOcneanuTrace (-z) 1 (0 : R)
    exact ⟨F, hF, fun n => h.tr_eq (key hF) n⟩
  · rintro ⟨F, hF, h⟩
    rw [funext h]
    exact key hF

end Hecke

end Published2.Links.BMW
