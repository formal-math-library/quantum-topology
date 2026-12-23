import Canon.Lemmas.Kontsevich.MilnorFiniteType.CubeDegree
import Canon.Published2.BooleanCube

/-!
# Functions of bounded degree on the Boolean cube

For the proofs a function on the cube `{0, 1}^k` has degree at most `d` when it is a combination of
functions each of which depends on at most `d` coordinates.  The official notion asks for a
polynomial of total degree at most `d` that restricts to the function.  They are the same.

## Main results

* `Published2.Links.BooleanCube.degreeLE_eq`
-/

open MvPolynomial

namespace Published2.Links.BooleanCube

/-- A function that depends on the coordinates in `S` is the restriction of a polynomial whose total
degree is at most the size of `S`. -/
theorem exists_polynomial {ι R : Type*} [DecidableEq ι] [CommRing R] (S : Finset ι) :
    ∀ f : (ι → Bool) → R, DependsOn f (S : Set ι) → ∃ p : MvPolynomial ι R,
      p.totalDegree ≤ S.card ∧ ∀ x : ι → Bool, eval (fun i => if x i then 1 else 0) p = f x := by
  induction S using Finset.induction with
  | empty =>
    exact fun f hf => ⟨C (f default), by simp, fun x => by simpa using hf fun i hi => by simp at hi⟩
  | insert i S hi ih =>
    intro f hf
    have h (b : Bool) : DependsOn (fun x => f (Function.update x i b)) (S : Set ι) := by
      refine fun x y hxy => hf fun j hj => ?_
      by_cases hji : j = i
      · simp [hji]
      · simp_all
    obtain ⟨p, hp, hp'⟩ := ih _ (h true)
    obtain ⟨q, hq, hq'⟩ := ih _ (h false)
    refine ⟨q + X i * (p - q), ?_, fun x => ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      have hX : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans_eq (by simp)
      have := totalDegree_add q (X i * (p - q))
      have := totalDegree_mul (X i) (p - q)
      have := totalDegree_sub p q
      omega
    · simp only [map_add, map_mul, map_sub, eval_X, hp', hq']
      cases hx : x i
      · simp [← hx]
      · simp [← hx]

/-- **The degree of functions on the Boolean cube.**  In every dimension `k`, for every commutative
ring `R` and for every `d`, the combinations of the functions that depend on at most `d` coordinates
are the functions of degree at most `d` in the official sense. -/
theorem degreeLE_eq (k : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    CubeFunction.degreeLE k R d = BooleanCube.degreeLE (Fin k) R d := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro f ⟨S, hS, hf⟩
    obtain ⟨p, hp, hpf⟩ := exists_polynomial S f hf
    exact ⟨p, (mem_restrictTotalDegree _ _ _).2 (hp.trans hS), funext hpf⟩
  · rw [BooleanCube.degreeLE, restrictTotalDegree, restrictSupport_eq_span, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨m.support, ?_, fun x y h => ?_⟩
    · simpa using (Finset.card_nsmul_le_sum m.support m 1 fun i hi =>
        Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)).trans hm
    · change eval _ (monomial m 1) = eval _ (monomial m 1)
      rw [eval_monomial, eval_monomial]
      exact congr(1 * $(Finset.prod_congr rfl fun i hi => by simp only [h i hi]))

end Published2.Links.BooleanCube
