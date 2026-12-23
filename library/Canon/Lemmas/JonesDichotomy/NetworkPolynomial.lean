import Canon.Lemmas.JonesApproximation.Reduction
import Canon.Lemmas.JonesDichotomy.AltPolynomial
import Canon.Lemmas.JonesDichotomy.SiteOperators
import Canon.Lemmas.JonesDichotomy.SitePolynomial
import Canon.Lemmas.JonesDichotomy.SiteWordBound

/-!
# The polynomials of a network

For a complex number `z ≠ 0` that is not a root of unity and a list of code operators on `B`
blocks, `JonesRep.Generic.exists_interpolation_polynomials` gives the polynomials that the
two interpolations of the dichotomy of the Jones polynomial use.

* The outer polynomial `p`, in four variables, is the entry of the matrix of polynomials of the
  site word of the network at the code walk of the zero word. Its degrees are bounded by the
  numbers of sites, and at the point `JonesDichotomy.targets` it is the entry of the matrix of
  the network at the zero word.
* At a point `k` of the grid the site word is a braid word, whose normal form in the generic
  path model at `z` is a power of `z` times the matrix of polynomials at `X v = (z⁴) ^ k v`.
  The braid word is made alternating by replacing every letter of the wrong sign by `4 j + 3`
  letters of the other sign; this costs the factor `-z⁻²` for each letter of the wrong sign and
  puts `(z⁸) ^ j` in its place. The inner polynomial `q k`, in one variable, takes at
  `(z⁸) ^ j` the entry of the normal form of the alternating word times
  `JonesDichotomy.innerScalar`, the product of the inverses of these factors, and at `z⁻⁸` the
  value of `p` at `X v = (z⁴) ^ k v`.

## Main definitions

* `JonesDichotomy.innerScalar`: the factor of the inner interpolation.

## Main statements

* `JonesRep.Generic.weight_neg_sub_inv_ne_zero`: the weights of the loop value `-z - z⁻¹` do
  not vanish when `z ≠ 0` is not a root of unity.
* `JonesRep.Generic.exists_interpolation_polynomials`: the polynomials of a network.
-/

namespace JonesDichotomy

/-- The factor of the inner interpolation and of the swaps and full twists of a site word at the
point `k`: `-z²` for each letter of the wrong sign, `z⁻⁸` for each swap and `z⁻¹²` for each
turn of a full twist. -/
def innerScalar {K : Type*} [Field K] (z : K) (k : Fin 4 → ℕ) (W : List Site) : K :=
  (-z ^ 2) ^ JonesRep.Generic.wrongCount (realNat k W) *
    z⁻¹ ^ (8 * swapCount W + 12 * turnCount k W)

end JonesDichotomy

namespace JonesRep.Generic

open Matrix JonesApproximation JonesCounting JonesDichotomy

/-- At a complex number `z ≠ 0` that is not a root of unity the weights of the loop value
`-z - z⁻¹` do not vanish. -/
theorem weight_neg_sub_inv_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    {j : ℕ} (hj : 0 < j) : weight (-z - z⁻¹) j ≠ 0 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  have hc0 : c ≠ 0 := fun h0 => hz0 (by rw [← hc, h0, zero_pow two_ne_zero])
  have hloop : loop (Units.mk0 c hc0)⁻¹ = -z - z⁻¹ := by
    unfold loop
    rw [inv_inv, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hc]
    ring
  rw [← hloop]
  refine weight_loop_ne_zero _ fun h1 => hz (2 * j) (by omega) ?_
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, inv_eq_one] at h1
  rw [← hc, ← pow_mul, ← h1]
  congr 1
  ring

/-- **The polynomials of a network.** Let `z ≠ 0` be a complex number that is not a root of
unity and `ops` a list of code operators on `B` blocks. There are a polynomial `p` in four
variables and polynomials `q k` in one variable such that: the degrees of `p` are bounded by
the numbers of sites of the site word of `ops`; the value of `p` at the point `targets` is the
entry of the matrix of the network at the zero word; and for every point `k` of the grid `q k`
has degree at most the number of letters of the wrong sign of the braid word at `k`, its value
at `z⁻⁸` is the value of `p` at `X v = (z⁴) ^ k v`, and its value at `(z⁸) ^ j` is
`innerScalar` times the entry, at a walk with the vertices of the code walk of the zero word,
of the normal form of the alternating word `altWordNat (j + 1) (realNat k (netSites B ops))`.
Here `p` is the entry of `siteWordPoly` and `q k` is `innerScalar` times the entry of `altPoly`
of the braid word. -/
theorem exists_interpolation_polynomials {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    {r B : ℕ} (h4 : 4 ≤ r) (hr : 4 * B < r) (ops : List CodeOp)
    (hops : ∀ op ∈ ops, op.2.1 < B ∧ (6 ≤ op.1.val → op.2.2 < B ∧ op.2.1 ≠ op.2.2))
    {N : ℕ} (hN : N = 4 * B) (P : Path r N 1)
    (hP : ∀ i, P.vertex i = (codeWalk h4 fun _ : Fin B => false).vertex i) :
    ∃ (p : MvPolynomial (Fin 4) ℂ) (q : (Fin 4 → ℕ) → Polynomial ℂ),
      (∀ v, p.degreeOf v ≤ siteDeg v (netSites B ops)) ∧
      MvPolynomial.eval (targets (-z - z⁻¹)) p =
        netMatrix (-z - z⁻¹) B ops (fun _ => false) (fun _ => false) ∧
      ∀ k : Fin 4 → ℕ,
        (q k).natDegree ≤ wrongCount (realNat k (netSites B ops)) ∧
        (q k).eval (z ^ 8)⁻¹ = MvPolynomial.eval (fun v => (z ^ 4) ^ k v) p ∧
        ∀ j : ℕ, innerScalar z k (netSites B ops) *
            normWordNat z r N 1 (altWordNat (j + 1) (realNat k (netSites B ops))) P P =
          (q k).eval ((z ^ 8) ^ j) := by
  subst hN
  obtain rfl : P = codeWalk h4 fun _ : Fin B => false := Path.ext_vertex fun j _ => hP j
  have hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0 := fun j hj _ =>
    weight_neg_sub_inv_ne_zero hz0 hz hj
  -- the braid words of the network as words on the generators of the braid group
  have hex : ∀ k : Fin 4 → ℕ, ∃ w : List (Fin (4 * B - 1) × Bool),
      natWord w = realNat k (netSites B ops) := fun k =>
    exists_natWord_eq _ (lt_of_mem_realNat_netSites ops hops k)
  choose w hwk using hex
  -- the normal form of the braid word of the network at the point `k`
  have hreal : ∀ k : Fin 4 → ℕ, normWordNat z r (4 * B) 1 (realNat k (netSites B ops)) =
      z ^ (8 * swapCount (netSites B ops) + 12 * turnCount k (netSites B ops)) •
        (siteWordPoly z r (4 * B) 1 (netSites B ops)).map
          ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v) := by
    intro k
    rcases ops with _ | ⟨op, ops⟩
    · have h1 : (1 : Matrix (Path r (4 * B) 1) (Path r (4 * B) 1) (MvPolynomial (Fin 4) ℂ)).map
          ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v) = 1 :=
        Matrix.map_one _ (map_zero _) (map_one _)
      simp [netSites, realNat, normWordNat, swapCount, turnCount, siteWordPoly, h1]
    · have hB := (hops op List.mem_cons_self).1
      exact normWordNat_realNat hz0 (by omega) hr hw k _
  refine ⟨siteWordPoly z r (4 * B) 1 (netSites B ops) (codeWalk h4 fun _ => false)
      (codeWalk h4 fun _ => false),
    fun k => Polynomial.C (innerScalar z k (netSites B ops)) *
      altPoly z r (4 * B) 1 (w k) (codeWalk h4 fun _ => false) (codeWalk h4 fun _ => false),
    fun v => degreeOf_siteWordPoly_le z r (4 * B) 1 v _ _ _,
    siteWordPoly_netSites_apply_codeWalk hz0 h4 hr hw ops hops, fun k => ⟨?_, ?_, fun j => ?_⟩⟩
  · calc (Polynomial.C (innerScalar z k (netSites B ops)) *
          altPoly z r (4 * B) 1 (w k) (codeWalk h4 fun _ => false)
            (codeWalk h4 fun _ => false)).natDegree
        ≤ (altPoly z r (4 * B) 1 (w k) (codeWalk h4 fun _ => false)
            (codeWalk h4 fun _ => false)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ wrongCount (natWord (w k)) := natDegree_altPoly_le z r (4 * B) 1 (w k) _ _
      _ = wrongCount (realNat k (netSites B ops)) := by rw [hwk k]
  · have h1 := congrFun (congrFun (altPoly_map_eval_inv hz0 hr hw (ℓ := 1) (w k))
      (codeWalk h4 fun _ => false)) (codeWalk h4 fun _ => false)
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← normWordNat_natWord, hwk k,
      hreal k, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
    rw [Polynomial.eval_mul, Polynomial.eval_C, h1]
    unfold innerScalar
    have e1 : -z ^ 2 * -z⁻¹ ^ 2 = 1 := by
      field_simp
    have e2 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
    calc (-z ^ 2) ^ wrongCount (realNat k (netSites B ops)) *
            z⁻¹ ^ (8 * swapCount (netSites B ops) + 12 * turnCount k (netSites B ops)) *
          ((-z⁻¹ ^ 2) ^ wrongCount (realNat k (netSites B ops)) *
            (z ^ (8 * swapCount (netSites B ops) + 12 * turnCount k (netSites B ops)) *
              MvPolynomial.eval (fun v => (z ^ 4) ^ k v)
                (siteWordPoly z r (4 * B) 1 (netSites B ops) (codeWalk h4 fun _ => false)
                  (codeWalk h4 fun _ => false))))
        = (-z ^ 2 * -z⁻¹ ^ 2) ^ wrongCount (realNat k (netSites B ops)) *
            (z⁻¹ * z) ^ (8 * swapCount (netSites B ops) + 12 * turnCount k (netSites B ops)) *
              MvPolynomial.eval (fun v => (z ^ 4) ^ k v)
                (siteWordPoly z r (4 * B) 1 (netSites B ops) (codeWalk h4 fun _ => false)
                  (codeWalk h4 fun _ => false)) := by
          rw [mul_pow, mul_pow]
          ring
      _ = _ := by rw [e1, e2, one_pow, one_pow, one_mul, one_mul]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, ← hwk k, ← natWord_altWord, normWordNat_natWord,
      normWordMatrix_altWord hz0 hr hw j (w k), Matrix.map_apply]

end JonesRep.Generic
