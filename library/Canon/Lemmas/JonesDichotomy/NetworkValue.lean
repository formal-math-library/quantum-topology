import Canon.Lemmas.JonesApproximation.EncodedPlat
import Canon.Lemmas.JonesDichotomy.CodeNetwork
import Canon.Lemmas.JonesDichotomy.NetworkPolynomial
import Canon.Lemmas.JonesDichotomy.Scalars
import Canon.Lemmas.JonesDichotomy.SitePolynomial

/-!
# The polynomials of the network of a formula

The reduction of a counting problem to the values of the Jones polynomial at a point that is no
root of unity reads the number of satisfying assignments of a formula off two interpolations. The
network of the formula (`JonesDichotomy.cnfNet`) is a word of sites, and the entry of its matrix
at the zero word is a polynomial `p` in four variables whose value at the point
`JonesDichotomy.targets` is a monomial (`JonesDichotomy.netScalar`) times the number of
satisfying assignments. At a point `k` of the grid the sites are braids, and replacing every
letter of the wrong sign by `4 j + 3` letters of the other sign gives an alternating braid whose
plat closure has, up to known factors, the value at `(z⁸) ^ j` of a polynomial `q k` in one
variable; the value of `q k` at `z⁻⁸` is the value of `p` at the point `k` of the grid.

This file puts the factors together, for one formula and a unit `s` of any field with a map to
`ℂ` under which its image is no root of unity.

## Main statements

* `JonesDichotomy.exists_network_polynomials`: the polynomials `p` and `q k` of the network of a
  formula, divided by the monomial of the network: their degrees, the value of `p` at
  `JonesDichotomy.targets`, and the values of `q k` as images of values of the Jones polynomial
  of plat closures of alternating braid words.
-/

namespace JonesDichotomy

open Complexity JonesApproximation JonesCounting JonesRep.Generic LinkPoly LaurentPolynomial

/-- Let `s` be a unit of a field `K` whose image `z` under `φ : K →+* ℂ` is no root of unity,
`δ = -s - s⁻¹`, and let `Φ` be a formula on `V ≥ 1` variables, with `B` blocks and the site word
`W` of its network. There are a polynomial `p` in four variables and polynomials `q k` in one
variable over `ℂ` such that: the degree of `p` in the variable `v` is at most `siteDeg v W`; the
value of `p` at the image of `targets δ` is the number of satisfying assignments of `Φ`; `q k`
has degree at most the number of letters of the wrong sign of `realNat k W`, its value at `z⁻⁸`
is the value of `p` at `X v = (z⁴) ^ k v`, and its value at `(z⁸) ^ j` is the image of
`(netScalar δ V Φ)⁻¹ * innerScalar s k W * (platScalar s (2 B) (natWord w))⁻¹` times the value
at `t ^ (1 / 2) = s` of the Jones polynomial of the oriented plat closure of any braid word `w`
on `2 (2 B)` strands whose strands come back to their positions and whose letters are those of
`altWordNat (j + 1) (realNat k W)`. -/
theorem exists_network_polynomials {K : Type*} [Field K] (φ : K →+* ℂ) (s : Kˣ)
    (hz : ∀ m : ℕ, 0 < m → φ s ^ m ≠ 1) {V : ℕ} (hV : 0 < V) {Φ : CNF}
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    ∃ (p : MvPolynomial (Fin 4) ℂ) (q : (Fin 4 → ℕ) → Polynomial ℂ),
      (∀ v, p.degreeOf v ≤ siteDeg v (netSites (cnfNet V Φ).1 (cnfNet V Φ).2)) ∧
      MvPolynomial.eval (fun v => φ (targets (-(s : K) - (s : K)⁻¹) v)) p = (numSat V Φ : ℂ) ∧
      ∀ k : Fin 4 → ℕ,
        (q k).natDegree ≤ wrongCount (realNat k (netSites (cnfNet V Φ).1 (cnfNet V Φ).2)) ∧
        (q k).eval (φ ((s : K) ^ 8)⁻¹) =
          MvPolynomial.eval (fun v => φ ((s : K) ^ 4) ^ k v) p ∧
        ∀ (j : ℕ) (w : List (Fin (2 * (2 * (cnfNet V Φ).1) - 1) × Bool))
          (h : Braid.platPerm (w.map fun x => x.1.val) = 1),
          natWord w = altWordNat (j + 1) (realNat k (netSites (cnfNet V Φ).1 (cnfNet V Φ).2)) →
          φ ((netScalar (-(s : K) - (s : K)⁻¹) V Φ)⁻¹ *
              innerScalar (s : K) k (netSites (cnfNet V Φ).1 (cnfNet V Φ).2) *
              (platScalar (s : K) (2 * (cnfNet V Φ).1) (natWord w))⁻¹ *
              eval₂ (Int.castRingHom K) s
                (jones (Braid.platClosure (2 * (cnfNet V Φ).1) w) (Braid.platOrientation w h))) =
            (q k).eval (φ ((s : K) ^ 8) ^ j) := by
  -- the image `z` of `s`, and what its being no root of unity gives for `δ' = -z - z⁻¹`
  set z : ℂ := φ s
  have hz0 : z ≠ 0 := (Units.map (φ : K →* ℂ) s).ne_zero
  have hz2 : z ^ 2 ≠ -1 := fun h2 => hz 4 (by norm_num) (by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
    norm_num)
  have hδ : φ (-(s : K) - (s : K)⁻¹) = -z - z⁻¹ := by
    rw [map_sub, map_neg, map_inv₀]
  have hδ0 : -z - z⁻¹ ≠ 0 := by
    intro h0
    refine hz2 ?_
    field_simp at h0
    linear_combination -h0
  have hδ1 : (-z - z⁻¹) ^ 2 - 1 ≠ 0 := by
    intro h1
    refine hz 6 (by norm_num) ?_
    field_simp at h1
    linear_combination (z ^ 2 - 1) * h1
  have hδ2 : (-z - z⁻¹) ^ 2 - 2 ≠ 0 := by
    intro h2
    refine hz 8 (by norm_num) ?_
    field_simp at h2
    linear_combination (z ^ 4 - 1) * h2
  have hS : netScalar (-z - z⁻¹) V Φ ≠ 0 := netScalar_ne_zero hδ0 hδ1 hδ2 V Φ
  -- the polynomials of the network, at the level `4 B + 1` and the zigzag walk
  have hB : 1 ≤ (cnfNet V Φ).1 := by
    change 1 ≤ V + 2 * Φ.flatten.length + Φ.length
    omega
  have h4 : 4 ≤ 4 * (cnfNet V Φ).1 + 1 := by omega
  obtain ⟨p₀, q₀, hdeg, hval, hq⟩ := exists_interpolation_polynomials hz0 hz h4
    (Nat.lt_succ_self _) (cnfNet V Φ).2 (lt_of_mem_cnfNet hΦ)
    (show 2 * (2 * (cnfNet V Φ).1) = 4 * (cnfNet V Φ).1 by omega)
    (zigzag (4 * (cnfNet V Φ).1 + 1) (2 * (cnfNet V Φ).1) (by omega))
    (fun i => vertex_zigzag_eq_vertex_codeWalk h4 (cnfNet V Φ).1 i)
  -- both are divided by the monomial of the network
  refine ⟨MvPolynomial.C (netScalar (-z - z⁻¹) V Φ)⁻¹ * p₀,
    fun k => Polynomial.C (netScalar (-z - z⁻¹) V Φ)⁻¹ * q₀ k, fun v => ?_, ?_, fun k => ?_⟩
  · exact (MvPolynomial.degreeOf_C_mul_le p₀ v _).trans (hdeg v)
  · have htar : (fun v => φ (targets (-(s : K) - (s : K)⁻¹) v)) = targets (-z - z⁻¹) := by
      funext v
      rw [← hδ]
      fin_cases v <;> simp [targets]
    rw [htar, map_mul, MvPolynomial.eval_C, hval, netMatrix_cnfNet _ hδ0 hδ1 V Φ hΦ,
      ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
  · obtain ⟨hk1, hk2, hk3⟩ := hq k
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hk1, ?_, fun j w h hw => ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul, MvPolynomial.eval_C, map_inv₀,
        map_pow, hk2, map_pow]
    · -- the plat formula in the normal form; the factor of the plat formula cancels
      have hp : platScalar z (2 * (cnfNet V Φ).1) (natWord w) ≠ 0 :=
        platScalar_ne_zero hz0 hz2 _ _
      rw [Polynomial.eval_mul, Polynomial.eval_C, map_pow, ← hk3 j, ← hw, normWordNat_natWord,
        map_mul, map_mul, map_mul, map_inv₀, map_inv₀, map_netScalar, map_innerScalar,
        map_platScalar, hδ,
        map_eval₂_jones_platClosure_eq (r := 4 * (cnfNet V Φ).1 + 1) φ s hz (by omega)
          (by omega) w h, mul_assoc _ _ (_ * _), inv_mul_cancel_left₀ hp, mul_assoc]

end JonesDichotomy
