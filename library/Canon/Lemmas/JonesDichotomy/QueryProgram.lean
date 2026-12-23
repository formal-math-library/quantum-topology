import Canon.Lemmas.Complexity.NumberField.Lagrange
import Canon.Lemmas.JonesCounting.PlatQuestion
import Canon.Lemmas.JonesDichotomy.NetworkPolynomial
import Canon.Lemmas.JonesDichotomy.Scalars
import Canon.Lemmas.JonesDichotomy.SiteWordBound
import Canon.Lemmas.JonesDichotomy.SiteWordProgram

/-!
# The questions of the reduction at a point that is no root of unity, in polynomial time

For a formula `Φ` in conjunctive normal form on `V` variables, the reduction of counting to the
Jones polynomial at a point that is no root of unity asks for the values of the plat closures
of the braid words `JonesDichotomy.queryWord V Φ k j`: `k` runs over the grid of the four
variables of the site word of the network of the formula, `j` over the nodes of the inner
interpolation. This file defines these words and the factors `JonesDichotomy.queryFactor` that
turn the values into values of polynomials, and shows that the degrees, the factors and the list
of the questions are computed in polynomial time
(`JonesDichotomy.polyTime_siteDeg_querySites`, `JonesDichotomy.polyTime_queryDeg`,
`JonesDichotomy.fieldPolyTime_queryFactor`, `JonesDichotomy.polyTime_queryList`).

A point `k` outside the grid is read as the nearest point of the grid and an index `j` above
the degree as the degree, so that the words are short for every `k` and `j`; on the grid and
below the degree nothing is changed (`JonesDichotomy.queryPoint_eq`,
`JonesDichotomy.queryWord_eq`).
-/

namespace JonesDichotomy

open Complexity JonesApproximation JonesCounting JonesRep.Generic

/-- The site word of the network of a formula on `V` variables. -/
def querySites (V : ℕ) (Φ : CNF) : List Site :=
  netSites (cnfNet V Φ).1 (cnfNet V Φ).2

/-- The point of the grid of the site word of a formula nearest to `k`: each number of `k` is
cut off at the bound of the degree in its variable. -/
def queryPoint (V : ℕ) (Φ : CNF) (k : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun v => min (k v) (siteDeg v (querySites V Φ))

/-- The number of letters of the wrong sign of the braid word of a formula at the point of the
grid nearest to `k`: the degree of the inner interpolation. -/
def queryDeg (V : ℕ) (Φ : CNF) (k : Fin 4 → ℕ) : ℕ :=
  wrongCount (realNat (queryPoint V Φ k) (querySites V Φ))

/-- The braid word of the question `(k, j)` of a formula: the alternating word, with `4 j + 3`
letters for each letter of the wrong sign, of the braid word of the site word at the point of
the grid nearest to `k`; an index `j` above the degree of the inner interpolation is read as
the degree. -/
def queryWord (V : ℕ) (Φ : CNF) (k : Fin 4 → ℕ) (j : ℕ) : List (ℕ × Bool) :=
  altWordNat (min j (queryDeg V Φ k) + 1) (realNat (queryPoint V Φ k) (querySites V Φ))

/-- The factor of the question `(k, j)` of a formula at the number `s`: the inverse of the
monomial of the network, the factor of the inner interpolation, and the inverse of the factor
of the plat formula of the word of the question. -/
def queryFactor {K : Type*} [Field K] (s : K) (V : ℕ) (Φ : CNF) (k : Fin 4 → ℕ) (j : ℕ) : K :=
  (netScalar (-s - s⁻¹) V Φ)⁻¹ * innerScalar s (queryPoint V Φ k) (querySites V Φ) *
    (platScalar s (2 * (cnfNet V Φ).1) (queryWord V Φ k j))⁻¹

/-- A point of the grid is its own nearest point. -/
theorem queryPoint_eq {V : ℕ} {Φ : CNF} {k : Fin 4 → ℕ}
    (hk : ∀ v, k v ≤ siteDeg v (querySites V Φ)) : queryPoint V Φ k = k :=
  funext fun v => min_eq_left (hk v)

/-- At a point of the grid and an index at most the degree, the word of the question is the
alternating word of the braid word at the point. -/
theorem queryWord_eq {V : ℕ} {Φ : CNF} {k : Fin 4 → ℕ}
    (hk : ∀ v, k v ≤ siteDeg v (querySites V Φ)) {j : ℕ} (hj : j ≤ queryDeg V Φ k) :
    queryWord V Φ k j = altWordNat (j + 1) (realNat k (querySites V Φ)) := by
  rw [queryWord, min_eq_left hj, queryPoint_eq hk]

/-- The letters of the alternating word are letters of the word, up to the sign. -/
theorem exists_mem_of_mem_altWordNat {r : ℕ} {W : List (ℕ × Bool)} {a : ℕ × Bool}
    (ha : a ∈ altWordNat r W) : ∃ a' ∈ W, a.1 = a'.1 := by
  obtain ⟨x, hx, hax⟩ := List.mem_flatMap.1 ha
  refine ⟨x, hx, ?_⟩
  split_ifs at hax
  · rw [List.mem_singleton.1 hax]
  · rw [(List.mem_replicate.1 hax).2]

section PolyTime

variable {γ : Type} [PCode γ] {V : γ → ℕ} {Φ : γ → CNF}

/-- The site word of the network of a formula is written in polynomial time, the number of
variables being given in unary. -/
theorem polyTime_querySites (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ) :
    PolyTime fun x => querySites (V x) (Φ x) :=
  polyTime_netSites (polyTime_cnfNet hV hΦ).2 (polyTime_cnfNet hV hΦ).1

/-- The sides of the grid of a formula are computed in unary in polynomial time. -/
theorem polyTime_siteDeg_querySites (hV : PolyTime fun x => List.replicate (V x) ())
    (hΦ : PolyTime Φ) (v : Fin 4) :
    PolyTime fun x => List.replicate (siteDeg v (querySites (V x) (Φ x))) () :=
  polyTime_siteDeg v (polyTime_querySites hV hΦ)

/-- The point of the grid nearest to a point is computed in unary in polynomial time. -/
theorem polyTime_queryPoint (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ)
    (v : Fin 4) :
    PolyTime fun p : γ × (Fin 4 → ℕ) =>
      List.replicate (queryPoint (V p.1) (Φ p.1) p.2 v) () :=
  PolyTime.unaryMin (n := fun p : γ × (Fin 4 → ℕ) => p.2 v)
    (b := fun p => siteDeg v (querySites (V p.1) (Φ p.1)))
    ((polyTime_apply v).comp PolyTime.snd')
    ((polyTime_siteDeg_querySites hV hΦ v).comp PolyTime.fst')

/-- The braid word of the site word of a formula at the point of the grid nearest to a point is
written in polynomial time. -/
theorem polyTime_realNat_queryPoint (hV : PolyTime fun x => List.replicate (V x) ())
    (hΦ : PolyTime Φ) :
    PolyTime fun p : γ × (Fin 4 → ℕ) =>
      realNat (queryPoint (V p.1) (Φ p.1) p.2) (querySites (V p.1) (Φ p.1)) :=
  polyTime_realNat ((polyTime_querySites hV hΦ).comp PolyTime.fst')
    (polyTime_queryPoint hV hΦ)

/-- The degree of the inner interpolation is computed in unary in polynomial time. -/
theorem polyTime_queryDeg (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ) :
    PolyTime fun p : γ × (Fin 4 → ℕ) => List.replicate (queryDeg (V p.1) (Φ p.1) p.2) () :=
  polyTime_wrongCount (polyTime_realNat_queryPoint hV hΦ)

/-- The index of the inner interpolation, cut off at the degree, in unary. -/
theorem polyTime_min_queryDeg (hV : PolyTime fun x => List.replicate (V x) ())
    (hΦ : PolyTime Φ) :
    PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ =>
      List.replicate (min p.2.2 (queryDeg (V p.1) (Φ p.1) p.2.1)) () := by
  have hj : PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ => p.2.2 := PolyTime.snd'.comp PolyTime.snd'
  have hD : PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ =>
      List.replicate (queryDeg (V p.1) (Φ p.1) p.2.1) () :=
    (polyTime_queryDeg hV hΦ).comp (g := fun p : γ × (Fin 4 → ℕ) × ℕ => (p.1, p.2.1))
      (PolyTime.fst'.prodMk (PolyTime.fst'.comp PolyTime.snd'))
  exact hj.unaryMin hD

/-- The word of a question is written in polynomial time. -/
theorem polyTime_queryWord (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ) :
    PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ => queryWord (V p.1) (Φ p.1) p.2.1 p.2.2 :=
  polyTime_altWordNat_succ
    ((polyTime_realNat_queryPoint hV hΦ).comp (g := fun p : γ × (Fin 4 → ℕ) × ℕ => (p.1, p.2.1))
      (PolyTime.fst'.prodMk (PolyTime.fst'.comp PolyTime.snd')))
    (polyTime_min_queryDeg hV hΦ)

/-- The word of a question is written with its letters in unary in polynomial time, when the
variables of the formulas are below their numbers of variables: the letters are generators of
the braid group on `4 B` strands, `B` the number of blocks of the network. -/
theorem polyTime_unaryWord_queryWord (hV : PolyTime fun x => List.replicate (V x) ())
    (hΦ : PolyTime Φ) (hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x) :
    PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ =>
      unaryWord (queryWord (V p.1) (Φ p.1) p.2.1 p.2.2) := by
  have hB : PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ =>
      List.replicate (4 * (cnfNet (V p.1) (Φ p.1)).1) () :=
    (PolyTime.unaryMul (polyTime_const (List.replicate 4 ()))
      ((polyTime_cnfNet hV hΦ).2.comp PolyTime.fst')).congr fun _ => rfl
  refine polyTime_unaryWord_of_le (polyTime_queryWord hV hΦ) hB fun p a ha => ?_
  obtain ⟨a', ha', e⟩ := exists_mem_of_mem_altWordNat ha
  have := lt_of_mem_realNat_netSites (cnfNet (V p.1) (Φ p.1)).2 (lt_of_mem_cnfNet (hlt p.1))
    (queryPoint (V p.1) (Φ p.1) p.2.1) a' ha'
  omega

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The factors of the questions are computed in polynomial time. -/
theorem fieldPolyTime_queryFactor (b : Module.Basis (Fin n) ℚ K) (s : K)
    (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ)
    (hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x) :
    FieldPolyTime b fun p : γ × (Fin 4 → ℕ) × ℕ =>
      queryFactor s (V p.1) (Φ p.1) p.2.1 p.2.2 := by
  have h2B : PolyTime fun p : γ × (Fin 4 → ℕ) × ℕ =>
      List.replicate (2 * (cnfNet (V p.1) (Φ p.1)).1) () :=
    (PolyTime.unaryMul (polyTime_const (List.replicate 2 ()))
      ((polyTime_cnfNet hV hΦ).2.comp PolyTime.fst')).congr fun _ => rfl
  have h₁ : FieldPolyTime b fun p : γ × (Fin 4 → ℕ) × ℕ =>
      (netScalar (-s - s⁻¹) (V p.1) (Φ p.1))⁻¹ :=
    ((fieldPolyTime_netScalar b (-s - s⁻¹) hV hΦ).comp PolyTime.fst').inv
  have h₂ : FieldPolyTime b fun p : γ × (Fin 4 → ℕ) × ℕ =>
      innerScalar s (queryPoint (V p.1) (Φ p.1) p.2.1) (querySites (V p.1) (Φ p.1)) :=
    fieldPolyTime_innerScalar b s ((polyTime_querySites hV hΦ).comp PolyTime.fst')
      fun v => (polyTime_queryPoint hV hΦ v).comp
        (g := fun p : γ × (Fin 4 → ℕ) × ℕ => (p.1, p.2.1))
        (PolyTime.fst'.prodMk (PolyTime.fst'.comp PolyTime.snd'))
  have h₃ : FieldPolyTime b fun p : γ × (Fin 4 → ℕ) × ℕ =>
      (platScalar s (2 * (cnfNet (V p.1) (Φ p.1)).1)
        (queryWord (V p.1) (Φ p.1) p.2.1 p.2.2))⁻¹ :=
    (fieldPolyTime_platScalar b s h2B (polyTime_unaryWord_queryWord hV hΦ hlt)).inv
  exact (h₁.mul h₂).mul h₃

/-- **The questions are written in polynomial time.** The list, along the grid of a formula and
for each point of the grid along the nodes of the inner interpolation, of the numbers and the
bits that write the plat closure of the word of the question. -/
theorem polyTime_queryList (hV : PolyTime fun x => List.replicate (V x) ()) (hΦ : PolyTime Φ) :
    PolyTime fun x =>
      (gridPoints fun v => siteDeg v (querySites (V x) (Φ x))).flatMap fun k =>
        (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j =>
          (platRecordNumbers (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j),
            platBits (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j)) := by
  have h2B : PolyTime fun q : (γ × (Fin 4 → ℕ)) × ℕ =>
      List.replicate (2 * (cnfNet (V q.1.1) (Φ q.1.1)).1) () :=
    (PolyTime.unaryMul (polyTime_const (List.replicate 2 ()))
      ((polyTime_cnfNet hV hΦ).2.comp (PolyTime.fst'.comp PolyTime.fst'))).congr fun _ => rfl
  have hw : PolyTime fun q : (γ × (Fin 4 → ℕ)) × ℕ =>
      queryWord (V q.1.1) (Φ q.1.1) q.1.2 q.2 :=
    (polyTime_queryWord hV hΦ).comp (g := fun q : (γ × (Fin 4 → ℕ)) × ℕ => (q.1.1, q.1.2, q.2))
      ((PolyTime.fst'.comp PolyTime.fst').prodMk
        ((PolyTime.snd'.comp PolyTime.fst').prodMk PolyTime.snd'))
  have hq : PolyTime fun q : (γ × (Fin 4 → ℕ)) × ℕ =>
      (platRecordNumbers (2 * (cnfNet (V q.1.1) (Φ q.1.1)).1)
          (queryWord (V q.1.1) (Φ q.1.1) q.1.2 q.2),
        platBits (2 * (cnfNet (V q.1.1) (Φ q.1.1)).1)
          (queryWord (V q.1.1) (Φ q.1.1) q.1.2 q.2)) :=
    ((polyTime_platRecordNumbers_of h2B hw).prodMk (polyTime_platBits_of h2B hw)).congr
      fun q => by simp only [List.length_replicate]
  have hD' : PolyTime fun p : γ × (Fin 4 → ℕ) =>
      List.replicate (queryDeg (V p.1) (Φ p.1) p.2 + 1) () :=
    ((polyTime_const ()).cons (polyTime_queryDeg hV hΦ)).congr fun p => rfl
  exact PolyTime.flatMap (g := fun x k => (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j =>
      (platRecordNumbers (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j),
        platBits (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j)))
    (PolyTime.map (g := fun (p : γ × (Fin 4 → ℕ)) j =>
      (platRecordNumbers (2 * (cnfNet (V p.1) (Φ p.1)).1) (queryWord (V p.1) (Φ p.1) p.2 j),
        platBits (2 * (cnfNet (V p.1) (Φ p.1)).1) (queryWord (V p.1) (Φ p.1) p.2 j)))
      hq (PolyTime.listRange hD'))
    (PolyTime.gridPoints (polyTime_siteDeg_querySites hV hΦ))

end PolyTime

end JonesDichotomy
