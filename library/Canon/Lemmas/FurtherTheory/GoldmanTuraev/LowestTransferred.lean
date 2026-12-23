/-
The lowest parts of the transferred double bracket and self-intersection map.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.TransferredKappa

/-!
# The lowest parts of the transferred operations

The transferred double bracket of two letters and the transferred self-intersection map of a product
of two letters start in degree one, and their parts of this degree are the same for all group-like
expansions: `1 ⊗ xᵢ - xᵢ ⊗ 1` for twice the letter `xᵢ`, zero for two different letters.

## Main results

* `FurtherTheory.transferredKappa_gen`, `FurtherTheory.transferredMu_gen_mul_gen`
-/

open KV GradedCompletion
open GoldmanTuraev (PlanarSurface)

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} (hexp : ∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u)
  (hlin : ∀ i j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0)
  {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)

omit [CharZero K] in
include hl in
/-- The double bracket of the trivial loop with a loop is zero. -/
theorem kappa_one_left (y : P.Pi) : κ 1 y = 0 := by
  have e := hl 1 1 y
  simp only [mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id,
    left_eq_add] at e
  exact e

omit [CharZero K] in
include hr in
/-- The double bracket of a loop with the trivial loop is zero. -/
theorem kappa_one_right (x : P.Pi) : κ x 1 = 0 := by
  have e := hr x 1 1
  simp only [mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id,
    left_eq_add] at e
  exact e

/-- The linear terms of the value at a product of two standard loops. -/
theorem coeff_singleton_mul (hexp : ∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u)
    (hlin : ∀ i j, Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0) (i j k : Fin n) :
    Ass.coeff [k] (θ (γ i * γ j)) = (if i = k then 1 else 0) + if j = k then 1 else 0 := by
  rw [map_mul, Ass.coeff_mul]
  simp [Finset.sum_range_succ, coeff_nil_of_exp hexp, hlin, add_comm]

include hexp hlin hof in
/-- The linear terms of the double bracket of two standard loops. -/
theorem sum_kappa_of (i j k : Fin n) :
    ((κ (γ i) (γ j)).sum fun gh c => c * (Ass.coeff [] (θ gh.1) * Ass.coeff [k] (θ gh.2))) =
        (if i = j ∧ i = k then 1 else 0) ∧
      ((κ (γ i) (γ j)).sum fun gh c => c * (Ass.coeff [k] (θ gh.1) * Ass.coeff [] (θ gh.2))) =
        if i = j ∧ i = k then -1 else 0 := by
  have h1 := coeff_nil_of_exp hexp
  have h2 := coeff_singleton_mul hexp hlin
  have h0 : Ass.coeff [k] (θ 1) = 0 := by rw [map_one, Ass.coeff_one, if_neg (List.cons_ne_nil _ _)]
  have hs : ∀ (F : P.Pi × P.Pi → K) (m m' : P.Pi × P.Pi →₀ K),
      ((m - m').sum fun q r => r * F q) = (m.sum fun q r => r * F q) - m'.sum fun q r => r * F q :=
    fun F m m' => Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _
  have ha : ∀ (F : P.Pi × P.Pi → K) (m m' : P.Pi × P.Pi →₀ K),
      ((m + m').sum fun q r => r * F q) = (m.sum fun q r => r * F q) + m'.sum fun q r => r * F q :=
    fun F m m' => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  have hg : ∀ (F : P.Pi × P.Pi → K) q, ((Finsupp.single q (1 : K)).sum fun q r => r * F q) = F q :=
    fun F q => (Finsupp.sum_single_index (zero_mul _)).trans (one_mul _)
  have hsum : ∀ F : P.Pi × P.Pi → K, ((κ (γ i) (γ j)).sum fun q r => r * F q) =
      if i = j then F (1, γ i * γ i) - F (γ i, γ i)
      else if j < i then F (1, γ i * γ j) + F (γ j * γ i, 1) - F (γ i, γ j) - F (γ j, γ i)
      else 0 := fun F => by
    rw [hof]
    split_ifs
    · rw [hs, hg, hg]
    · rw [hs, hs, ha, hg, hg, hg, hg]
    · exact Finsupp.sum_zero_index
  refine ⟨(hsum fun q => Ass.coeff [] (θ q.1) * Ass.coeff [k] (θ q.2)).trans ?_,
    (hsum fun q => Ass.coeff [k] (θ q.1) * Ass.coeff [] (θ q.2)).trans ?_⟩
  · simp only [h1, h2, h0, hlin, one_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, false_and, if_false]
      split_ifs <;> ring
  · simp only [h1, h2, h0, hlin, mul_one]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp only [hij, false_and, if_false]
      split_ifs <;> ring

include hexp hlin hl hr hof in
/-- **The lowest part of the transferred double bracket**: on the letters `xᵢ`, `xⱼ` it is
`1 ⊗ xᵢ - xᵢ ⊗ 1` for `i = j` and zero otherwise. -/
theorem transferredKappa_gen
    {T : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)}
    (hT : ∀ x y u v, T (θ x) (θ y) (u, v) =
      (κ x y).sum fun gh c => c * (Ass.coeff u (θ gh.1) * Ass.coeff v (θ gh.2)))
    (hdeg : ∀ p q a b, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      (∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) →
        ∀ u v, u.length + v.length + 1 < p + q → T a b (u, v) = 0) (i j k : Fin n) :
    T (Ass.gen i) (Ass.gen j) ([], []) = 0 ∧
      T (Ass.gen i) (Ass.gen j) ([], [k]) = (if i = j ∧ i = k then 1 else 0) ∧
      T (Ass.gen i) (Ass.gen j) ([k], []) = if i = j ∧ i = k then -1 else 0 := by
  have hgen : ∀ i, ∀ w : List (Fin n), w.length < 1 → Ass.coeff w (Ass.gen (K := K) i) = 0 :=
    fun i => Ass.mem_degreeGE_iff_coeff.1 (Ass.gen_mem_degreeGE_one i)
  have hrest : ∀ i, ∀ w : List (Fin n), w.length < 2 →
      Ass.coeff w (θ (γ i) - θ 1 - Ass.gen i) = 0 := fun i => by
    rw [map_one]
    exact Ass.mem_degreeGE_iff_coeff.1 (sub_one_sub_gen_mem hexp hlin i)
  have hone : ∀ i, ∀ w : List (Fin n), w.length < 1 → Ass.coeff w (θ (γ i) - θ 1) = 0 :=
    fun i w hw => by
      have h := hrest i w (by omega)
      rwa [map_sub, hgen i w hw, sub_zero] at h
  have key : ∀ u v : List (Fin n), u.length + v.length = 1 → T (Ass.gen i) (Ass.gen j) (u, v) =
      (κ (γ i) (γ j)).sum fun gh c => c * (Ass.coeff u (θ gh.1) * Ass.coeff v (θ gh.2)) :=
    fun u v h => by
    have e1 := hdeg 2 1 _ _ (hrest i) (hgen j) u v (by omega)
    have e2 := hdeg 1 2 _ _ (hone i) (hrest j) u v (by omega)
    have e3 : ∀ y, T (θ 1) (θ y) (u, v) = 0 := fun y => by
      rw [hT, kappa_one_left hl, Finsupp.sum_zero_index]
    have e4 : ∀ x, T (θ x) (θ 1) (u, v) = 0 := fun x => by
      rw [hT, kappa_one_right hr, Finsupp.sum_zero_index]
    rw [← hT]
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, e3, e4] at e1 e2
    linear_combination -e1 - e2
  obtain ⟨h1, h2⟩ := sum_kappa_of hexp hlin hof i j k
  exact ⟨hdeg 1 1 _ _ (hgen i) (hgen j) [] [] (by simp), (key [] [k] rfl).trans h1,
    (key [k] [] rfl).trans h2⟩

include hexp hlin hl hof in
/-- **The lowest part of the transferred self-intersection map**: on the product `xᵢxⱼ` it is
`1 ⊗ xᵢ - |xᵢ| ⊗ 1` for `i = j` and zero otherwise. -/
theorem transferredMu_gen_mul_gen
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (hf : ∀ α, f (P.classOf α) = Ass.cyclicClass (θ α))
    {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
    (hμ : ∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
        Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y)) (hμ' : ∀ i, μ (γ i) = 0)
    {T : Ass K (Fin n) →ₗ[K] (Cycle (Fin n) × List (Fin n) → K)}
    (hT : ∀ x c v, T (θ x) (c, v) = (μ x).sum fun q r => r * (f q.1 c * Ass.coeff v (θ q.2)))
    (hdeg : ∀ p a, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      ∀ (c : Cycle (Fin n)) (v : List (Fin n)), c.length + v.length + 1 < p → T a (c, v) = 0)
    (i j k : Fin n) :
    T (Ass.gen i * Ass.gen j) (Cycle.nil, []) = 0 ∧
      T (Ass.gen i * Ass.gen j) (Cycle.nil, [k]) = (if i = j ∧ i = k then 1 else 0) ∧
      T (Ass.gen i * Ass.gen j) (([k] : List (Fin n)), []) = if i = j ∧ i = k then -1 else 0 := by
  have hone : μ 1 = 0 := by
    have e := hμ 1 1
    simp only [mul_one, one_mul, Prod.mk.eta, ← Function.id_def, Finsupp.mapDomain_id,
      kappa_one_left hl, Finsupp.mapDomain_zero, add_zero, left_eq_add] at e
    exact e
  have key : ∀ (c : Cycle (Fin n)) (v : List (Fin n)), c.length + v.length = 1 →
      T (Ass.gen i * Ass.gen j) (c, v) = (κ (γ i) (γ j)).sum fun gh r =>
        r * (Ass.cyclicClass (θ gh.1) c * Ass.coeff v (θ gh.2)) := fun c v h => by
    have hmem : (θ (γ i) - 1) * (θ (γ j) - 1) - Ass.gen i * Ass.gen j ∈
        degreeGE (FreeAlgebra.gradedPart K (Fin n)) 3 := by
      have h2 := sub_one_sub_gen_mem hexp hlin
      have hj := add_mem (Ass.degreeGE_antitone one_le_two (h2 j)) (Ass.gen_mem_degreeGE_one j)
      rw [sub_add_cancel] at hj
      convert add_mem (Ass.mul_mem_degreeGE (m := 2) (n := 1) (h2 i) hj)
        (Ass.mul_mem_degreeGE (m := 1) (n := 2) (Ass.gen_mem_degreeGE_one i) (h2 j)) using 1
      rw [sub_mul _ (Ass.gen i), mul_sub (Ass.gen i) (θ (γ j) - 1), sub_add_sub_cancel]
    have e := hdeg 3 _ (Ass.mem_degreeGE_iff_coeff.1 hmem) c v (by omega)
    have e' : (θ (γ i) - 1) * (θ (γ j) - 1) = θ (γ i * γ j) - θ (γ i) - θ (γ j) + θ 1 := by
      rw [map_mul, map_one, sub_mul, mul_sub, mul_one, one_mul]
      abel
    rw [e', map_sub, map_add, map_sub, map_sub, Pi.sub_apply, Pi.add_apply, Pi.sub_apply,
      Pi.sub_apply, hT, hT, hT, hT, hone, hμ', hμ', hμ, hμ', hμ', Finsupp.mapDomain_zero,
      Finsupp.mapDomain_zero, zero_add, zero_add, Finsupp.sum_zero_index, sub_zero, sub_zero,
      add_zero, sub_eq_zero] at e
    rw [← e, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    simp only [hf]
  obtain ⟨h1, h2⟩ := sum_kappa_of hexp hlin hof i j k
  refine ⟨hdeg 2 _ ?_ _ _ (by simp), (key _ _ (by simp)).trans ?_, (key _ _ (by simp)).trans ?_⟩
  · exact Ass.mem_degreeGE_iff_coeff.1 (Ass.mul_mem_degreeGE (m := 1) (n := 1)
      (Ass.gen_mem_degreeGE_one i) (Ass.gen_mem_degreeGE_one j))
  · simpa [Ass.cyclicClass_apply] using h1
  · simpa [Ass.cyclicClass_apply, List.cyclicPermutations_cons] using h2

end FurtherTheory

end
