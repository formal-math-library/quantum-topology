/-
The transferred bracket of free loops is induced by the transferred double bracket.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CompletedLoops
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.KappaIdentities

/-!
# The transferred bracket and the transferred double bracket

The bracket of free loops is the double bracket `κ` of based loops with its two factors multiplied
and made a free loop.  An expansion transfers `κ` to an operation on series and the bracket to one
on series of cyclic words, and these are related in the same way: the coefficient of the bracket at
a cyclic word is the sum of those of the double bracket at all cuts of its words into two.

## Main results

* `FurtherTheory.carriesBracket_cyclicClass`
-/

open KV GradedCompletion GoldmanTuraev

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The linear terms of a group-like expansion at the standard loops are the letters. -/
theorem IsGroupLikeExpansion.coeff_singleton (h : IsGroupLikeExpansion γ θ) (i j : Fin n) :
    Ass.coeff [j] (θ (γ i)) = if i = j then 1 else 0 := by
  have e := h.2.2 (FreeGroup.of i) j
  rwa [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, toAdd_ofAdd] at e

/-- **The transferred bracket is induced by the transferred double bracket**: if the group-like
expansion `θ` carries the bracket of free loops to `B` and the double bracket `κ` to `T`, then the
coefficient of `B |a| |b|` at a cyclic word is the sum of the coefficients of `T a b` at all pairs
of words `u`, `v` with `uv` in the cyclic word. -/
theorem carriesBracket_cyclicClass
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (h : CarriesBracket γ θ f B) {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
    (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
    (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
      Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
    (hof : ∀ i j, κ (γ i) (γ j) =
      if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
      else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
        Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
      else 0)
    {T : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] (List (Fin n) × List (Fin n) → K)}
    (hT : ∀ x y u v, T (θ x) (θ y) (u, v) =
      (κ x y).sum fun gh c => c * (Ass.coeff u (θ gh.1) * Ass.coeff v (θ gh.2)))
    (hdeg : ∀ p q a b, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      (∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) →
        ∀ u v, u.length + v.length + 1 < p + q → T a b (u, v) = 0)
    (a b : Ass K (Fin n)) (c : Cycle (Fin n)) :
    B (Ass.cyclicClass a) (Ass.cyclicClass b) c =
      ∑ w ∈ c.lists.toFinset, ∑ i ∈ Finset.range (w.length + 1), T a b (w.take i, w.drop i) := by
  obtain ⟨hθ, hf, br, e1, e2, e3⟩ := h
  have h1 := coeff_nil_of_exp hθ.1
  have h2 := sub_one_sub_gen_mem hθ.1 (IsGroupLikeExpansion.coeff_singleton hθ)
  obtain ⟨s, hs, hsx⟩ := exists_completedLoops_eq hθ.2.1.1.2 h1 h2 hf a
  obtain ⟨t, ht, hty⟩ := exists_completedLoops_eq hθ.2.1.1.2 h1 h2 hf b
  obtain ⟨x, hx, hsx⟩ := hsx (c.length + 1 + 1)
  obtain ⟨y, hy, hty⟩ := hty (c.length + 1 + 1)
  let R : Ass K (Fin n) →ₗ[K] Ass K (Fin n) →ₗ[K] K := T.compr₂
    (∑ w ∈ c.lists.toFinset, ∑ i ∈ Finset.range (w.length + 1),
      LinearMap.proj (w.take i, w.drop i))
  have hR : ∀ a b, R a b = ∑ w ∈ c.lists.toFinset, ∑ i ∈ Finset.range (w.length + 1),
      T a b (w.take i, w.drop i) := fun a b => by
    simp [R, LinearMap.sum_apply]
  have hzero : ∀ p q a b, (∀ w : List (Fin n), w.length < p → Ass.coeff w a = 0) →
      (∀ w : List (Fin n), w.length < q → Ass.coeff w b = 0) → c.length + 1 < p + q →
        R a b = 0 := fun p q a b ha hb hc => by
    rw [hR]
    refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun i hi => ?_
    have hw' : w.length = c.length := by
      rw [← Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw), Cycle.length_coe]
    rw [Finset.mem_range] at hi
    exact hdeg p q a b ha hb _ _ (by rw [List.length_take, List.length_drop]; omega)
  have hloops : ∀ x y : P.Pi, extendLoops f (curveBracket K P (Finsupp.single (P.classOf x) 1)
      (Finsupp.single (P.classOf y) 1)) c = R (θ x) (θ y) := fun x y => by
    rw [hR, curveBracket_kappa hθ.2.1 hl hr hof]
    simp only [hT]
    generalize κ x y = m
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' hm hm' =>
      rw [Finsupp.mapDomain_add, map_add, Pi.add_apply, hm, hm', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
    | single q r =>
      rw [Finsupp.mapDomain_single, extendLoops, Finsupp.linearCombination_single, hf,
        Pi.smul_apply, smul_eq_mul, Ass.cyclicClass_apply, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Ass.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_single_index (zero_mul _)]
  have hall : ∀ x y : MonoidAlgebra K P.Pi, extendLoops f (curveBracket K P
      (Finsupp.mapDomain P.classOf x.coeff) (Finsupp.mapDomain P.classOf y.coeff)) c =
        R (MonoidAlgebra.lift K _ P.Pi θ x) (MonoidAlgebra.lift K _ P.Pi θ y) := fun x y => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' =>
      rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, LinearMap.add_apply, map_add,
        Pi.add_apply, hx, hx', map_add, map_add, LinearMap.add_apply]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' =>
        rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, map_add, Pi.add_apply, hy,
          hy', map_add, map_add]
      | single g' r' =>
        rw [← MonoidAlgebra.smul_of, ← MonoidAlgebra.smul_of]
        simp only [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, map_smul,
          LinearMap.smul_apply, Pi.smul_apply, MonoidAlgebra.lift_of]
        rw [← hloops]
        simp
  have hmem : br s t - filtrationCompletion.of (loopFiltration K P) (curveBracket K P
      (Finsupp.mapDomain P.classOf x.coeff) (Finsupp.mapDomain P.classOf y.coeff)) ∈
        filtrationCompletion.filtration (loopFiltration K P) (c.length + 1) := by
    have h3 := e2 _ _ _ _ hsx (mem_filtration_zero t)
    have h4 := e2 _ _ _ _ (mem_filtration_zero (filtrationCompletion.of (loopFiltration K P)
      (Finsupp.mapDomain P.classOf x.coeff))) hty
    rw [add_zero, Nat.add_sub_cancel, map_sub, LinearMap.sub_apply] at h3
    rw [zero_add, Nat.add_sub_cancel, map_sub] at h4
    have := add_mem h3 h4
    rwa [sub_add_sub_cancel, e1] at this
  have hnil := fun (a : Ass K (Fin n)) (w : List (Fin n)) (hw : w.length < 0) =>
    show Ass.coeff w a = 0 from absurd hw (Nat.not_lt_zero _)
  have d1 := hzero _ 0 _ b (Ass.mem_degreeGE_iff_coeff.1 hx) (hnil b) (by omega)
  have d2 := hzero 0 _ (MonoidAlgebra.lift K _ P.Pi θ x) _ (hnil _)
    (Ass.mem_degreeGE_iff_coeff.1 hy) (by omega)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at d1
  rw [map_sub, sub_eq_zero] at d2
  rw [← hR, ← hs, ← ht, ← e3, completedLoops_eq_of_sub_mem hf h1 hmem c.length.lt_succ_self, hall,
    d1, d2]

end FurtherTheory

end
