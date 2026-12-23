import Canon.Lemmas.LieSuper.Duflo.DufloMap

/-!
# The logarithm of a Duflo-type function on `S(g × g)`

For a power series `a` in one variable, `LieSuper.Duflo.dufloLogOf g a` is the functional
`x ↦ ∑_{n ≥ 1} aₙ str ((ad x)ⁿ)` on `S(g)`. Composed with the projections and with the sum
`S(g × g) → S(g)` it is the value of the evaluation `τ` of cyclic words at the classes of
`a(x₀)`, `a(x₁)` and `a(x₀ + x₁)` (`dufloLogOf_comp_proj`, `dufloLogOf_comp_addMap`): both sides
are, on the component of degree `n ≥ 1`, `aₙ` times the supertrace of the `n`-th convolution
power of `ad ∘ p`.
-/

open Finset

namespace LieSuper

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The functional `x ↦ ∑_{n ≥ 1} aₙ str ((ad x)ⁿ)` on `S(g)`, composed with the map
`S(g × g) → S(g)` induced by a linear map `p : g × g → g`, is the supertrace of the value of
`a` minus its constant term at a series `Φ` in two letters, when the value of `Φ` at
`ad ∘ x₀`, `ad ∘ x₁` is `ad ∘ p` on the component of degree one. -/
theorem dufloLogOf_comp_map (a : PowerSeries k) (p : (Fin 2 → L) →ₗ[k] L)
    (hp : ∀ (i : ZMod 2) (x : Fin 2 → L), x ∈ (ab (double g)).part i → p x ∈ (ab g).part i)
    (hb : ∀ x y : Fin 2 → L, p ((ab (double g)).bracket x y) = (ab g).bracket (p x) (p y))
    (Φ : KV.Ass k (Fin 2))
    (hΦ : ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ =
      WithConv.toConv ((g.bracket ∘ₗ p) ∘ₗ linearPart (ab (double g)) (ab_bracket (double g)))) :
    dufloLogOf g a ∘ₗ (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap =
      trEvalLin g (KV.Ass.evalSeries a Φ) := by
  set ξ := ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ with hξ
  have hξ1 : ξ ∈ convDegree (ab (double g)) (ab_bracket (double g)) (Module.End k L) 1 := by
    rw [hΦ]
    exact toConv_comp_linearPart_mem _ _ _
  have hξn : ∀ n, ξ ^ n ∈ convDegree (ab (double g)) (ab_bracket (double g))
      (Module.End k L) n := by
    intro n
    have h := SetLike.pow_mem_graded n hξ1
    rwa [smul_eq_mul, mul_one] at h
  have hpow : ∀ (n : ℕ) (v : Sym₂ g),
      adPow g n (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb v) = (ξ ^ n).ofConv v := by
    intro n v
    have h1 : convComap p hp hb
        (WithConv.toConv (g.bracket ∘ₗ linearPart (ab g) (ab_bracket g))) = ξ := by
      rw [hΦ]
      apply WithConv.ofConv_injective
      ext w : 1
      rw [convComap_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, LinearMap.comp_apply,
        linearPart_map p hp hb (ab_bracket (double g)) (ab_bracket g)]
      rfl
    rw [← h1, ← map_pow, convComap_apply, ← convPow_eq_pow]
    rfl
  have hc0 : KV.Ass.coeff [] (KV.Ass.evalSeries a Φ) = PowerSeries.coeff 0 a := by
    rw [KV.Ass.coeff_evalSeries]
    simp [KV.Ass.coeff_one]
  have hpiece : ∀ n : ℕ, piece (ab (double g)) (ab_bracket (double g)) n
      (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
        (KV.Ass.evalSeries a Φ - algebraMap k _ (KV.Ass.coeff [] (KV.Ass.evalSeries a Φ)))) =
      (if n = 0 then (0 : k) else PowerSeries.coeff n a) • ξ ^ n := by
    intro n
    have e1 : piece (ab (double g)) (ab_bracket (double g)) n
        (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (KV.Ass.evalSeries a Φ)) =
        PowerSeries.coeff n a • ξ ^ n := by
      rw [KV.Ass.evalSeries, piece_ev_sum, Finset.sum_eq_single n]
      · rw [map_smul, map_pow, map_smul, piece_of_mem _ _ (hξn n), if_pos rfl]
      · intro d _ hd
        rw [map_smul, map_pow, map_smul, piece_of_mem _ _ (hξn d), if_neg (Ne.symm hd),
          smul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    rw [map_sub, map_sub, e1, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      piece_one, hc0]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, if_pos rfl, pow_zero, sub_self, zero_smul]
    · rw [if_neg hn, if_neg hn, smul_zero, sub_zero]
  have key : ∀ (n : ℕ) (c : Sym₂ g),
      (dufloLogOf g a ∘ₗ (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap)
        (degreeComp (ab (double g)) (ab_bracket (double g)) n c) =
      trEvalLin g (KV.Ass.evalSeries a Φ)
        (degreeComp (ab (double g)) (ab_bracket (double g)) n c) := by
    intro n c
    have hR : trEvalLin g (KV.Ass.evalSeries a Φ)
        (degreeComp (ab (double g)) (ab_bracket (double g)) n c) =
        g.supertrace ((piece (ab (double g)) (ab_bracket (double g)) n
          (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
            (KV.Ass.evalSeries a Φ -
              algebraMap k _ (KV.Ass.coeff [] (KV.Ass.evalSeries a Φ))))).ofConv c) := rfl
    rw [hR, hpiece, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ← degreeComp_map p hp hb (ab_bracket (double g)) (ab_bracket g), dufloLogOf,
      byDegree_degreeComp, LinearMap.smul_apply, LinearMap.comp_apply,
      degreeComp_map p hp hb (ab_bracket (double g)) (ab_bracket g), hpow, WithConv.ofConv_smul,
      LinearMap.smul_apply, map_smul, ← piece_apply, piece_of_mem _ _ (hξn n), if_pos rfl]
  ext c
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab (double g)) (ab_bracket (double g)) c
  rw [← sum_degreeComp (ab (double g)) (ab_bracket (double g)) c hN, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => key n c

/-- D. `J_a` vanishes on the odd part of `S(g)`. -/
theorem dufloSqrtOf_apply_of_mem_part_one (a : PowerSeries k) {c : Sym g}
    (hc : c ∈ part (ab g) 1) : dufloSqrtOf g a c = 0 :=
  cexp_apply_of_mem_part_one (fun _ hv => byDegree_smul_supertrace_adPow_of_mem_part_one g
    (fun n => if n = 0 then (0 : k) else PowerSeries.coeff n a) hv) hc

variable [FiniteDimensional k L]

/-- The logarithm `L_a` of the Duflo-type functional composed with the `i`-th projection is the
value of `τ` at the class of `a(x_i)`: `L_a ∘ p_i = τ (tr a(x_i))`. -/
theorem dufloLogOf_comp_proj (a : PowerSeries k) (i : Fin 2) :
    dufloLogOf g a ∘ₗ (proj g i).toLinearMap =
      trEval g (KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen i))) := by
  rw [trEval_mk]
  refine dufloLogOf_comp_map g a (coord i) _ _ (KV.Ass.gen i) ?_
  rw [ev_gen]
  rfl

/-- The logarithm `L_a` of the Duflo-type functional composed with the sum map is the value of
`τ` at the class of `a(x₀ + x₁)`: `L_a ∘ m = τ (tr a(x + y))`. -/
theorem dufloLogOf_comp_addMap (a : PowerSeries k) :
    dufloLogOf g a ∘ₗ (addMap g).toLinearMap =
      trEval g (KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen 0 + KV.Ass.gen 1))) := by
  rw [trEval_mk]
  refine dufloLogOf_comp_map g a (coord 0 + coord 1) _ _ (KV.Ass.gen 0 + KV.Ass.gen 1) ?_
  rw [map_add, ev_gen, ev_gen, LinearMap.comp_add, LinearMap.add_comp, WithConv.toConv_add]
  rfl

end Duflo

end LieSuper
