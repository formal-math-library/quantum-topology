/-
The supertrace of the values of noncommutative series at the adjoint action of the two
coordinates of `g × g`: a trace on even convolutions, which evaluates cyclic words.
-/
import Canon.Lemmas.LieSuper.Duflo.Double
import Canon.Lemmas.LieSuper.Duflo.Evaluation
import Canon.Lemmas.LieSuper.Duflo.OddTrace

/-!
# Evaluation of cyclic words on `S(g × g)`

For a Lie superalgebra `g` the maps `ad ∘ x₀`, `ad ∘ x₁ : S(g × g) → End g` are even, so the
values of noncommutative series in two letters at them are even maps, and the supertrace of a
convolution of even maps does not depend on the order of the factors: the coproduct is
cocommutative in the graded sense and the supertrace vanishes on supercommutators.  Hence the
supertrace of the value of a series without constant term depends only on the class of the
series modulo commutators.

* `LieSuper.Duflo.genEnd`: the maps `ad ∘ x₀`, `ad ∘ x₁` on the module of `g × g`.
* `supertrace_convolve_comm`: the supertrace is a trace on convolutions of even maps.
* `ev_genEnd_parityHom`: the values of series at `ad ∘ x₀`, `ad ∘ x₁` are even.
* `supertrace_ev_mul_comm`: the supertrace of the value of `Φ * Ψ` is that of `Ψ * Φ`.
* `LieSuper.Duflo.trEvalLin`, `LieSuper.Duflo.trEval`: the evaluation `τ` of series and of
  cyclic words; `trKer_le_ker_trEvalLin`, `trEval_mk`.
* `trEval_apply_of_mem_part_one`, `trEval_apply_one`: the values of `τ` vanish on the odd part
  of `S(g × g)` and at `1`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The family `ad ∘ x₀`, `ad ∘ x₁` of degree-one maps with values in `End g`. -/
noncomputable def genEnd (i : Fin 2) : (Fin 2 → L) →ₗ[k] Module.End k L :=
  g.bracket ∘ₗ coord i

/-- Evaluation of a noncommutative series under the supertrace: `Φ` goes to the
supertrace of the value of `Φ` minus its constant term at `ad ∘ x₀`, `ad ∘ x₁`. -/
noncomputable def trEvalLin : KV.Ass k (Fin 2) →ₗ[k] Sym₂ g →ₗ[k] k where
  toFun Φ := g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
    (Φ - algebraMap k _ (KV.Ass.coeff [] Φ))).ofConv
  map_add' Φ Ψ := by
    ext c
    simp only [map_add, add_sub_add_comm, LinearMap.comp_apply, LinearMap.add_apply]
    exact map_add g.supertrace _ _
  map_smul' c Φ := by
    ext d
    have h : c • Φ - (algebraMap k (KV.Ass k (Fin 2))) (c • KV.Ass.coeff [] Φ) =
        c • (Φ - algebraMap k _ (KV.Ass.coeff [] Φ)) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_assoc]
    simp only [map_smul, h, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    exact map_smul g.supertrace c _

section Cyclic

omit [CharZero k] in
/-- The supertrace of a product of two endomorphisms of degrees `i` and `j`, the degree being
read off from the commutation with the parity operator: `str (S T) = (-1)^(i j) str (T S)`. -/
theorem supertrace_mul_comm_of_parityOperator_mul {i j : ZMod 2} {S T : Module.End k L}
    (hS : g.parityOperator * S = (-1 : k) ^ i.val • (S * g.parityOperator))
    (hT : g.parityOperator * T = (-1 : k) ^ j.val • (T * g.parityOperator)) :
    g.supertrace (S * T) = (-1 : k) ^ (i.val * j.val) • g.supertrace (T * S) := by
  rw [supertrace_apply, supertrace_apply]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_smul, zero_mul] at hS ⊢
    rw [← mul_assoc, hS, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  · rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · simp only [ZMod.val_zero, pow_zero, one_smul, mul_zero] at hT ⊢
      rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, ← hT, mul_assoc]
    · simp only [ZMod.val_one, pow_one, neg_one_smul, mul_one] at hS hT ⊢
      rw [← mul_assoc, hS, neg_mul, map_neg, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]

variable {M : Type*} [AddCommGroup M] [Module k M] (h : LieSuperalgebraB k M)

omit [CharZero k] in
/-- The supertrace of a convolution of two even `End g`-valued maps does not depend on the
order. -/
theorem supertrace_convolve_comm {F G : UniversalEnveloping h →ₗ[k] Module.End k L}
    (hF : ∀ c, F (parityHom h c) = g.parityOperator * F c * g.parityOperator)
    (hG : ∀ c, G (parityHom h c) = g.parityOperator * G c * g.parityOperator) :
    g.supertrace ∘ₗ convolve h F G = g.supertrace ∘ₗ convolve h G F := by
  refine LinearMap.ext fun c => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, convolve_apply, convolve_apply]
  refine map_comul_eq_of_swap
    (φ := g.supertrace ∘ₗ LinearMap.mul' k (Module.End k L) ∘ₗ TensorProduct.map F G)
    (ψ := g.supertrace ∘ₗ LinearMap.mul' k (Module.End k L) ∘ₗ TensorProduct.map G F)
    (fun i j a b ha hb => ?_) c
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
  exact supertrace_mul_comm_of_parityOperator_mul g
    (parityOperator_mul_apply_of_mem g.part g.isCompl hF ha)
    (parityOperator_mul_apply_of_mem g.part g.isCompl hG hb)

omit [CharZero k] in
/-- The values of noncommutative polynomials at even maps of degree one are even maps. -/
theorem lift_evGen_parityHom {X : Type*} (φ : X → M →ₗ[k] Module.End k L) (hh : h.bracket = 0)
    (hφ : ∀ i x, φ i (h.parityOperator x) = g.parityOperator * φ i x * g.parityOperator)
    (a : FreeAlgebra k X) (c : UniversalEnveloping h) :
    (FreeAlgebra.lift k (evGen h hh φ) a).ofConv (parityHom h c) =
      g.parityOperator * (FreeAlgebra.lift k (evGen h hh φ) a).ofConv c * g.parityOperator := by
  induction a using FreeAlgebra.induction generalizing c with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, one_ofConv_apply, one_ofConv_apply,
      counit_parityHom, mul_smul_comm, smul_mul_assoc, ← Algebra.commutes, mul_assoc,
      parityOperator_mul_self, mul_one]
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply]
    change φ x (linearPart h hh (parityHom h c)) =
      g.parityOperator * φ x (linearPart h hh c) * g.parityOperator
    rw [linearPart_parityHom hh c, hφ]
  | mul a b ha hb =>
    rw [map_mul]
    exact convolve_parityHom g.part g.isCompl ha hb c
  | add a b ha hb =>
    rw [map_add, WithConv.ofConv_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, mul_add,
      add_mul]

omit [CharZero k] in
/-- The values of noncommutative series at even maps of degree one are even maps. -/
theorem ev_parityHom {X : Type*} (φ : X → M →ₗ[k] Module.End k L) (hh : h.bracket = 0)
    (hφ : ∀ i x, φ i (h.parityOperator x) = g.parityOperator * φ i x * g.parityOperator)
    (Φ : KV.Ass k X) (c : UniversalEnveloping h) :
    (ev h hh φ Φ).ofConv (parityHom h c) =
      g.parityOperator * (ev h hh φ Φ).ofConv c * g.parityOperator := by
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero h hh c
  have hc := sum_degreeComp h hh c hN
  have key : ∀ (n : ℕ) (u : UniversalEnveloping h),
      (ev h hh φ Φ).ofConv (degreeComp h hh n u) = (FreeAlgebra.lift k (evGen h hh φ)
        (GradedCompletion.component (FreeAlgebra.gradedPart k X) n Φ)).ofConv u := by
    intro n u
    rw [← piece_apply, piece_ev]
  conv_lhs => rw [← hc]
  conv_rhs => rw [← hc]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← degreeComp_parityHom, key, key, lift_evGen_parityHom g h φ hh hφ]

omit [CharZero k] in
/-- The coordinates of `g × g` commute with the parity operators. -/
theorem coord_parityOperator (i : Fin 2) (x : Fin 2 → L) :
    (ab (double g)).parityOperator x i = g.parityOperator (x i) := by
  have key : coord i ∘ₗ (ab (double g)).parityOperator = g.parityOperator ∘ₗ coord i := by
    refine linearMap_ext_of_parts (ab (double g)).part (ab (double g)).isCompl fun a y hy => ?_
    have hyi : y i ∈ g.part a := hy i (Set.mem_univ i)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      parityOperator_apply_of_mem (ab (double g)).part (ab (double g)).isCompl hy, map_smul]
    exact (parityOperator_apply_of_mem g.part g.isCompl hyi).symm
  exact LinearMap.congr_fun key x

omit [CharZero k] in
/-- The values of noncommutative series at `ad ∘ x₀`, `ad ∘ x₁` are even maps. -/
theorem ev_genEnd_parityHom (Φ : KV.Ass k (Fin 2)) (c : Sym₂ g) :
    (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv
        (parityHom (ab (double g)) c) =
      g.parityOperator * (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) Φ).ofConv c *
        g.parityOperator := by
  refine ev_parityHom g (ab (double g)) (genEnd g) (ab_bracket (double g)) (fun i x => ?_) Φ c
  change g.bracket ((ab (double g)).parityOperator x i) =
    g.parityOperator * g.bracket (x i) * g.parityOperator
  rw [coord_parityOperator, bracket_parityOperator]

omit [CharZero k] in
/-- The supertrace of the value of a product of two series does not depend on the order. -/
theorem supertrace_ev_mul_comm (Φ Ψ : KV.Ass k (Fin 2)) :
    g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (Φ * Ψ)).ofConv =
      g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g) (Ψ * Φ)).ofConv := by
  rw [map_mul, map_mul]
  exact supertrace_convolve_comm g (ab (double g)) (ev_genEnd_parityHom g Φ)
    (ev_genEnd_parityHom g Ψ)

end Cyclic

omit [CharZero k] in
/-- `trEvalLin` vanishes on the constants and on the commutators. -/
theorem trKer_le_ker_trEvalLin [FiniteDimensional k L] :
    KV.trKer k (Fin 2) ≤ LinearMap.ker (trEvalLin g) := by
  refine Submodule.span_le.2 ?_
  rintro c (hc | ⟨a, b, rfl⟩)
  · rw [Set.mem_singleton_iff] at hc
    subst hc
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
      (1 - algebraMap k _ (KV.Ass.coeff [] (1 : KV.Ass k (Fin 2))))).ofConv = 0
    rw [KV.Ass.coeff_one, if_pos rfl, map_one, sub_self, map_zero, WithConv.ofConv_zero,
      LinearMap.comp_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h0 : KV.Ass.coeff [] (a * b - b * a) = 0 := by
      rw [map_sub, KV.Ass.coeff_mul, KV.Ass.coeff_mul]
      simp [mul_comm]
    change g.supertrace ∘ₗ (ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
      (a * b - b * a - algebraMap k _ (KV.Ass.coeff [] (a * b - b * a)))).ofConv = 0
    rw [h0, map_zero, sub_zero, map_sub, WithConv.ofConv_sub, LinearMap.comp_sub,
      supertrace_ev_mul_comm, sub_self]

/-- Evaluation of cyclic words `τ : tr₂ → (S(g × g) → k)`: the class of `Φ` goes to
the supertrace of the value of `Φ` minus its constant term at `ad ∘ x₀`, `ad ∘ x₁`. -/
noncomputable def trEval [FiniteDimensional k L] : KV.tr k (Fin 2) →ₗ[k] Sym₂ g →ₗ[k] k :=
  (KV.trKer k (Fin 2)).liftQ (trEvalLin g) (trKer_le_ker_trEvalLin g)

variable [FiniteDimensional k L]

omit [CharZero k] in
/-- `τ` on the class of a series. -/
theorem trEval_mk (Φ : KV.Ass k (Fin 2)) : trEval g (KV.tr.mk Φ) = trEvalLin g Φ :=
  Submodule.liftQ_apply _ _ _

/-- The values of `τ` vanish on the odd part. -/
theorem trEval_apply_of_mem_part_one (t : KV.tr k (Fin 2)) {c : Sym₂ g}
    (hc : c ∈ part (ab (double g)) 1) : trEval g t c = 0 := by
  obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (KV.trKer k (Fin 2)) t
  have h := ev_genEnd_parityHom g (Φ - algebraMap k _ (KV.Ass.coeff [] Φ)) c
  rw [parityHom_of_mem hc, ZMod.val_one, pow_one, neg_one_smul, map_neg] at h
  exact (LinearMap.congr_fun (trEval_mk g Φ) c).trans (supertrace_eq_zero_of_odd g h.symm)

omit [CharZero k] in
/-- The values of `τ` have no constant term. -/
theorem trEval_apply_one (t : KV.tr k (Fin 2)) : trEval g t 1 = 0 := by
  obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (KV.trKer k (Fin 2)) t
  refine (LinearMap.congr_fun (trEval_mk g Φ) 1).trans ?_
  change g.supertrace ((ev (ab (double g)) (ab_bracket (double g)) (genEnd g)
    (Φ - algebraMap k _ (KV.Ass.coeff [] Φ))).ofConv 1) = 0
  rw [ev_apply_one, map_sub, KV.Ass.coeff_nil_algebraMap, sub_self, map_zero, map_zero]

end Duflo

end LieSuper
