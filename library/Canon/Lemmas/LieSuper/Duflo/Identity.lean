import Canon.Lemmas.LieSuper.Duflo.Integration
import Canon.Lemmas.LieSuper.Duflo.DufloLog
import Canon.Lemmas.LieSuper.Duflo.TanExp
import Canon.Lemmas.LieSuper.Duflo.TangentialDivergence

/-!
# The Duflo identity on the invariants of `S(g × g)`

For a solution `u` of the Kashiwara–Vergne problem with Duflo function `a`, a finite-dimensional
Lie superalgebra `g` and an invariant `P` of `S(g × g)`,

`((J_a ∘ m) * exp⋆ (X + Y)) P = ((J_a ∘ p₀) * (J_a ∘ p₁) * exp⋆ X * exp⋆ Y) P`

(`LieSuper.Duflo.duflo_identity`), where `J_a = exp⋆ L_a` is the Duflo-type function of `a`,
`p₀`, `p₁`, `m : S(g × g) → S(g)` are the projections and the sum, and `X`, `Y` are the two
coordinates read in `U(g)`. The proof integrates along the coderivation `D_u` of the tangential
derivation `u` (`LieSuper.UniversalEnveloping.apply_eq_cexp_mul_comp_exp`): the left side at `P`
is `exp⋆ (τ (j u)) * ((J_a ∘ m) * exp⋆ (X + Y)) ∘ T_u` at `P`; the first Kashiwara–Vergne
equation turns `(X + Y) ∘ T_u` into the Campbell–Hausdorff series and `J_a ∘ m ∘ T_u` into
`exp⋆ (τ (tr a(ch(x, y))))`, and the second one gives
`τ (j u) = τ (tr a(x)) + τ (tr a(y)) - τ (tr a(ch(x, y)))`.
-/

open GradedCompletion (degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

namespace Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-- A filtered algebra map commutes with the values of power series in one variable at series
without constant term. -/
theorem IsFilteredAlgHom.map_evalSeries {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    (p : PowerSeries K) {f : Ass K X} (hf : coeff [] f = 0) :
    T (evalSeries p f) = evalSeries p (T f) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 : evalSeries p f - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • f ^ k ∈
      degreeGE (gradedPart K X) N :=
    sum_sub_partial_mem_degreeGE (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE hf d)) N
  have h2 : evalSeries p (T f) - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • T f ^ k ∈
      degreeGE (gradedPart K Y) N :=
    sum_sub_partial_mem_degreeGE
      (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE (hT.coeff_nil hf) d)) N
  have h3 := hT.2.2 N _ h1
  rw [map_sub, map_sum] at h3
  simp only [map_smul, hT.map_pow] at h3
  have h4 := Submodule.sub_mem _ h3 h2
  rwa [sub_sub_sub_cancel_right] at h4

end Ass

end KV

namespace LieSuper

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The exponential of a functional on `S(g)`, composed with a map `S(g × g) → S(g)` induced by
a linear map and read in `U(g)`, is a convolution exponential on `S(g × g)`. -/
theorem linearMap_comp_cexp_comp_map (F : Sym g →ₗ[k] k) (p : (Fin 2 → L) →ₗ[k] L)
    (hp : ∀ (i : ZMod 2) (x : Fin 2 → L), x ∈ (ab (double g)).part i → p x ∈ (ab g).part i)
    (hb : ∀ x y : Fin 2 → L, p ((ab (double g)).bracket x y) = (ab g).bracket (p x) (p y)) :
    Algebra.linearMap k (UniversalEnveloping g) ∘ₗ
        (cexp (ab g) (ab_bracket g) (WithConv.toConv F)).ofConv ∘ₗ
        (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap =
      (cexp (ab (double g)) (ab_bracket (double g)) (WithConv.toConv
        (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap))).ofConv := by
  have h1 : (cexp (ab g) (ab_bracket g) (WithConv.toConv F)).ofConv ∘ₗ
      (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap =
      (cexp (ab (double g)) (ab_bracket (double g)) (WithConv.toConv (F ∘ₗ
        (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap))).ofConv := by
    have h := cexp_convComap (hs := ab_bracket (double g)) (hs' := ab_bracket g) p hp hb
      (WithConv.toConv F)
    exact (congrArg WithConv.ofConv h).symm
  have h2 := algHom_comp_cexp (s := ab (double g)) (hs := ab_bracket (double g))
    (Algebra.ofId k (UniversalEnveloping g)) (WithConv.toConv (F ∘ₗ
      (UniversalEnveloping.map (ab (double g)) (ab g) p hp hb).toLinearMap))
  rw [h1]
  exact h2

variable [FiniteDimensional k L]

/-- For a solution `u` of the Kashiwara–Vergne problem with Duflo
function `a` and an invariant `P` of `S(g × g)`:
`((J_a ∘ m) * exp⋆ (X + Y)) P = ((J_a ∘ p₀) * (J_a ∘ p₁) * exp⋆ X * exp⋆ Y) P`. -/
theorem duflo_identity (u : KV.tder k 2)
    (h1 : KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) (KV.Ass.gen 0 + KV.Ass.gen 1) =
      KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))
    (a : PowerSeries k) (h2 : KV.IsDufloFunction u a) {P : Sym₂ g}
    (hP : P ∈ symmetricInvariants (double g)) :
    (WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ dufloSqrtOf g a ∘ₗ
          (addMap g).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
            evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1)).ofConv P =
      (WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ dufloSqrtOf g a ∘ₗ
          (proj g 0).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ dufloSqrtOf g a ∘ₗ
          (proj g 1).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1)).ofConv P := by
  -- the three functionals `G(x₀)`, `G(x₁)`, `G(ch)` and their images in the convolution algebra
  set η := Algebra.linearMap k (UniversalEnveloping g) with hη
  set e : KV.Ass k (Fin 2) → WithConv (Sym₂ g →ₗ[k] UniversalEnveloping g) := fun Φ =>
    WithConv.toConv (η ∘ₗ trEval g (KV.tr.mk (KV.Ass.evalSeries a Φ))) with he
  have hu : ∀ i, (u : Fin 2 → KV.Ass k (Fin 2)) i ∈ KV.lie k (Fin 2) := by
    intro i
    have h := u.2
    unfold KV.tder at h
    rw [Submodule.mem_iInf] at h
    exact (h i).1
  have he1 : ∀ Φ, (e Φ).ofConv 1 = 0 := by
    intro Φ
    rw [he, WithConv.ofConv_toConv, LinearMap.comp_apply, trEval_apply_one, map_zero]
  have hec : ∀ Φ (f : WithConv (Sym₂ g →ₗ[k] UniversalEnveloping g)), Commute (e Φ) f := by
    intro Φ f
    exact commute_toConv_of_even (ab (double g)) _
      (fun c hc => trEval_apply_of_mem_part_one g _ hc) f
  -- the two sides of the identity in terms of exponentials
  have hproj : ∀ i : Fin 2, WithConv.toConv (η ∘ₗ dufloSqrtOf g a ∘ₗ (proj g i).toLinearMap :
      Sym₂ g →ₗ[k] UniversalEnveloping g) =
      cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen i)) := by
    intro i
    apply WithConv.ofConv_injective
    change η ∘ₗ dufloSqrtOf g a ∘ₗ (proj g i).toLinearMap = (cexp _ _ (WithConv.toConv
      (η ∘ₗ trEval g (KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen i)))))).ofConv
    rw [← dufloLogOf_comp_proj]
    exact linearMap_comp_cexp_comp_map g (dufloLogOf g a) (coord i) _ _
  have hadd : WithConv.toConv (η ∘ₗ dufloSqrtOf g a ∘ₗ (addMap g).toLinearMap :
      Sym₂ g →ₗ[k] UniversalEnveloping g) =
      cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen 0 + KV.Ass.gen 1)) := by
    apply WithConv.ofConv_injective
    change η ∘ₗ dufloSqrtOf g a ∘ₗ (addMap g).toLinearMap = (cexp _ _ (WithConv.toConv
      (η ∘ₗ trEval g (KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen 0 + KV.Ass.gen 1)))))).ofConv
    rw [← dufloLogOf_comp_addMap]
    exact linearMap_comp_cexp_comp_map g (dufloLogOf g a) (coord 0 + coord 1) _ _
  rw [hproj 0, hproj 1, hadd]
  -- integration along `D_u`
  have hsum : KV.Ass.coeff [] (KV.Ass.gen 0 + KV.Ass.gen 1 : KV.Ass k (Fin 2)) = 0 := by
    simp [KV.Ass.coeff_gen]
  have hXY : (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
      evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1).ofConv 1 = 0 := by
    rw [← ev_genU_gen_add_gen, ev_apply_one, hsum, map_zero]
  have hD := comul_tanCoder (g := g) (u : Fin 2 → KV.Ass k (Fin 2))
  have hlow := lowersDegree_tanCoder (g := g) (u : Fin 2 → KV.Ass k (Fin 2))
  have hint : ∀ ψ : Sym₂ g →ₗ[k] UniversalEnveloping g, ψ P =
      (cexp (ab (double g)) (ab_bracket (double g)) (WithConv.toConv (η ∘ₗ
          jacOf (ab (double g)) (ab_bracket (double g)) (tanCoder g u)
            (-trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2)))))) *
        WithConv.toConv (ψ ∘ₗ tanAut g u)).ofConv P := fun ψ =>
    apply_eq_cexp_mul_comp_exp (ab (double g)) (ab_bracket (double g)) (tanCoder g u) hD
      (tanCoder_parityHom (g := g) (u : Fin 2 → KV.Ass k (Fin 2))) hlow
      (-trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2))))
      (fun c hc => by
        rw [LinearMap.neg_apply, trEval_apply_of_mem_part_one g _ hc, neg_zero])
      (by rw [LinearMap.neg_apply, trEval_apply_one, neg_zero]) P
      (tanCoder_apply_of_mem_symmetricInvariants g u hP) ψ
  -- the Jacobian cocycle
  have hjac : WithConv.toConv (η ∘ₗ jacOf (ab (double g)) (ab_bracket (double g))
      (tanCoder g u) (-trEval g (KV.div (u : Fin 2 → KV.Ass k (Fin 2))))) =
      e (KV.Ass.gen 0) + e (KV.Ass.gen 1) - e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1)) := by
    have h2' : KV.jac (u : Fin 2 → KV.Ass k (Fin 2)) =
        KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen 0) + KV.Ass.evalSeries a (KV.Ass.gen 1) -
          KV.Ass.evalSeries a (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) := h2.2
    rw [← trEval_jac, h2', map_sub, map_add, map_sub, map_add, LinearMap.comp_sub,
      LinearMap.comp_add]
    rfl
  -- transport of the left side along `T_u`
  have hT : (cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen 0 + KV.Ass.gen 1)) *
      cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
          evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1)).ofConv ∘ₗ tanAut g u =
      (cexp (ab (double g)) (ab_bracket (double g))
          (e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) *
        (cexp (ab (double g)) (ab_bracket (double g))
            (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0) *
          cexp (ab (double g)) (ab_bracket (double g))
            (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1))).ofConv := by
    have e1 : (e (KV.Ass.gen 0 + KV.Ass.gen 1)).ofConv ∘ₗ tanAut g u =
        (e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))).ofConv := by
      change (η ∘ₗ trEval g (KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen 0 + KV.Ass.gen 1)))) ∘ₗ
        tanAut g u = η ∘ₗ trEval g (KV.tr.mk (KV.Ass.evalSeries a
          (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))))
      rw [LinearMap.comp_assoc, ← trEval_tanExp,
        (KV.isFilteredAlgHom_tanExp (u : Fin 2 → KV.Ass k (Fin 2))).map_evalSeries a hsum, h1]
    have e2 : (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
        evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1).ofConv ∘ₗ tanAut g u =
        (ev (ab (double g)) (ab_bracket (double g)) (genU g)
          (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))).ofConv := by
      rw [← ev_genU_gen_add_gen, ← ev_tanExp (g := g) hu, h1]
    have e3 := mul_comp_expOf _ _ _ hD hlow
      (cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen 0 + KV.Ass.gen 1)))
      (cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
          evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1))
    have e4 := cexp_comp_expOf _ _ _ hD hlow (e (KV.Ass.gen 0 + KV.Ass.gen 1)) (he1 _)
    have e5 := cexp_comp_expOf _ _ _ hD hlow
      (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
        evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1) hXY
    change _ ∘ₗ expOf (ab (double g)) (ab_bracket (double g)) (tanCoder g u) = _
    change _ ∘ₗ expOf (ab (double g)) (ab_bracket (double g)) (tanCoder g u) = _ at e1 e2
    rw [e3, e4, e5, e1, e2, WithConv.toConv_ofConv, WithConv.toConv_ofConv,
      WithConv.toConv_ofConv, WithConv.toConv_ofConv, cexp_genU_mul_cexp_genU]
  -- conclusion
  have hA : cexp (ab (double g)) (ab_bracket (double g))
        (e (KV.Ass.gen 0) + e (KV.Ass.gen 1) - e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) *
      cexp (ab (double g)) (ab_bracket (double g)) (e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) =
      cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen 0)) *
        cexp (ab (double g)) (ab_bracket (double g)) (e (KV.Ass.gen 1)) := by
    have h0 : (e (KV.Ass.gen 0) + e (KV.Ass.gen 1) -
        e (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))).ofConv 1 = 0 := by
      rw [WithConv.ofConv_sub, WithConv.ofConv_add, LinearMap.sub_apply, LinearMap.add_apply,
        he1, he1, he1, add_zero, sub_zero]
    rw [← cexp_add h0 (he1 _) (hec _ _).symm, sub_add_cancel,
      cexp_add (he1 _) (he1 _) (hec _ _)]
  rw [hint, hjac, hT, WithConv.toConv_ofConv, ← mul_assoc, hA]
  simp only [mul_assoc]


end Duflo

end LieSuper
