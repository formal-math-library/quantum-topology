/-
The values of the linearised equations as two blocks.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Analysis.NahmPole.LinearisedModel
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.NahmPole.Symbol

/-!
# The values of the equations in an orthonormal coframe

A skew two-form `W` and two scalars correspond to two blocks of four components, and in this
correspondence the linearisation at the pole `r ∑ tₐ eᵃ` in the standard coframe is the model
system.  The linearisation is linear in the jets, takes jets with values in a Lie algebra of
matrices to its values, and depends on the fields only to zeroth order.

## Main definitions

* `KapustinWitten.blockValue`, `KapustinWitten.valueBlock`: the correspondence.
* `KapustinWitten.linearizationMap`: the linearisation as a linear map of the jets.
* `KapustinWitten.zeroOrderMap`: its zero order part, linear in the coefficients and the fields.

## Main results

* `KapustinWitten.valueBlock_linearization_pole`: the model system.
* `KapustinWitten.linearization_mem`: the values.
-/

open Matrix

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The value of the equations with given blocks. -/
def blockValue : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] Target 𝔸 where
  toFun z := (![![0, -z.2 2, z.2 1, -z.1 0], ![z.2 2, 0, -z.2 0, -z.1 1],
    ![-z.2 1, z.2 0, 0, -z.1 2], ![z.1 0, z.1 1, z.1 2, 0]], z.1 3, -z.2 3)
  map_add' z w := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext rfl ?_)
    · fin_cases μ <;> fin_cases ν <;> simp <;> abel
    · simp; abel
  map_smul' r z := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext rfl ?_)
    · fin_cases μ <;> fin_cases ν <;> simp
    · simp

/-- The blocks of a value of the equations. -/
def valueBlock : Target 𝔸 →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) where
  toFun v := (![-v.1 0 3, -v.1 1 3, -v.1 2 3, v.2.1], ![-v.1 1 2, -v.1 2 0, -v.1 0 1, -v.2.2])
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp <;> abel
  map_smul' r v := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp

theorem valueBlock_blockValue (z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    valueBlock (blockValue z) = z := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [valueBlock, blockValue]

theorem blockValue_valueBlock {v : Target 𝔸} (hv : ∀ μ ν, v.1 ν μ = -v.1 μ ν) :
    blockValue (valueBlock v) = v := by
  have h0 : ∀ μ, v.1 μ μ = 0 := fun μ => by
    have h2 : (2 : ℝ) • v.1 μ μ = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hv μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · fin_cases μ <;> fin_cases ν <;>
      simp [valueBlock, blockValue, h0, hv 1 0, hv 2 0, hv 3 0, hv 2 1, hv 3 1, hv 3 2]
  · rfl
  · simp [valueBlock, blockValue]

/-- The star of a skew two-form is skew. -/
theorem starTwo_swap (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) :
    starTwo g ω ν μ = -starTwo g ω μ ν := by
  simp only [starTwo, leviCivita_swap_first μ ν, neg_mul, neg_smul, Finset.sum_neg_distrib,
    smul_neg]

/-- A two-form plus a star, for a sum. -/
theorem add_starTwo {g : Matrix (Fin 4) (Fin 4) ℝ} {P P₁ P₂ : 𝔸} {ω ω₁ ω₂ : Fin 4 → Fin 4 → 𝔸}
    (hP : P = P₁ + P₂) (hω : ∀ κ l, ω κ l = ω₁ κ l + ω₂ κ l) (μ ν : Fin 4) :
    P + starTwo g ω μ ν = P₁ + starTwo g ω₁ μ ν + (P₂ + starTwo g ω₂ μ ν) := by
  simp only [starTwo, hP, hω, smul_add, Finset.sum_add_distrib]
  abel

/-- A two-form plus a star, for a multiple. -/
theorem smul_starTwo {g : Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ} {P P₁ : 𝔸}
    {ω ω₁ : Fin 4 → Fin 4 → 𝔸} (hP : P = r • P₁) (hω : ∀ κ l, ω κ l = r • ω₁ κ l) (μ ν : Fin 4) :
    P + starTwo g ω μ ν = r • (P₁ + starTwo g ω₁ μ ν) := by
  simp only [starTwo, hP, hω, smul_add, smul_comm _ r, ← Finset.smul_sum]

/-- The linearisation as a linear map of the jets. -/
def linearizationMap (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸) :
    OneJet 𝔸 × OneJet 𝔸 →ₗ[ℝ] Target 𝔸 where
  toFun := jetLinearization g c A φ
  map_add' j k := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
    · simp only [jetLinearization, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      refine add_starTwo ?_ (fun κ l => ?_) μ ν <;>
        simp only [mul_add, add_mul] <;> abel
    all_goals
      simp only [jetLinearization, divergence, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
        smul_sub, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
  map_smul' r j := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
    · simp only [jetLinearization, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      refine smul_starTwo ?_ (fun κ l => ?_) μ ν <;>
        simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
    all_goals
      simp only [jetLinearization, divergence, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        RingHom.id_apply, smul_add, smul_sub, smul_neg, mul_smul_comm, smul_mul_assoc,
        Finset.smul_sum, smul_comm _ r]

/-- The jets without derivatives. -/
def valueJet : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸 :=
  (LinearMap.inl ℝ _ _).prodMap (LinearMap.inl ℝ _ _)

/-- The zero order part of the linearisation, linear in the coefficients of the divergence and
the fields and linear in the values. -/
def zeroOrderMap (g : Matrix (Fin 4) (Fin 4) ℝ) :
    ((Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ]
      ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] Target 𝔸 :=
  LinearMap.mk₂ ℝ (fun k z => jetLinearization g k.1 k.2.1 k.2.2 (valueJet z))
    (fun k l z => by
      refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
      · simp only [jetLinearization, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        refine add_starTwo ?_ (fun κ l => ?_) μ ν <;>
          simp only [valueJet, LinearMap.prodMap_apply, LinearMap.inl_apply, Pi.zero_apply,
            mul_add, add_mul] <;> abel
      all_goals
        simp only [jetLinearization, divergence, valueJet, LinearMap.prodMap_apply,
          LinearMap.inl_apply, Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          smul_add, smul_sub, add_smul, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        abel)
    (fun r k z => by
      refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
      · simp only [jetLinearization, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
        refine smul_starTwo ?_ (fun κ l => ?_) μ ν <;>
          simp only [valueJet, LinearMap.prodMap_apply, LinearMap.inl_apply, Pi.zero_apply,
            sub_zero, zero_add, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
      all_goals
        simp only [jetLinearization, divergence, valueJet, LinearMap.prodMap_apply,
          LinearMap.inl_apply, Pi.zero_apply, zero_add, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sub, smul_neg, mul_smul_comm,
          smul_mul_assoc, Finset.smul_sum, smul_comm _ r])
    (fun k z w => ((linearizationMap g k.1 k.2.1 k.2.2).comp valueJet).map_add z w)
    (fun r k z => ((linearizationMap g k.1 k.2.1 k.2.2).comp valueJet).map_smul r z)

theorem zeroOrderMap_apply (g : Matrix (Fin 4) (Fin 4) ℝ)
    (k : (Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    zeroOrderMap g k z = jetLinearization g k.1 k.2.1 k.2.2 ((z.1, 0), (z.2, 0)) := rfl

/-- Jets with values in a submodule closed under commutators, at fields with values there, give
values there, and a skew two-form. -/
theorem linearization_mem (L : Submodule ℝ 𝔸) (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) {A φ : Fin 4 → 𝔸} (hA : ∀ μ, A μ ∈ L)
    (hφ : ∀ μ, φ μ ∈ L) {j : OneJet 𝔸 × OneJet 𝔸}
    (hj : ∀ ν, j.1.1 ν ∈ L ∧ j.2.1 ν ∈ L) (hq : ∀ μ ν, j.1.2 μ ν ∈ L ∧ j.2.2 μ ν ∈ L) :
    (∀ μ ν, (jetLinearization g c A φ j).1 ν μ = -(jetLinearization g c A φ j).1 μ ν ∧
        (jetLinearization g c A φ j).1 μ ν ∈ L) ∧
      (jetLinearization g c A φ j).2.1 ∈ L ∧ (jetLinearization g c A φ j).2.2 ∈ L := by
  have hdiv : ∀ i : OneJet 𝔸, (∀ ν, i.1 ν ∈ L) → (∀ μ ν, i.2 μ ν ∈ L) →
      divergence g⁻¹ c A i ∈ L := fun i h1 h2 =>
    add_mem (L.sum_mem fun ν _ => L.smul_mem _ (h1 ν)) (L.sum_mem fun μ _ => L.sum_mem fun ν _ =>
      L.smul_mem _ (add_mem (h2 μ ν) (hL _ (hA μ) _ (h1 ν))))
  refine ⟨fun μ ν => ⟨?_, ?_⟩, add_mem (hdiv _ (fun ν => (hj ν).2) fun μ ν => (hq μ ν).2) ?_,
    neg_mem (add_mem (hdiv _ (fun ν => (hj ν).1) fun μ ν => (hq μ ν).1) ?_)⟩
  · simp only [jetLinearization]
    rw [starTwo_swap g _ μ ν]
    abel
  · refine add_mem (sub_mem (sub_mem (add_mem (sub_mem (hq μ ν).1 (hq ν μ).1) ?_) ?_) (sub_mem ?_ ?_))
      (L.smul_mem _ (L.sum_mem fun γ _ => L.sum_mem fun δ _ => L.sum_mem fun κ _ =>
        L.sum_mem fun l _ => L.smul_mem _ ?_))
    · exact hL _ (hA μ) _ (hj ν).1
    · exact hL _ (hA ν) _ (hj μ).1
    · exact hL _ (hφ μ) _ (hj ν).2
    · exact hL _ (hφ ν) _ (hj μ).2
    · exact add_mem (sub_mem (add_mem (sub_mem (hq κ l).2 (hq l κ).2) (hL _ (hA κ) _ (hj l).2))
        (hL _ (hA l) _ (hj κ).2)) (sub_mem (hL _ (hj κ).1 _ (hφ l)) (hL _ (hj l).1 _ (hφ κ)))
  · exact L.sum_mem fun μ _ => L.sum_mem fun ν _ => L.smul_mem _ (hL _ (hj μ).1 _ (hφ ν))
  · exact L.sum_mem fun μ _ => L.sum_mem fun ν _ => L.smul_mem _ (hL _ (hφ μ) _ (hj ν).2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A linear map of the coefficients on pairs of blocks. -/
def mapPair {W : Type*} [AddCommGroup W] [Module ℝ W] {W' : Type*} [AddCommGroup W']
    [Module ℝ W'] (f : W →ₗ[ℝ] W') :
    ((Fin 4 → W) × (Fin 4 → W)) →ₗ[ℝ] (Fin 4 → W') × (Fin 4 → W') :=
  (f.compLeft (Fin 4)).prodMap (f.compLeft (Fin 4))

open NahmPole in
/-- **The linearisation at the pole in the standard coframe is the model system.** -/
theorem valueBlock_linearization_pole (inc : V →ₗ[ℝ] 𝔸) {c : Fin 3 → V →ₗ[ℝ] V} {t : Fin 3 → 𝔸}
    (hc : ∀ a X, inc (c a X) = t a * inc X - inc X * t a) (r : ℝ) (a p : Fin 4 → V)
    (da dp : Fin 4 → Fin 4 → V) :
    valueBlock (jetLinearization 1 0 0 (r • ![t 0, t 1, t 2, 0])
        ((inc ∘ a, fun μ ν => inc (da μ ν)), (inc ∘ p, fun μ ν => inc (dp μ ν)))) =
      mapPair inc (modelSystem c r (blocks a p) fun μ => blocks (da μ) (dp μ)) := by
  set cl : Fin 4 → V →ₗ[ℝ] V := ![c 0, c 1, c 2, 0]
  set T : Fin 4 → 𝔸 := ![t 0, t 1, t 2, 0]
  have hcl : ∀ μ X, T μ * inc X - inc X * T μ = inc (cl μ X) := fun μ X => by
    fin_cases μ <;> simp [T, cl, hc]
  rw [modelSystem_eq_linearisation
    (F := fun μ ν => da μ ν - da ν μ - r • (cl μ (p ν) - cl ν (p μ)))
    (H := fun μ ν => dp μ ν - dp ν μ + r • (cl μ (a ν) - cl ν (a μ)))
    (fun _ _ => rfl) fun _ _ => rfl]
  set H : Fin 4 → Fin 4 → 𝔸 := fun μ ν => inc (dp μ ν - dp ν μ + r • (cl μ (a ν) - cl ν (a μ)))
  have hH : ∀ μ ν, H ν μ = -H μ ν := fun μ ν => by
    simp only [H, ← map_neg]
    congr 1
    module
  obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hH
  have h1 : ∀ μ ν, (jetLinearization 1 0 0 (r • T)
      ((inc ∘ a, fun μ ν => inc (da μ ν)), (inc ∘ p, fun μ ν => inc (dp μ ν)))).1 μ ν =
      inc (da μ ν - da ν μ - r • (cl μ (p ν) - cl ν (p μ))) + starTwo 1 H μ ν := by
    intro μ ν
    simp only [jetLinearization]
    refine congrArg₂ (· + ·) ?_
      (congrArg (fun ω => starTwo (1 : Matrix (Fin 4) (Fin 4) ℝ) ω μ ν) (funext₂ fun κ l => ?_))
    · simp only [map_sub, map_smul, ← hcl, Pi.smul_apply, Pi.zero_apply, Function.comp_apply,
        zero_mul, mul_zero, sub_self, add_zero, sub_zero, smul_mul_assoc, mul_smul_comm]
      module
    · simp only [H, map_sub, map_add, map_smul, ← hcl, Pi.smul_apply, Pi.zero_apply,
        Function.comp_apply, zero_mul, mul_zero, sub_self, add_zero, sub_zero, smul_mul_assoc,
        mul_smul_comm]
      module
  have hd : ∀ (b : Fin 4 → V) (db : Fin 4 → Fin 4 → V),
      divergence (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ 0 0 (inc ∘ b, fun μ ν => inc (db μ ν)) =
        inc (∑ μ, db μ μ) := fun b db => by
    simp [divergence, Matrix.one_apply, map_sum]
  have h21 : (jetLinearization 1 0 0 (r • T)
      ((inc ∘ a, fun μ ν => inc (da μ ν)), (inc ∘ p, fun μ ν => inc (dp μ ν)))).2.1 =
      inc ((∑ μ, dp μ μ) - r • (c 0 (a 0) + c 1 (a 1) + c 2 (a 2))) := by
    simp only [jetLinearization, hd, map_sub, map_smul, map_add, hc]
    simp [Matrix.one_apply, Fin.sum_univ_four, T]
    module
  have h22 : (jetLinearization 1 0 0 (r • T)
      ((inc ∘ a, fun μ ν => inc (da μ ν)), (inc ∘ p, fun μ ν => inc (dp μ ν)))).2.2 =
      -inc ((∑ μ, da μ μ) + r • (c 0 (p 0) + c 1 (p 1) + c 2 (p 2))) := by
    simp only [jetLinearization, hd, map_smul, map_add, hc]
    simp [Matrix.one_apply, Fin.sum_univ_four, T]
    module
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp only [valueBlock, mapPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
      LinearMap.compLeft_apply, Function.comp_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, h1, h21, h22, s03, s13, s23, s12, s20, s01, map_neg, neg_neg] <;>
    simp only [H, map_add]

end KapustinWitten

end
