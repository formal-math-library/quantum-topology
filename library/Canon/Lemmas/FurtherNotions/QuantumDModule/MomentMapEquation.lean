/-
The moment map equation holds on a subalgebra, and follows from matrices that commute.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.MomentMapCommute

/-!
# The elements that satisfy the moment map equation

Let `U'` be a comodule algebra and `D` a module algebra over a Hopf algebra `U`, and `μ : U' → D` a
homomorphism of algebras.  The elements `d` of `D` with `μ(x) d = (x₁ ▷ d) μ(x₂)` for every `x` in
`U'` form a subalgebra (`momentSubalgebra`).  It contains the entries of a matrix `t` on which `U`
acts by conjugation, if `t` commutes with `x₁ ⊗ μ(x₂)` for every `x` (`entry_mem_momentSubalgebra`).
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius FurtherTheory

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U U' D : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring U'] [Algebra k U']
  [Ring D] [Algebra k D] (M : Bialgebra.ModuleAlgebra k U D) (δ : Bialgebra.ComoduleAlgebra k U U')
  (μ : U' →ₐ[k] D)

/-- The map `a ⊗ y ↦ (a ▷ d) μ(y)`. -/
private def actMul (d : D) : U ⊗[k] U' →ₗ[k] D :=
  LinearMap.mul' k D ∘ₗ TensorProduct.map (M.act.toLinearMap.flip d) μ.toLinearMap

private theorem actMul_mul {c d : D} (hc : ∀ x, μ x * c = actMul M μ c (δ.coact x))
    (hd : ∀ x, μ x * d = actMul M μ d (δ.coact x)) (x : U') :
    μ x * (c * d) = actMul M μ (c * d) (δ.coact x) := by
  let G : U ⊗[k] (U ⊗[k] U') →ₗ[k] D :=
    LinearMap.mul' k D ∘ₗ TensorProduct.map (M.act.toLinearMap.flip c) (actMul M μ d)
  have h₁ : ∀ z, G (δ.coact.toLinearMap.lTensor U z) = actMul M μ c z * d := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, add_mul, hz, hw]
    | tmul a y =>
      refine (congrArg (M.act a c * ·) (hd y).symm).trans (mul_assoc _ _ _).symm
  have h₂ : ∀ z : U ⊗[k] U',
      G (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        actMul M μ (c * d) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a y =>
      have e : M.act a (c * d) = LinearMap.mul' k D (TensorProduct.map (M.act.toLinearMap.flip c)
          (M.act.toLinearMap.flip d) (comul a)) := by
        rw [M.act_mul]
        induction comul (R := k) a using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, hz, hw]
        | tmul u v => simp
      change _ = M.act a (c * d) * μ y
      rw [LinearMap.rTensor_tmul, e]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, add_tmul, add_mul, hz, hw]
      | tmul u v => exact (mul_assoc _ _ _).symm
  have h := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at h
  rw [← h₂, h, h₁, ← hc, mul_assoc]

private theorem actMul_algebraMap (c : k) (x : U') :
    μ x * algebraMap k D c = actMul M μ (algebraMap k D c) (δ.coact x) := by
  have h : ∀ z : U ⊗[k] U', actMul M μ (algebraMap k D c) z = μ (TensorProduct.lid k U'
      ((counit (R := k) (A := U)).rTensor U' z)) * algebraMap k D c := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, add_mul, hz, hw]
    | tmul a y =>
      change M.act a (algebraMap k D c) * μ y = _
      rw [Algebra.algebraMap_eq_smul_one, map_smul, M.act_one, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc,
        mul_smul_comm, mul_one, smul_comm]
  rw [h]
  exact congrArg (μ · * _) (LinearMap.congr_fun δ.counit_coact x).symm

/-- The elements `d` with `μ(x) d = (x₁ ▷ d) μ(x₂)` for every `x`. -/
def momentSubalgebra : Subalgebra k D where
  carrier := {d | ∀ x, μ x * d = LinearMap.mul' k D
    (TensorProduct.map (M.act.toLinearMap.flip d) μ.toLinearMap (δ.coact x))}
  mul_mem' hc hd := actMul_mul M δ μ hc hd
  algebraMap_mem' := actMul_algebraMap M δ μ
  add_mem' hc hd x := by
    rw [mul_add, hc, hd, map_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add]

variable {M δ μ} {E : Type*} [Ring E] [Algebra k E] {ρ : U →ₐ[k] E} {t : E ⊗[k] D}

/-- **The moment map equation of a matrix that commutes with the action through `μ`.** -/
theorem one_tmul_mul_of_commute (ht : IsConjugated (actionHom M) (AlgHom.id k D) ρ t)
    (h : ∀ x, Commute (Algebra.TensorProduct.map ρ μ (δ.coact x)) t) (x : U') :
    (1 ⊗ₜ[k] μ x) * t = LinearMap.mul' k (E ⊗[k] D)
      (TensorProduct.map (entrywise E (actionHom M) t).ofConv
        ((Algebra.TensorProduct.includeRight : D →ₐ[k] E ⊗[k] D).comp μ).toLinearMap
          (δ.coact x)) := by
  let p : U →ₐ[k] E ⊗[k] D := (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] D).comp ρ
  let q : U' →ₐ[k] E ⊗[k] D := (Algebra.TensorProduct.includeRight : D →ₐ[k] E ⊗[k] D).comp μ
  let s : U →ₗ[k] E ⊗[k] D := (entrywise E (actionHom M) t).ofConv
  let pS : U →ₗ[k] E ⊗[k] D := p.toLinearMap ∘ₗ HopfAlgebra.antipode k
  let pq : U ⊗[k] U' →ₗ[k] E ⊗[k] D := (Algebra.TensorProduct.map ρ μ).toLinearMap
  have hpq : ∀ a y, pq (a ⊗ₜ y) = p a * q y := fun a y => by
    change ρ a ⊗ₜ[k] μ y = (ρ a ⊗ₜ[k] (1 : D)) * ((1 : E) ⊗ₜ[k] μ y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let G : U ⊗[k] (U ⊗[k] U') →ₗ[k] E ⊗[k] D :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map pS (LinearMap.mulRight k t ∘ₗ pq)
  let G' : U ⊗[k] (U ⊗[k] U') →ₗ[k] E ⊗[k] D :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map pS (LinearMap.mulLeft k t ∘ₗ pq)
  have hG : ∀ z : U ⊗[k] U', G (δ.coact.toLinearMap.lTensor U z) =
      G' (δ.coact.toLinearMap.lTensor U z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a y => exact congrArg (pS a * ·) (h y).eq
  have h₁ : ∀ z : U ⊗[k] U',
      G (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        q (TensorProduct.lid k U' ((counit (R := k) (A := U)).rTensor U' z)) * t := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, add_mul, hz, hw]
    | tmul a y =>
      have e : ∀ w : U ⊗[k] U, G (TensorProduct.assoc k U U U' (w ⊗ₜ[k] y)) =
          p (LinearMap.mul' k U ((HopfAlgebra.antipode k).rTensor U w)) * q y * t := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, add_mul, hz, hw]
        | tmul b c =>
          change pS b * (pq (c ⊗ₜ y) * t) = _
          rw [hpq, LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul]
          simp only [mul_assoc]
          rfl
      rw [LinearMap.rTensor_tmul, e, HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, Algebra.smul_def]
  have h₂ : ∀ z : U ⊗[k] U',
      G' (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        LinearMap.mul' k _ (TensorProduct.map s q.toLinearMap z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a y =>
      have e : ∀ w : U ⊗[k] U, G' (TensorProduct.assoc k U U U' (w ⊗ₜ[k] y)) =
          LinearMap.mul' k _ (TensorProduct.map pS (LinearMap.mulLeft k t ∘ₗ p.toLinearMap) w) *
            q y := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, add_mul, hz, hw]
        | tmul b c =>
          change pS b * (t * pq (c ⊗ₜ y)) = pS b * (t * p c) * q y
          rw [hpq]
          simp only [mul_assoc]
      have e' : LinearMap.mul' k _ (TensorProduct.map pS
          (LinearMap.mulLeft k t ∘ₗ p.toLinearMap) (comul a)) = s a := by
        have id' : Algebra.TensorProduct.map (AlgHom.id k E) (AlgHom.id k D) t = t :=
          congrArg (fun f : E ⊗[k] D →ₐ[k] E ⊗[k] D => f t) Algebra.TensorProduct.map_id
        have hs := ht.apply a
        rw [id'] at hs
        refine Eq.trans ?_ hs.symm
        rw [← (ℛ k a).eq, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      rw [LinearMap.rTensor_tmul, e, e']
      rfl
  have hx := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at hx
  have hc := LinearMap.congr_fun δ.counit_coact x
  have key := hG (δ.coact x)
  rw [← AlgHom.toLinearMap_apply δ.coact x] at key
  refine Eq.trans ?_ ((h₁ (δ.coact x)).symm.trans ((congrArg G hx).trans (key.trans
    ((congrArg G' hx.symm).trans (h₂ (δ.coact x))))))
  exact congrArg (q · * t) hc.symm

/-- **The entries of a matrix that commutes with the action through `μ` satisfy the moment map
equation.** -/
theorem entry_mem_momentSubalgebra (ht : IsConjugated (actionHom M) (AlgHom.id k D) ρ t)
    (h : ∀ x, Commute (Algebra.TensorProduct.map ρ μ (δ.coact x)) t) (ω : Module.Dual k E) :
    TensorProduct.lid k D (ω.rTensor D t) ∈ momentSubalgebra M δ μ := fun x => by
  have h' := congrArg (fun z => TensorProduct.lid k D (ω.rTensor D z))
    (one_tmul_mul_of_commute ht h x)
  refine Eq.trans (Eq.trans ?_ h') ?_
  · generalize t = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, mul_add, hz, hw]
    | tmul e d => simp
  · generalize δ.coact x = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a y =>
      have e := lid_rTensor_entrywise (actionHom M) ω t a
      change TensorProduct.lid k D (ω.rTensor D ((entrywise E (actionHom M) t).ofConv a *
        (1 ⊗ₜ[k] μ y))) = M.act a (TensorProduct.lid k D (ω.rTensor D t)) * μ y
      refine Eq.trans ?_ (congrArg (· * μ y) e)
      generalize (entrywise E (actionHom M) t).ofConv a = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, add_mul, hz, hw]
      | tmul e d => simp

end FurtherNotions.QuantumDModule

end
