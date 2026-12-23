/-
The quantum determinant of a fusion family for `U_t(sl_2)`.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNHecke

/-!
# The quantum determinant

An invariant vector of `V ⊗ W` gives quadratic relations between the entries of a fusion family
(`entry_of_invariant`). For the defining representation of `U_t(sl_2)` and its invariant vector
`e_2 ⊗ e_1 - t e_1 ⊗ e_2` one of them is that the quantum determinant is `1` (`quantum_det`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherTheory

section Invariant

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type*} [Ring X] [Algebra k X] {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- **An invariant vector and a fusion family.** -/
theorem entry_of_invariant (hc : 𝓡.IsFusionFamily c) {V W : Hopf.FDRep k U} (hV : 𝓡.category V)
    (hW : 𝓡.category W) {g : V.V ⊗[k] W.V}
    (hg : IsRepHom (FDRep.trivial k U).ρ (V.tensor W).ρ (LinearMap.toSpanSingleton k _ g))
    (F : Module.Dual k (V.V ⊗[k] W.V)) :
    entry X (F ∘ₗ LinearMap.applyₗ g) (firstLeg k V.V W.V X (c V hV) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X (c W hW)) =
      algebraMap k X (F ((𝓡.rMatrix V W hV hW).val g)) := by
  have h := congrArg ((F ∘ₗ (𝓡.rMatrix V W hV hW).val ∘ₗ LinearMap.applyₗ (1 : k)).rTensor X)
    (hc.natural _ _ 𝓡.trivial_mem (𝓡.tensor_mem V W hV hW) _ hg)
  rw [hc.trivial, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul] at h
  have e : ∀ z : Module.End k (V.V ⊗[k] W.V) ⊗[k] X,
      entry X (F ∘ₗ LinearMap.applyₗ g) ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * z) =
        TensorProduct.lid k X (((F ∘ₗ (𝓡.rMatrix V W hV hW).val ∘ₗ LinearMap.applyₗ (1 : k)) ∘ₗ
          LinearMap.lcomp k _ (LinearMap.toSpanSingleton k _ g)).rTensor X z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul f x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp [entry]
  rw [hc.fusion V W hV hW, e]
  refine (congrArg (TensorProduct.lid k X) h.symm).trans ?_
  rw [TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one]
  simp

end Invariant

section SlTwo

open QuantumGroup QuantumGroup.SlN

universe u

variable {k : Type u} [Field k] {q : kˣ} (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)

/-- The invariant vector `e_2 ⊗ e_1 - t e_1 ⊗ e_2`. -/
def invariantVector : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 -
    ((q ^ (1 + 1) : kˣ) : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1)

/-- The coproduct with two terms on a product of two modules. -/
theorem tensor_apply_of_comul {U : Type*} [Ring U] [HopfAlgebra k U] (V W : Hopf.FDRep k U)
    {x a b c d : U} (h : Coalgebra.comul (R := k) x = a ⊗ₜ[k] b + c ⊗ₜ[k] d) (v : V.V) (w : W.V) :
    (V.tensor W).ρ x (v ⊗ₜ[k] w) = V.ρ a v ⊗ₜ[k] W.ρ b w + V.ρ c v ⊗ₜ[k] W.ρ d w := by
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map V.ρ W.ρ (Coalgebra.comul x)) _ = _
  rw [h, map_add, map_add]
  rfl

/-- The generators on the two basis vectors. -/
theorem definingRep_two (a : Fin 2) (x : Fin 1 → ℤ) :
    (definingRep 1 q hq).ρ (Uq.E k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0)
        (Pi.single a 1 : Fin 2 → k) = (if a = 1 then Pi.single 0 1 else 0 : Fin 2 → k) ∧
      (definingRep 1 q hq).ρ (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0)
        (Pi.single a 1 : Fin 2 → k) = (if a = 0 then Pi.single 1 1 else 0 : Fin 2 → k) ∧
      (definingRep 1 q hq).ρ (Uq.K k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum x)
        (Pi.single a 1 : Fin 2 → k) =
          ((q ^ (if a = 0 then x 0 else -x 0) : kˣ) : k) • (Pi.single a 1 : Fin 2 → k) := by
  obtain ⟨h₁, h₂, h₃⟩ := definingRep_ρ_apply 1 q hq a
  have e : TypeAVector.weightExp a x = if a = 0 then x 0 else -x 0 := by
    fin_cases a <;> simp [TypeAVector.weightExp]
  exact ⟨h₁ 0, h₂ 0, e ▸ h₃ x⟩

/-- The vector is invariant. -/
theorem isRepHom_invariantVector :
    IsRepHom (FDRep.trivial k (Algebra 1 (q ^ (1 + 1)))).ρ
      ((definingRep 1 q hq).tensor (definingRep 1 q hq)).ρ
      (LinearMap.toSpanSingleton k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) (invariantVector (q := q))) := by
  let V := definingRep 1 q hq
  let e : Fin 2 → V.V := fun i => (Pi.single i 1 : Fin 2 → k)
  have hE : ∀ a, V.ρ (Uq.E k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0) (e a) =
      if a = 1 then e 0 else 0 := fun a => (definingRep_two hq a 0).1
  have hF : ∀ a, V.ρ (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0) (e a) =
      if a = 0 then e 1 else 0 := fun a => (definingRep_two hq a 0).2.1
  have hK : ∀ a x, V.ρ (Uq.K k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum x) (e a) =
      ((q ^ (if a = 0 then x 0 else -x 0) : kˣ) : k) • e a := fun a x =>
    (definingRep_two hq a x).2.2
  have hr : (CartanDatum.typeA 1).weightDatum.root 0 0 = 2 := by
    simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
      CartanDatum.ofSymm, CartanMatrix.A]
  -- it is enough to see the vector
  have key : ∀ {a : Algebra 1 (q ^ (1 + 1))}, (V.tensor V).ρ a (e 1 ⊗ₜ[k] e 0) -
        ((q ^ (1 + 1) : kˣ) : k) • (V.tensor V).ρ a (e 0 ⊗ₜ[k] e 1) =
      Coalgebra.counit (R := k) a • invariantVector (q := q) →
      LinearMap.toSpanSingleton k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) (invariantVector (q := q)) ∘ₗ
        (FDRep.trivial k (Algebra 1 (q ^ (1 + 1)))).ρ a =
      (V.tensor V).ρ a ∘ₗ LinearMap.toSpanSingleton k _ (invariantVector (q := q)) := fun {a} ha =>
    LinearMap.ext_ring (by
      refine Eq.trans ?_ (ha.symm.trans ?_)
      · simp [FDRep.trivial, Hopf.trivialRep]
      · rw [← map_smul, ← map_sub]
        exact congrArg ((V.tensor V).ρ a) (one_smul k _).symm)
  refine isRepHom_of_adjoin_eq_top Uq.adjoin_generators fun a ha => key ?_
  rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have hT := tensor_apply_of_comul V V (Uq.comul_E (k := k) (q := q ^ (1 + 1))
      (R := (CartanDatum.typeA 1).weightDatum) 0)
    have hc : Coalgebra.counit (R := k) (Uq.E k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0) =
        0 := Uq.counit_E 0
    rw [hT, hT, hc, zero_smul, map_one, hE, hE, hK, hK, if_pos rfl, if_neg zero_ne_one, if_pos rfl,
      hr, tmul_zero, zero_tmul, zero_add, add_zero, tmul_smul]
    exact sub_self _
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have hT := tensor_apply_of_comul V V (Uq.comul_F (k := k) (q := q ^ (1 + 1))
      (R := (CartanDatum.typeA 1).weightDatum) 0)
    have hc : Coalgebra.counit (R := k) (Uq.F k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum 0) =
        0 := Uq.counit_F 0
    rw [hT, hT, hc, zero_smul, map_one, hF, hF, hK, hK, if_pos rfl, if_neg one_ne_zero,
      if_neg one_ne_zero, Pi.neg_apply, neg_neg, hr, tmul_zero, zero_tmul, zero_add, add_zero,
      ← smul_tmul']
    exact sub_self _
  · have hT := tensor_apply_of_comul V V ((Uq.comul_K (k := k) (q := q ^ (1 + 1))
      (R := (CartanDatum.typeA 1).weightDatum) μ).trans
        (add_zero _).symm |>.trans (congrArg _ (zero_tmul _ 0).symm))
    have hc : Coalgebra.counit (R := k) (Uq.K k (q ^ (1 + 1)) (CartanDatum.typeA 1).weightDatum μ) =
        1 := Uq.counit_K μ
    have e₁ : ((q ^ (μ 0) : kˣ) : k) * ((q ^ (-μ 0) : kˣ) : k) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [hT, hT, hc, one_smul, hK, hK, if_pos rfl, if_neg one_ne_zero, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_tmul, add_zero, add_zero,
      TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, e₁, mul_comm, e₁, one_smul,
      one_smul]
    rfl

/-- The entry `(i, j)` of an operator on the defining representation. -/
def matrixEntry (i j : Fin 2) : Module.Dual k (Module.End k (Fin 2 → k)) :=
  LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single j 1)

variable {𝓡 : RibbonCompletion k (Algebra 1 (q ^ (1 + 1)))} (h : IsStandard 1 q 𝓡)

/-- A value of the R-matrix of the defining representation. -/
theorem rMatrix_definingRep (f : Module.End k (Fin 2 → k)) (a : Fin 2) (y : Fin 2 → k) :
    LinearMap.mul' k k (TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0)
        (LinearMap.rTensor (Fin 2 → k) f ((𝓡.rMatrix (definingRep 1 q hq) (definingRep 1 q hq)
          (category_definingRep h hq) (category_definingRep h hq)).val
            ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] y)))) =
      ((q⁻¹ : kˣ) : k) * (if a = 0 then ((q ^ (1 + 1) : kˣ) : k) else 1) *
        (matrixEntry 1 a f * y 0) := by
  let R : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) := (𝓡.rMatrix (definingRep 1 q hq)
    (definingRep 1 q hq) (category_definingRep h hq) (category_definingRep h hq)).val
  let e : Fin 2 → Fin 2 → k := fun i => Pi.single i 1
  have hR : ∀ a b, R (e a ⊗ₜ[k] e b) = ((q⁻¹ : kˣ) : k) •
      ((if a = b then ((q ^ (1 + 1) : kˣ) : k) else 1) • e a ⊗ₜ[k] e b +
        (if b < a then ((q ^ (1 + 1) : kˣ) : k) - ((q ^ (1 + 1) : kˣ) : k)⁻¹ else 0) •
          e b ⊗ₜ[k] e a) := fun a b => by
    refine (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).injective ?_
    refine (LinearMap.congr_fun (braiding_definingRep h hq) (e a ⊗ₜ[k] e b)).trans ?_
    have := TypeAVector.vectorBraiding_apply (Pi.basisFun k (Fin 2)) ((q⁻¹ : kˣ) : k)
      ((q ^ (1 + 1) : kˣ) : k) a b
    simp only [Pi.basisFun_apply] at this
    refine this.trans ?_
    rw [map_smul, map_add, map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  change LinearMap.mul' k k (TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0)
    (LinearMap.rTensor (Fin 2 → k) f (R (e a ⊗ₜ[k] y)))) = _
  have hy : y = y 0 • e 0 + y 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  conv_lhs => rw [hy, tmul_add, tmul_smul, tmul_smul, map_add, map_smul, map_smul, hR, hR]
  fin_cases a <;> (simp [e, matrixEntry]; ring)

/-- **The quantum determinant of a fusion family is `1`.** -/
theorem quantum_det {X : Type*} [Ring X] [_root_.Algebra k X]
    {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c) :
    entry X (matrixEntry 1 1) (c (definingRep 1 q hq) (category_definingRep h hq)) *
        entry X (matrixEntry 0 0) (c (definingRep 1 q hq) (category_definingRep h hq)) -
      ((q ^ (1 + 1) : kˣ) : k) ^ 2 •
        (entry X (matrixEntry 1 0) (c (definingRep 1 q hq) (category_definingRep h hq)) *
          entry X (matrixEntry 0 1) (c (definingRep 1 q hq) (category_definingRep h hq))) = 1 := by
  set hV := category_definingRep h hq
  let s : Module.End k (Fin 2 → k) ⊗[k] X := c (definingRep 1 q hq) hV
  let R : Module.End k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
    (𝓡.rMatrix (definingRep 1 q hq) (definingRep 1 q hq) hV hV).val
  let F : Module.Dual k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0)
  have hF : ∀ (f : Module.End k (Fin 2 → k)) (a : Fin 2) (y : Fin 2 → k),
      F (LinearMap.rTensor (Fin 2 → k) f (R ((Pi.single a 1 : Fin 2 → k) ⊗ₜ[k] y))) =
        ((q⁻¹ : kˣ) : k) * (if a = 0 then ((q ^ (1 + 1) : kˣ) : k) else 1) *
          (matrixEntry 1 a f * y 0) := rMatrix_definingRep hq h
  let t : Module.Dual k (Module.End k (Fin 2 → k)) ⊗[k] Module.Dual k (Module.End k (Fin 2 → k)) :=
    ((q⁻¹ : kˣ) : k) • (matrixEntry 1 1 ⊗ₜ[k] matrixEntry 0 0 -
      ((q ^ (1 + 1) : kˣ) : k) ^ 2 • (matrixEntry 1 0 ⊗ₜ[k] matrixEntry 0 1))
  have hG : ∀ f g : Module.End k (Fin 2 → k), (F ∘ₗ LinearMap.applyₗ (invariantVector (q := q)))
      (LinearMap.rTensor (Fin 2 → k) f * R * LinearMap.lTensor (Fin 2 → k) g) =
        TensorProduct.dualDistrib k _ _ t (f ⊗ₜ[k] g) := fun f g => by
    simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, Module.End.mul_apply,
      invariantVector, map_sub, map_smul, LinearMap.lTensor_tmul, hF, t, LinearMap.smul_apply,
      LinearMap.sub_apply, TensorProduct.dualDistrib_apply, if_pos, if_neg one_ne_zero, smul_eq_mul]
    simp only [matrixEntry, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      LinearMap.proj_apply]
    ring
  have h₁ := (mul'_entries t hG s s).trans (entry_of_invariant hc hV hV
    (isRepHom_invariantVector hq) F)
  have h₂ : F (R (invariantVector (q := q))) = ((q⁻¹ : kˣ) : k) := by
    have e := fun a y => hF 1 a y
    simp only [Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.id_apply] at e
    simp [invariantVector, e, matrixEntry]
  have h₃ := h₁.trans (congrArg (algebraMap k X) h₂)
  simp only [t, map_smul, map_sub, TensorProduct.map_tmul, LinearMap.mul'_apply,
    Algebra.algebraMap_eq_smul_one] at h₃
  exact smul_right_injective X (Units.ne_zero q⁻¹) h₃

end SlTwo

end FurtherTheory

end
