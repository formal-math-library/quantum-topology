/-
The product formula with its diagonal factor applied first, on quantum `sl₂` at `s = 2`.
-/
import Canon.Lemmas.FurtherTheory.RibbonNatural
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.Ribbon.Monoidal

/-!
# The diagonal factor applied before the root vectors

The R-matrix of the coproduct `Δ E = E ⊗ K + 1 ⊗ E` is the diagonal factor times the product over
the roots.  In the other order the map on `W ⊗ (W ⊗ W)`, `W` the natural module of quantum `sl₂`,
followed by the exchange of the factors, does not commute with `E`.

* `FurtherTheory.RibbonNatural.diagonalFirst_apply_tmul`: the value of that map on the tensor of
  two weight vectors, in quantum `sl₂`, when `E^(t)`, `t ≥ 2`, vanish on the first module.
* `FurtherTheory.RibbonNatural.false_of_diagonal_first`: the contradiction at `s = 2`.
-/

namespace FurtherTheory.RibbonNatural

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct Tilting

section Value

variable (s : ℚˣ) {V V' : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [Module.Finite ℚ V']
  (ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
    (s ^ (CartanDatum.typeA 1).index) →ₐ[ℚ] Module.End ℚ V)
  (σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
    (s ^ (CartanDatum.typeA 1).index) →ₐ[ℚ] Module.End ℚ V')

/-- The product over the root after the diagonal factor, followed by the exchange, sends `a ⊗ b`,
of weights `x` and `y`, to `q^(x, y) (b ⊗ a + (q - q⁻¹) b' ⊗ a')`, for `a' = E a`, `b' = F b`. -/
theorem diagonalFirst_apply_tmul (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ)
    (hE : ∀ t, 2 ≤ t → ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) 0 t) = 0)
    {x y x' y' : Fin 1 → ℤ} {a a' : V} {b b' : V'}
    (ha : a ∈ RestrictedUq.weightSpace ρ x) (hb : b ∈ RestrictedUq.weightSpace σ y)
    (ha' : a' ∈ RestrictedUq.weightSpace ρ x') (hb' : b' ∈ RestrictedUq.weightSpace σ y')
    (hEa : ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) 0 1) a = a')
    (hFb : σ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) 0 1) b = b') :
    ((TensorProduct.comm ℚ V V').toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula (fun _ _ => (1 : ℚ)) (RestrictedUq.qRoot (CartanDatum.typeA 1) s)
            (fun i n => ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
            (fun i n => ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
            (RestrictedUq.weightProj ρ)
            (fun i n => σ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
            (fun i n => σ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
            (RestrictedUq.weightProj σ) [0] *
          RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s ρ σ [])) (a ⊗ₜ[ℚ] b) =
      ((s ^ (CartanDatum.typeA 1).scaledWeightForm x y : ℚˣ) : ℚ) • (b ⊗ₜ[ℚ] a +
        ((RestrictedUq.qRoot (CartanDatum.typeA 1) s 0 : ℚ) -
          ((RestrictedUq.qRoot (CartanDatum.typeA 1) s 0)⁻¹ : ℚˣ)) • (b' ⊗ₜ[ℚ] a')) := by
  have diag : ∀ (χ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℚ) {x y : Fin 1 → ℤ} {a : V} {b : V'},
      a ∈ RestrictedUq.weightSpace ρ x → b ∈ RestrictedUq.weightSpace σ y →
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (∑ᶠ z : (Fin 1 → ℤ) × (Fin 1 → ℤ), χ z.1 z.2 •
          (RestrictedUq.weightProj ρ z.1 ⊗ₜ[ℚ] RestrictedUq.weightProj σ z.2))
        (a ⊗ₜ[ℚ] b) = χ x y • (a ⊗ₜ[ℚ] b) := fun χ x y a b ha hb =>
    RestrictedUq.endTensorEnd_finsum_weightProj_apply_tmul (CartanDatum.typeA 1) s
      RestrictedUq.finite_support_weightProj RestrictedUq.finite_support_weightProj χ ha
      (hρ.isCompl_weightSpace _) hb (hσ.isCompl_weightSpace _)
  rw [LinearMap.comp_apply, map_mul, Module.End.mul_apply,
    RestrictedUq.rMatrixAlong_eq_rMatrix, QuantumGroup.rMatrix_nil,
    diag (fun x y => ((s ^ (CartanDatum.typeA 1).scaledWeightForm x y : ℚˣ) : ℚ)) ha hb,
    QuantumGroup.rMatrix_singleton _ _ _ _ _ _ _ _ _
      (by rw [RestrictedUq.E_zero, map_one]) (by rw [RestrictedUq.F_zero, map_one])
      (fun t ht => Or.inl (hE t ht))]
  have h1 := diag (fun _ _ => (1 : ℚ)) ha hb
  have h2 := diag (fun _ _ => (1 : ℚ)) ha' hb'
  simp only [one_smul] at h1 h2
  simp only [map_smul, map_mul, map_add, Algebra.TensorProduct.one_def, Module.End.mul_apply,
    LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, hEa, hFb,
    h1, h2, one_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

end Value

section Contradiction

variable [(isTilting (CartanDatum.typeA 1) (two ^ (CartanDatum.typeA 1).index)).IsMonoidal]

/-- The tensor `v₁ ⊗ v₀ + (1 / 4) v₀ ⊗ v₁`, the image of `v₀ ⊗ v₀` under `F` at `q = 4`. -/
noncomputable abbrev middle : (object two ⊗ object two).obj.V :=
  low two ⊗ₜ[ℚ] high two + (1 / 4 : ℚ) • (high two ⊗ₜ[ℚ] low two)

/-- `F` sends `v₀ ⊗ v₀` to `middle`. -/
theorem F_high_high :
    (object two ⊗ object two).obj.ρ
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
          (two ^ (CartanDatum.typeA 1).index) 0 1) (high two ⊗ₜ[ℚ] high two) = middle := by
  have hFv : (object two).obj.ρ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) 0 1) (high two) = low two :=
    WeylModule.action_F_one_highestWeightVector _ ℚ _ _ _
  have hKv : (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index)
      (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) (high two) =
      (1 / 4 : ℚ) • high two := by
    have h := action_K_neg_twoRho_high
    rw [CartanDatum.twoRho_typeA_one] at h
    exact h
  change Hopf.tensorRep (object two).obj.ρ (object two).obj.ρ _ (high two ⊗ₜ[ℚ] high two) = _
  simp [Hopf.tensorRep, RestrictedUq.comul_F_one, Module.endTensorEndAlgHom_apply, hFv]
  exact (congrArg (· ⊗ₜ[ℚ] low two) hKv).trans
    ((TensorProduct.smul_tmul' _ _ _).symm.trans (by norm_num))

/-- No morphism `W ⊗ (W ⊗ W) ⟶ (W ⊗ W) ⊗ W` at `s = 2` is the product over the root after the
diagonal factor, followed by the exchange: at `v₁ ⊗ (v₀ ⊗ v₀)` it would not commute with `E`. -/
theorem false_of_diagonal_first
    (f : object two ⊗ (object two ⊗ object two) ⟶ (object two ⊗ object two) ⊗ object two)
    (hf : f.hom.1 = (TensorProduct.comm ℚ (object two).obj.V
        (object two ⊗ object two).obj.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula (fun _ _ => (1 : ℚ)) (RestrictedUq.qRoot (CartanDatum.typeA 1) two)
            (fun i n => (object two).obj.ρ
              (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
                (two ^ (CartanDatum.typeA 1).index) i n))
            (fun i n => (object two).obj.ρ
              (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
                (two ^ (CartanDatum.typeA 1).index) i n))
            (RestrictedUq.weightProj (object two).obj.ρ)
            (fun i n => (object two ⊗ object two).obj.ρ
              (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
                (two ^ (CartanDatum.typeA 1).index) i n))
            (fun i n => (object two ⊗ object two).obj.ρ
              (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
                (two ^ (CartanDatum.typeA 1).index) i n))
            (RestrictedUq.weightProj (object two ⊗ object two).obj.ρ) [0] *
          RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) two (object two).obj.ρ
            (object two ⊗ object two).obj.ρ [])) : False := by
  let v : (object two).obj.V := high two
  let u : (object two).obj.V := low two
  let vv : (object two ⊗ object two).obj.V := high two ⊗ₜ[ℚ] high two
  let R := RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
    (two ^ (CartanDatum.typeA 1).index) 0 1
  have hv : v ∈ RestrictedUq.weightSpace (object two).obj.ρ (fun _ => (1 : ℤ)) :=
    WeylModule.highestWeightVector_mem_weightSpace (CartanDatum.typeA 1) ℚ _
      (fun _ => ((1 : ℕ) : ℤ))
  have hu : u ∈ RestrictedUq.weightSpace (object two).obj.ρ (fun _ => (-1 : ℤ)) :=
    WeylModule.lowVector_mem_weightSpace (CartanDatum.typeA 1) ℚ _
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one rfl
  have hvv : vv ∈ RestrictedUq.weightSpace (object two ⊗ object two).obj.ρ
      ((fun _ => (1 : ℤ)) + fun _ => (1 : ℤ)) :=
    RestrictedUq.tmul_mem_weightSpace hv hv
  have hmid : (middle : (object two ⊗ object two).obj.V) ∈
      RestrictedUq.weightSpace (object two ⊗ object two).obj.ρ
        ((fun _ => (-1 : ℤ)) + fun _ => (1 : ℤ)) := by
    refine Submodule.add_mem _ (RestrictedUq.tmul_mem_weightSpace hu hv)
      (Submodule.smul_mem _ _ ?_)
    rw [add_comm]
    exact RestrictedUq.tmul_mem_weightSpace hv hu
  have hE : ∀ t, 2 ≤ t → (object two).obj.ρ
      (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
        (two ^ (CartanDatum.typeA 1).index) 0 t) = 0 := fun t ht =>
    WeylModule.action_E_of_two_le _ ℚ _ _ Nat.cast_one 0 ht
  have hEu : (object two).obj.ρ R u = v := WeylModule.action_E_one_lowVector _ ℚ _ _ Nat.cast_one 0
  have hEv : (object two).obj.ρ R v = 0 := WeylModule.action_E_one_highestWeightVector _ ℚ _ _ 0
  have fu : f.hom.1 (u ⊗ₜ[ℚ] vv) =
      (1 / 4 : ℚ) • (vv ⊗ₜ[ℚ] u + (15 / 4 : ℚ) • (middle ⊗ₜ[ℚ] v)) := by
    rw [hf]
    refine (diagonalFirst_apply_tmul two (object two).obj.ρ (object two ⊗ object two).obj.ρ
      (object two).property.1 (object two ⊗ object two).property.1 hE hu hvv hv hmid hEu
      F_high_high).trans ?_
    norm_num [two, RestrictedUq.qRoot, CartanDatum.index_typeA_one,
      CartanDatum.scaledWeightForm_typeA_one, show (CartanDatum.typeA 1).d 0 = 1 from rfl]
  have fv : f.hom.1 (v ⊗ₜ[ℚ] vv) = (4 : ℚ) • (vv ⊗ₜ[ℚ] v) := by
    rw [hf]
    refine (diagonalFirst_apply_tmul two (object two).obj.ρ (object two ⊗ object two).obj.ρ
      (object two).property.1 (object two ⊗ object two).property.1 hE hv hvv
      (Submodule.zero_mem (RestrictedUq.weightSpace (object two).obj.ρ 0)) hmid hEv
      F_high_high).trans ?_
    norm_num [two, CartanDatum.scaledWeightForm_typeA_one]
  have hlin : ((object two ⊗ object two) ⊗ object two).obj.ρ R (f.hom.1 (u ⊗ₜ[ℚ] vv)) =
      f.hom.1 ((object two ⊗ (object two ⊗ object two)).obj.ρ R (u ⊗ₜ[ℚ] vv)) :=
    (LinearMap.congr_fun (f.hom.2 _) _).symm
  have hKv : (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index)
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v = (4 : ℚ) • v := by
    have h := RestrictedUq.action_K_twoRho_typeA_one_highestWeightVector ℚ two
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one
    rw [CartanDatum.twoRho_typeA_one] at h
    refine h.trans ?_
    norm_num [two]
    rfl
  have hEmid : (object two ⊗ object two).obj.ρ R middle = (17 / 4 : ℚ) • vv :=
    ((((object two ⊗ object two).obj.ρ R).map_add _ _).trans (congrArg₂ (· + ·) E_low_high
      ((((object two ⊗ object two).obj.ρ R).map_smul _ _).trans
        (congrArg ((1 / 4 : ℚ) • ·) (E_high_low two))))).trans
      ((add_smul _ _ _).symm.trans (by norm_num; rfl))
  have hEvv : (object two ⊗ object two).obj.ρ R vv = 0 := by
    change Hopf.tensorRep (object two).obj.ρ (object two).obj.ρ R (v ⊗ₜ[ℚ] v) = 0
    simp [R, Hopf.tensorRep, RestrictedUq.comul_E_one, Module.endTensorEndAlgHom_apply]
    rw [show (object two).obj.ρ _ v = 0 from hEv]
    simp
  have hKvv : (object two ⊗ object two).obj.ρ
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
        (two ^ (CartanDatum.typeA 1).index)
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) vv = (16 : ℚ) • vv := by
    change Hopf.tensorRep (object two).obj.ρ (object two).obj.ρ _ (v ⊗ₜ[ℚ] v) = _
    rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (RestrictedUq.isGroupLikeElem_K _ ℚ _ _),
      TensorProduct.map_tmul, hKv, TensorProduct.smul_tmul_smul]
    norm_num
    rfl
  have e1 : (object two ⊗ (object two ⊗ object two)).obj.ρ R (u ⊗ₜ[ℚ] vv) =
      (16 : ℚ) • (v ⊗ₜ[ℚ] vv) := by
    change Hopf.tensorRep (object two).obj.ρ (object two ⊗ object two).obj.ρ R (u ⊗ₜ[ℚ] vv) = _
    rw [Hopf.tensorRep]
    simp only [R, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_E_one,
      map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_one,
      Module.End.one_apply, hEu, hKvv, hEvv, TensorProduct.tmul_smul, TensorProduct.tmul_zero,
      add_zero]
  have e2 : ((object two ⊗ object two) ⊗ object two).obj.ρ R (vv ⊗ₜ[ℚ] u) = vv ⊗ₜ[ℚ] v := by
    change Hopf.tensorRep (object two ⊗ object two).obj.ρ (object two).obj.ρ R (vv ⊗ₜ[ℚ] u) = _
    rw [Hopf.tensorRep]
    simp only [R, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_E_one,
      map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_one,
      Module.End.one_apply, hEu, hEvv, TensorProduct.zero_tmul, zero_add]
  have e3 : ((object two ⊗ object two) ⊗ object two).obj.ρ R (middle ⊗ₜ[ℚ] v) =
      (17 : ℚ) • (vv ⊗ₜ[ℚ] v) := by
    change Hopf.tensorRep (object two ⊗ object two).obj.ρ (object two).obj.ρ R (middle ⊗ₜ[ℚ] v) = _
    rw [Hopf.tensorRep]
    simp only [R, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, RestrictedUq.comul_E_one,
      map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_one,
      Module.End.one_apply, hEmid, hKv, hEv, TensorProduct.tmul_zero, add_zero,
      TensorProduct.smul_tmul_smul]
    norm_num
  rw [fu, e1, map_smul, map_add, map_smul, e2, e3, map_smul, fv] at hlin
  have h0 : ((1 / 4 : ℚ) * (1 + 15 / 4 * 17) - 16 * 4) • (vv ⊗ₜ[ℚ] v) = 0 := by
    linear_combination (norm := module) hlin
  have h1 : vv ⊗ₜ[ℚ] v = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
  have hvv0 : vv ≠ 0 := natural_hw_tmul_hw_ne_zero two
  have hv0 : v ≠ 0 := fun h => natural_hw_tmul_hw_ne_zero two
    (show v ⊗ₜ[ℚ] v = 0 by rw [h, TensorProduct.zero_tmul])
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hv0
  have h2 := congrArg ((TensorProduct.rid ℚ _).toLinearMap ∘ₗ
    LinearMap.lTensor (object two ⊗ object two).obj.V φ) h1
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, map_zero] at h2
  exact hvv0 ((smul_eq_zero.1 h2).resolve_left hφ)

end Contradiction

end FurtherTheory.RibbonNatural
