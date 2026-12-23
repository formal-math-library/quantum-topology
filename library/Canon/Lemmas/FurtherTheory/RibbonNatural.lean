/-
Morphisms and closed two-tensors on the natural module of quantum `sl₂` at `s = 2`.
-/
import Canon.Lemmas.Tilting.RankOneDoubleBraiding
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The natural module of quantum `sl₂` at `s = 2`

Over the rational numbers at `s = 2`, so `q = 4`, let `W` be the natural module as a tilting
module and `v₀`, `v₁` its basis.

* `FurtherTheory.RibbonNatural.false_of_tensor_values`: no endomorphism of `W ⊗ W` sends
  `v₀ ⊗ v₀` to `d (v₀ ⊗ v₀)` and `v₁ ⊗ v₀` to `a (v₀ ⊗ v₁) + b (v₁ ⊗ v₀)` with
  `a + 4 b ≠ 4 d`, because it commutes with `E`.
* `FurtherTheory.RibbonNatural.formula_high_high`, `formula_low_high`, `diagonal_high_high`,
  `diagonal_low_high`, `closed_values`: the product formula and its closures on `W`.
* `FurtherTheory.RibbonNatural.false_of_values`: no endomorphism of `W` has two different
  eigenvalues on `v₀` and `v₁`.
-/

namespace FurtherTheory.RibbonNatural

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct Tilting

/-- The natural module at a rational unit `s`, as a tilting module of quantum `sl₂`. -/
noncomputable abbrev object (s : ℚˣ) :
    (isTilting (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).FullSubcategory :=
  ⟨rankOneWeyl (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) 1,
    isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) ℚ _ _ 1 rfl,
    isTilting_natural (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one⟩

/-- The highest weight vector of the natural module. -/
noncomputable abbrev high (s : ℚˣ) : (object s).obj.V :=
  WeylModule.highestWeightVector (CartanDatum.typeA 1) ℚ
    (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))

/-- The lowest weight vector of the natural module. -/
noncomputable abbrev low (s : ℚˣ) : (object s).obj.V :=
  WeylModule.lowVector (CartanDatum.typeA 1) ℚ
    (s ^ (CartanDatum.typeA 1).index) (fun _ => ((1 : ℕ) : ℤ))

/-- The rational unit `2`. -/
noncomputable abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `E` sends `v₀ ⊗ v₁` to `v₀ ⊗ v₀`. -/
theorem E_high_low (s : ℚˣ) :
    ((object s) ⊗ (object s)).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1))
        ℚ (s ^ (CartanDatum.typeA 1).index) 0 1) (high s ⊗ₜ[ℚ] low s) =
      high s ⊗ₜ[ℚ] high s := by
  have hEv : (object s).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) 0 1) (high s) = 0 :=
    WeylModule.action_E_one_highestWeightVector _ ℚ _ _ 0
  have hEu : (object s).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) 0 1) (low s) = high s :=
    WeylModule.action_E_one_lowVector _ ℚ _ _ Nat.cast_one 0
  change Hopf.tensorRep (object s).obj.ρ (object s).obj.ρ _ (high s ⊗ₜ[ℚ] low s) = _
  simp [Hopf.tensorRep, RestrictedUq.comul_E_one, Module.endTensorEndAlgHom_apply, hEv, hEu]

/-- At `q = 4`, `E` sends `v₁ ⊗ v₀` to `4 (v₀ ⊗ v₀)`. -/
theorem E_low_high :
    ((object two) ⊗ (object two)).obj.ρ
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
          (two ^ (CartanDatum.typeA 1).index) 0 1) (low two ⊗ₜ[ℚ] high two) =
      (4 : ℚ) • (high two ⊗ₜ[ℚ] high two) := by
  have hEv : (object two).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) 0 1) (high two) = 0 :=
    WeylModule.action_E_one_highestWeightVector _ ℚ _ _ 0
  have hEu : (object two).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) 0 1) (low two) = high two :=
    WeylModule.action_E_one_lowVector _ ℚ _ _ Nat.cast_one 0
  have hKv : (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))
      (high two) = (4 : ℚ) • high two := by
    have h := RestrictedUq.action_K_twoRho_typeA_one_highestWeightVector ℚ two
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one
    rw [CartanDatum.twoRho_typeA_one] at h
    change _ = (4 : ℚ) • high two
    refine h.trans ?_
    norm_num [two]
    rfl
  change Hopf.tensorRep (object two).obj.ρ (object two).obj.ρ _ (low two ⊗ₜ[ℚ] high two) = _
  simp [Hopf.tensorRep, RestrictedUq.comul_E_one, Module.endTensorEndAlgHom_apply, hEv, hEu]
  exact (congrArg (high two ⊗ₜ[ℚ] ·) hKv).trans (TensorProduct.tmul_smul _ _ _)

/-- An endomorphism of `W ⊗ W` at `s = 2` with value `d (v₀ ⊗ v₀)` at `v₀ ⊗ v₀` and
`a (v₀ ⊗ v₁) + b (v₁ ⊗ v₀)` at `v₁ ⊗ v₀` has `a + 4 b = 4 d`. -/
theorem false_of_tensor_values (f : object two ⊗ object two ⟶ object two ⊗ object two)
    (a b d : ℚ) (hd : f.hom.1 (high two ⊗ₜ[ℚ] high two) = d • (high two ⊗ₜ[ℚ] high two))
    (hab : f.hom.1 (low two ⊗ₜ[ℚ] high two) =
      a • (high two ⊗ₜ[ℚ] low two) + b • (low two ⊗ₜ[ℚ] high two))
    (h : a + 4 * b ≠ 4 * d) : False := by
  let E := ((object two) ⊗ (object two)).obj.ρ
    (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) 0 1)
  have hc : E (f.hom.1 (low two ⊗ₜ[ℚ] high two)) = f.hom.1 (E (low two ⊗ₜ[ℚ] high two)) :=
    (LinearMap.congr_fun (f.hom.2 _) _).symm
  rw [hab, map_add, map_smul, map_smul, E_high_low, E_low_high, map_smul, hd] at hc
  have h4 : (a + 4 * b - 4 * d) • (high two ⊗ₜ[ℚ] high two) = 0 := by
    linear_combination (norm := module) hc
  exact natural_hw_tmul_hw_ne_zero two ((smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h))

/-- An endomorphism of `W` is a scalar on the vectors `v₀` and `v₁`: its eigenvalues on them
are equal. -/
theorem false_of_values (s : ℚˣ) (f : object s ⟶ object s) (a b : ℚ)
    (ha : f.hom.1 (high s) = a • high s) (hb : f.hom.1 (low s) = b • low s) (h : a ≠ b) :
    False := by
  let E := (object s).obj.ρ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
    (s ^ (CartanDatum.typeA 1).index) 0 1)
  have hE : E (low s) = high s := WeylModule.action_E_one_lowVector _ ℚ _ _ Nat.cast_one 0
  have hc : f.hom.1 (E (low s)) = E (f.hom.1 (low s)) := LinearMap.congr_fun (f.hom.2 _) _
  rw [hb, map_smul, hE, ha] at hc
  have h2 : (a - b) • high s = 0 := by rw [sub_smul, hc, sub_self]
  refine natural_hw_tmul_hw_ne_zero s (?_ : high s ⊗ₜ[ℚ] high s = 0)
  rw [(smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h), TensorProduct.zero_tmul]

/-- If `K_μ` multiplies a vector of `W` by `c`, then `K_{-μ}` multiplies it by the inverse `d`
of `c`. -/
theorem apply_K_neg_of_apply_K {s : ℚˣ} {c d : ℚ} (μ : Fin 1 →₀ ℤ) {x : (object s).obj.V}
    (h : (object s).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) μ) x = c • x) (hcd : d * c = 1) :
    (object s).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) (-μ)) x = d • x := by
  let Kn := (object s).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (s ^ (CartanDatum.typeA 1).index) (-μ))
  have hx : c • Kn x = x := by
    rw [← map_smul, ← h, ← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_K, neg_add_cancel,
      RestrictedUq.K_zero, map_one, Module.End.one_apply]
  calc
    Kn x = (d * c) • Kn x := by rw [hcd, one_smul]
    _ = d • x := by rw [mul_smul, hx]

/-- At `q = 4`, `K_{-2ρ}` multiplies `v₀` by `1 / 4`. -/
theorem action_K_neg_twoRho_high :
    (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) (-(CartanDatum.typeA 1).twoRho)) (high two) =
      (1 / 4 : ℚ) • high two := by
  have h : (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) (CartanDatum.typeA 1).twoRho) (high two) =
      (4 : ℚ) • high two := by
    refine (RestrictedUq.action_K_twoRho_typeA_one_highestWeightVector ℚ two
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one).trans ?_
    norm_num [two]
    rfl
  exact apply_K_neg_of_apply_K (CartanDatum.typeA 1).twoRho h (by norm_num)

/-- At `q = 4`, `K_{-2ρ}` multiplies `v₁` by `4`. -/
theorem action_K_neg_twoRho_low :
    (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) (-(CartanDatum.typeA 1).twoRho)) (low two) =
      (4 : ℚ) • low two := by
  have h : (object two).obj.ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (two ^ (CartanDatum.typeA 1).index) (CartanDatum.typeA 1).twoRho) (low two) =
      (1 / 4 : ℚ) • low two := by
    refine (RestrictedUq.action_K_twoRho_typeA_one_lowVector ℚ two
      (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one).trans ?_
    norm_num [two]
    rfl
  exact apply_K_neg_of_apply_K (CartanDatum.typeA 1).twoRho h (by norm_num)

section Formula

variable (s : ℚˣ) (χ : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℚ) (v : Fin 1 → ℚˣ)

/-- A product formula with any diagonal factor and parameters, exchanged, at `v₀ ⊗ v₀`. -/
theorem formula_high_high :
    ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula χ v
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ)
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ) [0])) (high s ⊗ₜ[ℚ] high s) =
      χ (fun _ => 1) (fun _ => 1) • (high s ⊗ₜ[ℚ] high s) := by
  have hP : RestrictedUq.weightProj (object s).obj.ρ =
      WeylModule.naturalProj (CartanDatum.typeA 1) ℚ (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one :=
    funext (RestrictedUq.weightProj_typeA_one_natural ℚ s _ Nat.cast_one)
  rw [hP]
  refine (congrArg (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V)
    (WeylModule.endTensorEnd_rMatrix_natural_hw_hw (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      χ v 0)).trans ?_
  exact (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_smul _ _

/-- A product formula with any diagonal factor and parameters, exchanged, at `v₁ ⊗ v₀`. -/
theorem formula_low_high :
    ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula χ v
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ)
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ) [0])) (low s ⊗ₜ[ℚ] high s) =
      χ (fun _ => -1) (fun _ => 1) • (high s ⊗ₜ[ℚ] low s) +
        (χ (fun _ => 1) (fun _ => -1) * ((v 0 : ℚ) - ((v 0)⁻¹ : ℚˣ))) • (low s ⊗ₜ[ℚ] high s) := by
  have hP : RestrictedUq.weightProj (object s).obj.ρ =
      WeylModule.naturalProj (CartanDatum.typeA 1) ℚ (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one :=
    funext (RestrictedUq.weightProj_typeA_one_natural ℚ s _ Nat.cast_one)
  rw [hP]
  refine (congrArg (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V)
    (WeylModule.endTensorEnd_rMatrix_natural_low_hw (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      χ v 0)).trans ?_
  exact ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_add _ _).trans
    (congrArg₂ (· + ·)
      ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_smul _ _)
      ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_smul _ _))

/-- The diagonal factor alone, exchanged, at `v₀ ⊗ v₀`. -/
theorem diagonal_high_high :
    ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula χ v
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ)
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ) [])) (high s ⊗ₜ[ℚ] high s) =
      χ (fun _ => 1) (fun _ => 1) • (high s ⊗ₜ[ℚ] high s) := by
  have hP : RestrictedUq.weightProj (object s).obj.ρ =
      WeylModule.naturalProj (CartanDatum.typeA 1) ℚ (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one :=
    funext (RestrictedUq.weightProj_typeA_one_natural ℚ s _ Nat.cast_one)
  rw [hP]
  refine (congrArg (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V)
    (WeylModule.endTensorEnd_rMatrix_nil_natural_hw_hw (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      χ v)).trans ?_
  exact (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_smul _ _

/-- The diagonal factor alone, exchanged, at `v₁ ⊗ v₀`. -/
theorem diagonal_low_high :
    ((TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
        (rMatrixFormula χ v
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ)
          (fun i n => (object s).obj.ρ
            (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (fun i n => (object s).obj.ρ
            (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
              (s ^ (CartanDatum.typeA 1).index) i n))
          (RestrictedUq.weightProj (object s).obj.ρ) [])) (low s ⊗ₜ[ℚ] high s) =
      χ (fun _ => -1) (fun _ => 1) • (high s ⊗ₜ[ℚ] low s) := by
  have hP : RestrictedUq.weightProj (object s).obj.ρ =
      WeylModule.naturalProj (CartanDatum.typeA 1) ℚ (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one :=
    funext (RestrictedUq.weightProj_typeA_one_natural ℚ s _ Nat.cast_one)
  rw [hP]
  refine (congrArg (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V)
    (WeylModule.endTensorEnd_rMatrix_nil_natural_low_hw (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      χ v)).trans ?_
  exact (TensorProduct.comm ℚ (object s).obj.V (object s).obj.V).toLinearMap.map_smul _ _

/-- The endomorphism `∑ β g α` of the R-matrix on `v₀` and on `v₁`, for `g v₀ = γ v₀` and
`g v₁ = δ v₁`. -/
theorem closed_values (g : Module.End ℚ (object s).obj.V) (γ δ : ℚ)
    (hg : g (high s) = γ • high s) (hg' : g (low s) = δ • low s) :
    LinearMap.mul' ℚ (Module.End ℚ (object s).obj.V)
        (TensorProduct.comm ℚ (Module.End ℚ (object s).obj.V) (Module.End ℚ (object s).obj.V)
          ((g ⊗ₜ[ℚ] 1) * RestrictedUq.rMatrix (CartanDatum.typeA 1) s (object s).obj.ρ
            (object s).obj.ρ [0])) (high s) = ((s : ℚ) * γ) • high s ∧
      LinearMap.mul' ℚ (Module.End ℚ (object s).obj.V)
        (TensorProduct.comm ℚ (Module.End ℚ (object s).obj.V) (Module.End ℚ (object s).obj.V)
          ((g ⊗ₜ[ℚ] 1) * RestrictedUq.rMatrix (CartanDatum.typeA 1) s (object s).obj.ρ
            (object s).obj.ρ [0])) (low s) =
        ((s : ℚ) * δ + (s : ℚ)⁻¹ * ((s : ℚ) ^ 2 - ((s : ℚ) ^ 2)⁻¹) * γ) • low s := by
  have hP : RestrictedUq.weightProj (object s).obj.ρ =
      WeylModule.naturalProj (CartanDatum.typeA 1) ℚ (s ^ (CartanDatum.typeA 1).index)
        (fun _ => ((1 : ℕ) : ℤ)) Nat.cast_one :=
    funext (RestrictedUq.weightProj_typeA_one_natural ℚ s _ Nat.cast_one)
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong, RestrictedUq.rMatrixAlong_eq_rMatrix, hP]
  constructor
  · refine (WeylModule.mul'_comm_rMatrix_natural_hw (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      _ _ 0 g γ hg).trans ?_
    simp [CartanDatum.scaledWeightForm_typeA_one]
    rfl
  · refine (WeylModule.mul'_comm_rMatrix_natural_low (CartanDatum.typeA 1) ℚ _ _ Nat.cast_one
      _ _ 0 g γ δ hg hg').trans ?_
    simp [CartanDatum.scaledWeightForm_typeA_one, RestrictedUq.parameter_typeA_one]
    rfl

end Formula

end FurtherTheory.RibbonNatural
