/-
Central group-like elements of a deformation of `U(g)[[h]]`.
-/
import Canon.Lemmas.DrinfeldCategory.UhCoproductModH
import Canon.Lemmas.Lie.PrimitiveElements
import Canon.Lemmas.Hadic.TensorSquareBijective

/-!
# Central group-like elements of a deformation of `U(g)[[h]]`

Let `g` be a Lie algebra over a field `k` of characteristic zero that embeds into its enveloping
algebra and has trivial centre, and let `Δ'` be a coproduct on the algebra `U(g)[[h]]` of formal
series, with values in the completed tensor square, whose constant term on the elements `x` of
`g` is `x ⊗ 1 + 1 ⊗ x`.  Then a central element `Z` with `Δ' Z = Z ⊗̂ Z` and constant term `1`
is `1`.

If `Z ≠ 1`, write `Z = 1 + hᵐ W` with `m ≥ 1` and the constant term `w` of `W` not zero.  The
coefficient of `hᵐ` in `Δ' Z = Z ⊗̂ Z` says that `w` is primitive for the coproduct of `U(g)`,
so `w` lies in `g` (`UniversalEnvelopingAlgebra.mem_range_ι_of_comul_eq`); the coefficient of
`hᵐ` in `Z a = a Z` says that `w` is central; a central element of `g` is zero.

## Main results

* `Hadic.tmul_one_add_smul_one_add_smul`: the expansion of `(1 + r a) ⊗̂ (1 + r b)`.
* `Hadic.FormalSeries.eq_one_of_comul_eq_tmul_of_central`: the statement above.
-/

open PowerSeries
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Hadic

/-- `(1 + r a) ⊗̂ (1 + r b) = 1 + r (a ⊗̂ 1 + 1 ⊗̂ b + r (a ⊗̂ b))`. -/
theorem tmul_one_add_smul_one_add_smul (k : Type*) [CommRing k] {A B : Type*} [Ring A]
    [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] (r : k⟦X⟧) (a : A) (b : B) :
    tmul k (1 + r • a) (1 + r • b) =
      1 + r • (tmul k a 1 + tmul k 1 b + r • tmul k a b) := by
  rw [add_tmul, tmul_add, tmul_add, tmul_one_one, tmul_smul, smul_tmul, smul_tmul, tmul_smul,
    smul_add, smul_add]
  abel

end Hadic

namespace Hadic.FormalSeries

open UniversalEnvelopingAlgebra

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]

omit [CharZero k] in
/-- The coefficient of `hⁿ` of the series over the tensor square attached to `hⁿ • y` is the
constant term of the series attached to `y`. -/
theorem coeff_tensorSquare_X_pow_smul (n : ℕ)
    (y : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g))) :
    coeff n (toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
        ((X ^ n : k⟦X⟧) • y))) =
      constantCoeff (toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g) y)) := by
  rw [map_smul, toPowerSeries_X_pow_smul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply]

/-- **A central group-like element with constant term `1` is `1`.**  Let `Δ'` be a coproduct on
`U(g)[[h]]`, over a field of characteristic zero, whose constant term on the elements `x` of
`g` is `x ⊗ 1 + 1 ⊗ x`, and let `g` embed into `U(g)` and have trivial centre.  A central
element `Z` with `Δ' Z = Z ⊗̂ Z` and constant term `1` is `1`. -/
theorem eq_one_of_comul_eq_tmul_of_central
    (Δ' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
        (FormalSeries (UniversalEnvelopingAlgebra k g)))
    (hΔ' : ∀ x : g, coeff 0 (toPowerSeries
      (tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Δ' (toPowerSeries.symm (PowerSeries.C (ι k x)))))) = diag k g 2 x)
    (hι : Function.Injective (ι k : g → UniversalEnvelopingAlgebra k g))
    (hg : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0)
    {Z : FormalSeries (UniversalEnvelopingAlgebra k g)}
    (hZ : Δ' Z = tmul k Z Z) (hc : ∀ a, Z * a = a * Z)
    (h1 : constantCoeff (toPowerSeries Z) = 1) : Z = 1 := by
  -- the constant terms
  let c₀ : FormalSeries (UniversalEnvelopingAlgebra k g) →+* UniversalEnvelopingAlgebra k g :=
    (constantCoeff (R := UniversalEnvelopingAlgebra k g)).comp
      (toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
  let c₂ : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g)) →+*
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
    (constantCoeff (R := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).comp
      ((toPowerSeries (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).toRingHom.comp
      (tensorSquare k (UniversalEnvelopingAlgebra k g) : _ →+* _))
  let κ : UniversalEnvelopingAlgebra k g →+* FormalSeries (UniversalEnvelopingAlgebra k g) :=
    (toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp PowerSeries.C
  have hc₂X : ∀ z, c₂ ((X : k⟦X⟧) • z) = 0 := fun z =>
    QuantumGroup.UhB.constantCoeff_tensorSquare_X_smul z
  have hc₂t : ∀ a b', c₂ (tmul k a b') =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (c₀ a) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (c₀ b') :=
    fun a b' => QuantumGroup.UhB.constantCoeff_tensorSquare_tmul a b'
  have hsplit : ∀ y : FormalSeries (UniversalEnvelopingAlgebra k g),
      y = κ (c₀ y) + (X : k⟦X⟧) • (toPowerSeries.symm
        (PowerSeries.mk fun p => coeff (p + 1) (toPowerSeries y))) := by
    intro y
    apply toPowerSeries.injective
    rw [map_add, toPowerSeries_smul, map_X, RingEquiv.apply_symm_apply, add_comm]
    exact PowerSeries.eq_X_mul_shift_add_const _
  have hstep : ∀ y, c₂ (Δ' y) = c₂ (Δ' (κ (c₀ y))) := by
    intro y
    conv_lhs => rw [hsplit y]
    rw [map_add, map_smul, map_add, hc₂X, add_zero]
  -- the algebra map `u ↦` constant term of `Δ'(u)` is the coproduct of `U(g)`
  let ρ : UniversalEnvelopingAlgebra k g →ₐ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
    { c₂.comp ((Δ' : _ →+* _).comp κ) with
      commutes' := fun a => by
        have h1 : κ (algebraMap k (UniversalEnvelopingAlgebra k g) a) =
            algebraMap k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g))
              (PowerSeries.C a) := by
          apply toPowerSeries.injective
          rw [algebraMap_apply, map_C]
          rfl
        change c₂ (Δ' (κ (algebraMap k (UniversalEnvelopingAlgebra k g) a))) = _
        rw [h1, AlgHom.commutes]
        change constantCoeff (toPowerSeries
          (tensorSquare k (UniversalEnvelopingAlgebra k g)
            (algebraMap k⟦X⟧ _ (PowerSeries.C a)))) = _
        rw [AlgHom.commutes, algebraMap_apply, map_C,
          ← coeff_zero_eq_constantCoeff_apply, coeff_zero_C] }
  have hρ : ρ = comul k g := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    change c₂ (Δ' (κ (ι k x))) = comul k g (ι k x)
    have h := hΔ' x
    rw [coeff_zero_eq_constantCoeff_apply] at h
    change c₂ (Δ' (κ (ι k x))) = legSum k g 2 Finset.univ x at h
    rw [h, comul_apply_ι, legSum_apply, Fin.sum_univ_two]
  have hcomul : ∀ y, c₂ (Δ' y) = comul k g (c₀ y) := fun y =>
    (hstep y).trans (AlgHom.congr_fun hρ (c₀ y))
  -- the first coefficient of `Z - 1` that does not vanish
  by_contra hne
  have hex : ∃ m, coeff (m + 1) (toPowerSeries Z) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply toPowerSeries.injective
    ext n
    rw [map_one, coeff_one]
    rcases n with _ | n
    · rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply, h1]
    · rw [if_neg (Nat.succ_ne_zero n), hcon]
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m, coeff (m + 1) (toPowerSeries Z) ≠ 0 ∧
      ∀ j, j < m → coeff (j + 1) (toPowerSeries Z) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  obtain ⟨W, hW0, hZW⟩ : ∃ W : FormalSeries (UniversalEnvelopingAlgebra k g),
      c₀ W = coeff (m + 1) (toPowerSeries Z) ∧ Z = 1 + (X ^ (m + 1) : k⟦X⟧) • W := by
    refine ⟨toPowerSeries.symm (PowerSeries.mk fun p => coeff (p + (m + 1)) (toPowerSeries Z)),
      ?_, ?_⟩
    · change constantCoeff (toPowerSeries (toPowerSeries.symm
        (PowerSeries.mk fun p => coeff (p + (m + 1)) (toPowerSeries Z)))) = _
      rw [RingEquiv.apply_symm_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add]
    · apply toPowerSeries.injective
      ext n
      rw [map_add, map_one, toPowerSeries_X_pow_smul, map_add, coeff_one, coeff_X_pow_mul',
        RingEquiv.apply_symm_apply]
      rcases n with _ | n
      · rw [if_pos rfl, if_neg (by omega), add_zero, coeff_zero_eq_constantCoeff_apply, h1]
      · rw [if_neg (Nat.succ_ne_zero n), zero_add]
        split_ifs with h
        · rw [coeff_mk, Nat.sub_add_cancel h]
        · exact hmin n (by omega)
  -- `c₀ W` is primitive
  have hprim : comul k g (c₀ W) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (c₀ W) +
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (c₀ W) := by
    have e1 : Δ' Z = 1 + (X ^ (m + 1) : k⟦X⟧) • Δ' W := by
      conv_lhs => rw [hZW]
      rw [map_add, map_one, map_smul]
    have e2 : tmul k Z Z = 1 + (X ^ (m + 1) : k⟦X⟧) •
        (tmul k W 1 + tmul k 1 W + (X ^ (m + 1) : k⟦X⟧) • tmul k W W) := by
      conv_lhs => rw [hZW]
      exact tmul_one_add_smul_one_add_smul k _ W W
    have e3 : (X ^ (m + 1) : k⟦X⟧) • Δ' W = (X ^ (m + 1) : k⟦X⟧) •
        (tmul k W 1 + tmul k 1 W + (X ^ (m + 1) : k⟦X⟧) • tmul k W W) :=
      add_left_cancel ((e1.symm.trans hZ).trans e2)
    have e5' : constantCoeff (toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Δ' W))) =
        constantCoeff (toPowerSeries (tensorSquare k (UniversalEnvelopingAlgebra k g)
          (tmul k W 1 + tmul k 1 W + (X ^ (m + 1) : k⟦X⟧) • tmul k W W))) := by
      rw [← coeff_tensorSquare_X_pow_smul (m + 1), ← coeff_tensorSquare_X_pow_smul (m + 1), e3]
    have e5 : c₂ (Δ' W) = c₂ (tmul k W 1 + tmul k 1 W +
        (X ^ (m + 1) : k⟦X⟧) • tmul k W W) := e5'
    have e6 : c₂ ((X ^ (m + 1) : k⟦X⟧) • tmul k W W) = 0 := by
      rw [pow_succ', mul_smul]
      exact hc₂X _
    have e8 : c₂ (tmul k W 1) = PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (c₀ W) :=
      (hc₂t W 1).trans (by rw [map_one, map_one, mul_one])
    have e9 : c₂ (tmul k 1 W) = PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (c₀ W) :=
      (hc₂t 1 W).trans (by rw [map_one, map_one, one_mul])
    calc comul k g (c₀ W) = c₂ (Δ' W) := (hcomul W).symm
      _ = c₂ (tmul k W 1 + tmul k 1 W + (X ^ (m + 1) : k⟦X⟧) • tmul k W W) := e5
      _ = c₂ (tmul k W 1 + tmul k 1 W) + c₂ ((X ^ (m + 1) : k⟦X⟧) • tmul k W W) :=
        map_add c₂ _ _
      _ = c₂ (tmul k W 1 + tmul k 1 W) + 0 := congrArg (fun z => _ + z) e6
      _ = c₂ (tmul k W 1 + tmul k 1 W) := add_zero _
      _ = c₂ (tmul k W 1) + c₂ (tmul k 1 W) := map_add c₂ _ _
      _ = _ := congrArg₂ (fun z z' => z + z') e8 e9
  obtain ⟨y, hy⟩ := mem_range_ι_of_comul_eq k g hprim
  -- `c₀ W` is central
  have hcent : ∀ u : UniversalEnvelopingAlgebra k g, c₀ W * u = u * c₀ W := by
    intro u
    have e := congrArg (fun z => coeff (m + 1) (toPowerSeries z)) (hc (κ u))
    simp only [map_mul] at e
    have hκ : toPowerSeries (κ u) = PowerSeries.C u := RingEquiv.apply_symm_apply _ _
    rw [hκ, coeff_mul_C, coeff_C_mul] at e
    rw [hW0]
    exact e
  have hy0 : y = 0 := hg y fun x => by
    apply hι
    rw [LieHom.map_lie, map_zero, Ring.lie_def, hy, hcent, sub_self]
  apply hm
  rw [← hW0, ← hy, hy0, map_zero]

end Hadic.FormalSeries
