/-
The induced module of the figure-eight knot over a formal parameter.
-/
import Canon.Bridge.Proofs.FigureEightSkein.SequencePairing
import Canon.Lemmas.DAHA.RankOne.AskeyWilsonAction
import Canon.Lemmas.FurtherNotions.NonsymmetricModule.FreeUnique

/-!
# The induced module of the figure-eight knot over a formal parameter

Over the complex Laurent polynomials in `q` there is exactly one module over `A_q ⋊ ℤ/2` that is
free over the Laurent polynomials in `X` and has the skein module `K` of the figure-eight knot as
its symmetric part. It is not `A_q ⊗ K`: that module is not free, and the deformed algebra does not
preserve it inside its localisation.

Pairing with the coloured longitude embeds `K` as a lattice of sequences of Laurent polynomials.
The lattice contains `v = r (X - X⁻¹) p` for the constant sequence `p = 1 / (q² - q⁻²)` and a
constant `r` with `r(1) ≠ 0`. In `A_q ⊗ K` the element `(Y - Y⁻¹) ⊗ v` is moved by `X - X⁻¹` into
the multiples of `q⁴ - 1`, but it is no such multiple itself, as it goes to a sequence with the
value `-2 r`. And `T₀` sends `1 ⊗ v` to a sequence with values outside the Laurent polynomials.

## Main results

* `FurtherNotions.NonsymmetricModule.not_isFreeOverX_figureEight`
* `FurtherNotions.NonsymmetricModule.not_preserved_figureEight`
-/

open Skein DAHA.RankOne DAHA.RankOne.FigureEight
open scoped Manifold TensorProduct LaurentPolynomial
open LaurentPolynomial (C T)

noncomputable section

namespace FurtherNotions.NonsymmetricModule

/-- The value of a complex Laurent polynomial at `1`. -/
abbrev atOne : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) 1

/-- A Laurent polynomial that vanishes at `1` is a multiple of `T - 1`. -/
theorem dvd_of_atOne_eq_zero {r : ℂ[T;T⁻¹]} (h : atOne r = 0) :
    (T 1 - C ((1 : ℂˣ) : ℂ) : ℂ[T;T⁻¹]) ∣ r := by
  have key : ∀ r : ℂ[T;T⁻¹], (T 1 - C ((1 : ℂˣ) : ℂ) : ℂ[T;T⁻¹]) ∣ r - C (atOne r) := fun r => by
    induction r using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add ha hb
    | C_mul_T i a =>
      have h1 := dvd_one_sub_zpow (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit i
      rw [val_unit_T_zpow, IsUnit.unit_spec] at h1
      have h2 := (neg_dvd.2 (dvd_neg.2 h1)).mul_left (C a)
      simpa [mul_sub] using h2
  simpa [h] using key r

variable {F : Type} [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
  {A : (ℂ[T;T⁻¹])ˣ} (hA : (A : ℂ[T;T⁻¹]) = T 1)
  {L : Submodule ℂ[T;T⁻¹] (ℤ → F)} {l : Fin 3 → ℤ → F}

include hA

omit [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F] in
/-- The powers of the parameter take the value `1` at `1`. -/
theorem atOne_zpow (n : ℤ) : atOne ((A ^ n : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = 1 := by
  have h : Units.map (atOne : ℂ[T;T⁻¹] →* ℂ) A = 1 := Units.ext (by simp [hA])
  have h1 : Units.map (atOne : ℂ[T;T⁻¹] →* ℂ) (A ^ n) = 1 := by rw [map_zpow, h, one_zpow]
  exact congrArg Units.val h1

/-- The unknot sequence is moved into the lift of the lattice by a constant that does not vanish at
`q = 1`. -/
theorem exists_smul_unknot_mem (hL : IsLattice A L l) :
    ∃ r : ℂ[T;T⁻¹], atOne r ≠ 0 ∧ r • unknot (param F A) ∈ (seqRep F A).lift L := by
  have hQ := param_zpow_ne_one (F := F) A hA
  let σ := seqRep F A
  let β : ℂ[T;T⁻¹][T;T⁻¹] := coeffB A
  let β' : ℂ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.invert (coeffB A)
  let G : ℂ[T;T⁻¹][T;T⁻¹] := β * β' * (T 1 + T (-1))
  have hu : empty (param F A) ∈ σ.lift L := σ.le_lift hL.fixed hL.symm_mem hL.empty_mem
  have h1 := σ.mono_mem_lift hu 0 1
  -- the inhomogeneous recurrence of the coloured Jones function
  have key : seqEval F A G * unknot (param F A) ∈ σ.lift L := by
    have h3 := (σ.lift L).sub_mem (mul_mem_lift A L β (σ.s_mem_lift h1)) (mul_mem_lift A L β' h1)
    have h4 := (σ.lift L).sub_mem h3 (mul_mem_lift A L
      (β * LaurentPolynomial.invert (coeffA A) - β' * coeffA A) hu)
    convert h4 using 1
    simp only [σ]
    rw [Y_empty_eq hQ, combination_apply]
    simp only [Matrix.cons_val, map_add (seqRep F A).s, seqRep_s_mul, β, β', G]
    simp only [map_add, map_neg, map_sub, map_mul, s_unknot, s_empty, s_extra hQ,
      LaurentPolynomial.invert_T]
    ring
  have hG : specialiseParam 1 G ≠ 0 := fun h => by
    have hinv : atOne (((A ^ 2)⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = 1 := by
      rw [← zpow_natCast, ← zpow_neg]
      exact atOne_zpow hA _
    have hβ : specialiseParam 1 (coeffB A) = -T 2 + T (-2) := by
      rw [coeffB, map_add, map_neg, specialiseParam_C_mul_T, specialiseParam_C_mul_T, hinv, hA]
      simp
    have hT : specialiseParam 1 (T 1 + T (-1)) = T 1 + T (-1) := by
      have h1 := specialiseParam_C_mul_T 1 1 1
      have h2 := specialiseParam_C_mul_T 1 1 (-1)
      simp only [map_one, one_mul] at h1 h2
      rw [map_add, h1, h2]
    have h0 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h
    simp only [G, β, β', map_mul, specialiseParam_invert, hβ, hT] at h0
    simp at h0
    norm_num at h0
  obtain ⟨r, hr, hr'⟩ := hL.exists_smul_basisSeq_mem hA
  have : IsPrincipalIdealRing ℂ[T;T⁻¹] := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  let π : ℂ[T;T⁻¹] := T 1 - C ((1 : ℂˣ) : ℂ)
  have hπ : ¬ IsUnit π := fun h => by
    have h1 := h.map atOne
    simp [π] at h1
  obtain ⟨r', h, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hπ hr).exists_eq_pow_mul_and_not_dvd
  refine ⟨r', fun h0 => hnd (dvd_of_atOne_eq_zero h0), ?_⟩
  have hr0 : r • unknot (param F A) ∈ σ.lift L := hr' 0
  rw [h] at hr0
  generalize multiplicity π r = k at hr0
  induction k with
  | zero => simpa using hr0
  | succ k ih =>
    obtain ⟨m, hm, e⟩ := hL.saturated hA 1 hG hr0
      (m' := (π ^ k * r') • (seqEval F A G * unknot (param F A))) (Submodule.smul_mem _ _ key) (by
        rw [mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ'])
    refine ih ?_
    rw [pow_succ', mul_assoc, mul_smul] at e
    have h5 : (π ^ k * r') • unknot (param F A) = m := sub_eq_zero.1
      (eq_zero_of_smul_eq_zero (T_one_sub_C_ne_zero 1) (by rw [smul_sub]; exact sub_eq_zero.2 e))
    rwa [h5]

section Lattice

variable {P : Type} [AddCommGroup P] [Module ℂ[T;T⁻¹] P]
  {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]] Module.End ℂ[T;T⁻¹] P}
  {Ψ : P →ₗ[ℂ[T;T⁻¹]] (ℤ → F)} (hinj : Function.Injective Ψ)
  (hw : ∀ w v, Ψ (ρ w v) =
    (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v))
  (hL : IsLattice A (LinearMap.range Ψ) l) (hint : ∀ v n, Ψ v n ∈ (algebraMap ℂ[T;T⁻¹] F).range)

omit [IsFractionRing ℂ[T;T⁻¹] F] hA in
include hw hL hint in
/-- The induced module of a lattice maps to the sequences with values in the Laurent polynomials. -/
theorem exists_integral_map :
    ∃ φ : InducedModule ρ →ₗ[ℂ[T;T⁻¹]] (ℤ → F), (∀ m, φ (toInducedModule ρ m) = Ψ m) ∧
      (∀ a x, φ (a • x) = (seqRep F A).crossedHom a (φ x)) ∧
        ∀ x n, φ x n ∈ (algebraMap ℂ[T;T⁻¹] F).range := by
  let σ := seqRep F A
  let W₀ : Submodule ℂ[T;T⁻¹] (ℤ → F) :=
    { carrier := {w | ∀ n, w n ∈ (algebraMap ℂ[T;T⁻¹] F).range}
      add_mem' := fun ha hb n => add_mem (ha n) (hb n)
      zero_mem' := fun n => zero_mem _
      smul_mem' := fun c w hw n => by
        rw [Pi.smul_apply, Algebra.smul_def]
        exact mul_mem ⟨c, rfl⟩ (hw n) }
  let _ : Module (CrossedProduct ℂ[T;T⁻¹] A) (ℤ → F) :=
    Module.compHom _ σ.crossedHom.toRingHom
  have hsm : ∀ (a : CrossedProduct ℂ[T;T⁻¹] A) (w : ℤ → F), a • w = σ.crossedHom a w :=
    fun _ _ => rfl
  have : IsScalarTower ℂ[T;T⁻¹] (CrossedProduct ℂ[T;T⁻¹] A) (ℤ → F) := ⟨fun r a w => by
    rw [hsm, hsm, map_smul]; rfl⟩
  obtain ⟨φ, hφ⟩ := exists_hom (ρ := ρ) (η := Ψ)
    (fun m => by rw [hsm, TorusRep.crossedHom_s]; exact hL.fixed _ ⟨m, rfl⟩) hw
  refine ⟨φ.restrictScalars ℂ[T;T⁻¹], hφ, fun a x => map_smul φ a x, fun x => ?_⟩
  have hW : ∀ (a : CrossedProduct ℂ[T;T⁻¹] A) {w : ℤ → F}, w ∈ W₀ → σ.crossedHom a w ∈ W₀ :=
    fun a _ hw' => σ.crossedHom_mem (W := W₀) (fun i k w hw n => by
      rw [seqRep_mono_apply, ← seqEval_T, seqEval_eq_algebraMap]
      exact mul_mem (mul_mem ⟨_, rfl⟩ (intCast_mem _ _)) (hw _))
      (fun w hw n => neg_mem (hw _)) a hw'
  show φ x ∈ W₀
  obtain ⟨y, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact W₀.zero_mem
  | add a b ha hb => rw [map_add, map_add]; exact W₀.add_mem ha hb
  | tmul b m =>
    rw [← smul_toInducedModule, map_smul, hφ]
    exact hW b (hint m)

include hL in
/-- The lattice contains `r (X - X⁻¹) / (q² - q⁻²)` for a constant `r` with `r(1) ≠ 0`. -/
theorem exists_eq_mul_sub :
    ∃ (r : ℂ[T;T⁻¹]) (v : P), atOne r ≠ 0 ∧
      ∀ n, Ψ v n = ((seqPoint F A n : F) - (seqPoint F A n : F)⁻¹) *
        (algebraMap ℂ[T;T⁻¹] F r * unknot (param F A) 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_smul_unknot_mem hA hL
  let σ := seqRep F A
  let p := r • unknot (param F A)
  have hsp : σ.s p = -p := by rw [map_smul, s_unknot, smul_neg]
  obtain ⟨v, hv⟩ := mem_of_mem_lift_of_fixed (L := LinearMap.range Ψ)
    (w := σ.mono 1 0 p - σ.mono (-1) 0 p)
    (Submodule.sub_mem _ (σ.mono_mem_lift hr' 1 0) (σ.mono_mem_lift hr' (-1) 0)) (by
      rw [map_sub, σ.s_mono_apply, σ.s_mono_apply, hsp, map_neg, map_neg]
      simp [sub_eq_add_neg, add_comm])
  refine ⟨r, v, hr, fun n => ?_⟩
  rw [hv, sub_mul]
  simp [σ, p, seqRep_mono_apply, Algebra.smul_def, unknot]

include hw hL hint

include hinj in
/-- **Not free.** The induced module of a lattice is not free over the Laurent polynomials in
`X`. -/
theorem not_isFreeOverX_inducedModule : ¬ IsFreeOverX A (InducedModule ρ) := fun hfree => by
  obtain ⟨r, v, hr, hval⟩ := exists_eq_mul_sub hA hL
  obtain ⟨φ, hφ, hφa, hφF⟩ := exists_integral_map hw hL hint
  have ha : algebraMap ℂ[T;T⁻¹] F A ≠ 0 := (A.isUnit.map (algebraMap ℂ[T;T⁻¹] F)).ne_zero
  have hq := pow_four_sub_one_ne_zero (param_zpow_ne_one (F := F) A hA)
  let z : InducedModule ρ := ofTorus A (QuantumTorus.e A detForm (0, 1)) • toInducedModule ρ v -
    ofTorus A (QuantumTorus.e A detForm (0, -1)) • toInducedModule ρ v
  have hP : (A : ℂ[T;T⁻¹]) • ρ (QuantumTorus.threaded A detForm (1, 1)) v -
      ((A⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) • ρ (QuantumTorus.threaded A detForm (1, -1)) v =
      ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • (((A ^ 2)⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) •
        ρ (QuantumTorus.threaded A detForm (1, 0)) v := by
    refine hinj (funext fun n => ?_)
    have hx : (seqPoint F A n : F) ≠ 0 := Units.ne_zero _
    have hai : algebraMap ℂ[T;T⁻¹] F ((A⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) =
        (algebraMap ℂ[T;T⁻¹] F A)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
    have h1 := seqPoint_sub F A n 1
    have h2 := seqPoint_sub F A n (-1)
    rw [show (-2 * (1 : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, map_pow, hai, inv_pow] at h1
    rw [show (-2 * (-1 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Units.val_pow_eq_pow_val,
      map_pow, sub_neg_eq_add] at h2
    simp only [map_sub, map_smul, hw, TorusRep.crossedHom_threaded, LinearMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, seqRep_symm_apply]
    simp only [Algebra.smul_def, hval, sub_neg_eq_add, h1, h2, sub_zero, add_zero, mul_one,
      mul_neg, neg_neg, zpow_one, zpow_neg_one, mul_zero, neg_zero, zpow_zero, map_one, map_sub,
      map_pow, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, inv_neg, inv_one,
      Units.val_inv_eq_inv_val, ← sub_eq_add_neg, hai]
    rw [show ((A ^ 2)⁻¹ : (ℂ[T;T⁻¹])ˣ) = A⁻¹ ^ 2 by rw [inv_pow], Units.val_pow_eq_pow_val, map_pow,
      hai]
    generalize algebraMap ℂ[T;T⁻¹] F A = a at *
    generalize algebraMap ℂ[T;T⁻¹] F r * unknot (param F A) 0 = c
    generalize (seqPoint F A n : F) = x at *
    field_simp
    ring
  have hz : (X A - Xinv A) • z = ((A : ℂ[T;T⁻¹]) ^ 4 - 1) • toInducedModule ρ
      ((((A ^ 2)⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) • ρ (QuantumTorus.threaded A detForm (1, 0)) v) := by
    rw [← map_smul, ← hP, map_sub, map_smul, map_smul, toInducedModule_action,
      toInducedModule_action]
    simp only [z, X, Xinv, smul_sub, ← mul_smul, sub_mul, ← map_mul, QuantumTorus.e_mul_e,
      QuantumTorus.coe_threaded, map_add, add_smul, sub_smul, TorusRep.detForm_val]
    simp only [map_smul, smul_assoc]
    norm_num
    abel
  obtain ⟨y, hy⟩ := exists_smul_eq_of_isFreeOverX hfree hz
  obtain ⟨t, ht⟩ := hφF y 0
  have h0 : φ z 0 = -2 * algebraMap ℂ[T;T⁻¹] F r := by
    simp only [z, map_sub, hφa, hφ, TorusRep.crossedHom_ofTorus, TorusRep.torusHom_e,
      LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, seqRep_mono_apply, hval, unknot_apply]
    simp [seqPoint, Algebra.smul_def, zpow_ofNat] at hq ⊢
    generalize algebraMap ℂ[T;T⁻¹] F A = a at *
    have hq' : a ^ 4 - 1 ≠ 0 := hq
    field_simp
    ring
  have h1 : -2 * r = ((A : ℂ[T;T⁻¹]) ^ 4 - 1) * t := IsFractionRing.injective ℂ[T;T⁻¹] F (by
    rw [map_mul, map_mul, ht, map_neg, map_ofNat, ← h0, ← hy, map_smul, Pi.smul_apply,
      Algebra.smul_def])
  have h2 := congrArg atOne h1
  simp only [map_mul, map_neg, map_ofNat, map_sub, map_pow, hA, LaurentPolynomial.eval₂_T] at h2
  simp [hr] at h2

/-- **Not preserved.** The deformed algebra does not preserve the induced module of a lattice inside
its localisation, for parameters with different `t₁ - t₁⁻¹` and `t₂ - t₂⁻¹` at `q = 1`. -/
theorem not_preserved_inducedModule {t₁ t₂ : (ℂ[T;T⁻¹])ˣ}
    (ht : atOne (t₁ - ((t₁⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])) ≠
      atOne (t₂ - ((t₂⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]))) :
    ¬ (Function.Injective (localizationMap A (InducedModule ρ)) ∧
      ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) :=
    fun ⟨hloc, hpres⟩ => by
  obtain ⟨r, v, hr, hval⟩ := exists_eq_mul_sub hA hL
  obtain ⟨φ, hφ, hφa, hφF⟩ := exists_integral_map hw hL hint
  obtain ⟨z, hz⟩ := hpres _ (Algebra.subset_adjoin (.inr (.inr (.inr rfl)))) (toInducedModule ρ v)
  have h1 := congrFun (congrArg φ (evalX_smul_sub_eq A hloc hz)) 0
  obtain ⟨t, ht'⟩ := hφF z 0
  have hq := pow_four_sub_one_ne_zero (param_zpow_ne_one (F := F) A hA)
  have ha : algebraMap ℂ[T;T⁻¹] F A ≠ 0 := (A.isUnit.map (algebraMap ℂ[T;T⁻¹] F)).ne_zero
  have hv : (seqRep F A).crossedHom (s A * Y A) (Ψ v) 0 = algebraMap ℂ[T;T⁻¹] F r := by
    rw [map_mul, Module.End.mul_apply, TorusRep.crossedHom_s, seqRep_s_apply, Y,
      TorusRep.crossedHom_ofTorus, TorusRep.torusHom_e, LinearMap.smul_apply, Pi.smul_apply,
      seqRep_mono_apply, hval, unknot_apply]
    simp [seqPoint, zpow_ofNat] at hq ⊢
    generalize algebraMap ℂ[T;T⁻¹] F A = a at *
    have hq' : a ^ 4 - 1 ≠ 0 := hq
    field_simp
    ring
  have hv0 : Ψ v 0 = 0 := by simp [hval, seqPoint]
  simp only [map_sub, map_neg, map_smul, hφa, hφ, crossedHom_evalX, Pi.mul_apply, Pi.neg_apply,
    Pi.sub_apply, Pi.smul_apply, hv, ← ht', hv0, seqEval_eq_algebraMap, mul_zero, zero_sub,
    neg_neg] at h1
  simp only [Algebra.smul_def, ← map_mul, ← map_sub] at h1
  have h2 := congrArg atOne (IsFractionRing.injective ℂ[T;T⁻¹] F h1)
  have hinv : atOne ((A⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = 1 := by simpa using atOne_zpow hA (-1)
  simp [operatorDenominator, operatorNumerator, LaurentPolynomial.smul_eq_C_mul, hA, hinv, hr] at h2
  exact ht (by simp; linear_combination -h2)

end Lattice

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (hK : K.IsotopicB Knot.figureEight.toSphere)
  {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]]
    Module.End ℂ[T;T⁻¹] (KnotSkeinModule K ℂ[T;T⁻¹] A)} (hρ : IsKnotPeripheralAction K A ρ)

omit [Field F] [Algebra ℂ[T;T⁻¹] F] [IsFractionRing ℂ[T;T⁻¹] F]
include hK hρ

/-- **The figure-eight knot.** For a formal `q` the module `A_q ⊗ K` of its skein module `K` is not
free over the Laurent polynomials in `X`. -/
theorem not_isFreeOverX_figureEight : ¬ IsFreeOverX A (InducedModule ρ) :=
  let ⟨_, _, hint, hinj, _, hw, hL⟩ :=
    exists_integral_pairing_figureEight (F := FractionRing ℂ[T;T⁻¹]) hK hA hρ
  not_isFreeOverX_inducedModule hA hinj hw hL hint

/-- **The figure-eight knot.** For a formal `q` the deformed algebra does not preserve the module
`A_q ⊗ K` of its skein module `K` inside its localisation, for parameters with different
`t₁ - t₁⁻¹` and `t₂ - t₂⁻¹` at `q = 1`. -/
theorem not_preserved_figureEight {t₁ t₂ : (ℂ[T;T⁻¹])ˣ}
    (ht : atOne (t₁ - ((t₁⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹])) ≠
      atOne (t₂ - ((t₂⁻¹ : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]))) :
    ¬ (Function.Injective (localizationMap A (InducedModule ρ)) ∧
      ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) :=
  let ⟨_, _, hint, _, _, hw, hL⟩ :=
    exists_integral_pairing_figureEight (F := FractionRing ℂ[T;T⁻¹]) hK hA hρ
  not_preserved_inducedModule hA hw hL hint ht

end FurtherNotions.NonsymmetricModule

end
