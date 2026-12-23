/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwahori
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel

/-!
# Vacua at words with a pole

The covacuum of a vacuum module of the projective line vanishes at the word of a root element with a
simple pole and the opposite one with a simple zero, if the product of their coefficients is `-1`.

## Main result

* `HopfAlgebra.CellDatum.VacuumModule.apply_pole_eq_zero`: **the vanishing.**
-/

noncomputable section

open LieAlgebra.AffineLaurent TensorProduct
open HahnSeries (single)
open LaurentSeries (degreeGE mem_degreeGE)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- Root vectors do not vanish. -/
theorem rootVector_ne_zero (i : ι) : D.rootVector i ≠ 0 := fun h => by
  obtain ⟨a, ha⟩ := (D.isRootHom i).1 Polynomial.X
  have h1 : (D.root i a).coeff 1 = 0 :=
    LinearMap.congr_fun (congrArg (PointDerivation.toForm ℂ H) h) a
  rw [ha, Polynomial.coeff_X_one] at h1
  exact one_ne_zero h1

/-- A non-zero invariant form of a simple Lie algebra does not kill the root vectors. -/
theorem exists_form_rootVector_ne_zero [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
    (hκ : κ.lieInvariant (PointDerivation ℂ H)) (hκ₀ : κ ≠ 0) (i : ι) :
    ∃ x, κ x (D.rootVector i) ≠ 0 := by
  by_contra! h
  let I : LieIdeal ℂ (PointDerivation ℂ H) := LieAlgebra.InvariantForm.orthogonal κ hκ ⊤
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with h1 | h1
  · have h2 : D.rootVector i ∈ I := fun x _ => h x
    rw [h1] at h2
    exact D.rootVector_ne_zero i h2
  · refine hκ₀ (LinearMap.ext₂ fun x y => ?_)
    have h2 : y ∈ I := h1 ▸ trivial
    exact h2 x trivial

/-- A root vector with a simple pole does not kill the vacuum. -/
theorem VacuumModule.pole_apply_ne_zero [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
    (hκ₀ : κ ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) (i : ι) :
    N.ρ.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)) N.v₀ ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_form_rootVector_ne_zero (D := D) hκ hκ₀ i
  have hreg : ∀ (n : ℕ) (y : PointDerivation ℂ H),
      N.ρ.toLieHom (loop hκ hκs (single (n : ℤ) 1 ⊗ₜ y)) N.v₀ = 0 :=
    fun n y => N.isVacuumModule.regular_apply _ y fun k hk =>
      HahnSeries.coeff_single_of_ne (by omega)
  have h1 := congrArg (fun T : Module.End ℂ N.V => T N.v₀) (N.ρ.toLieHom.map_lie
    (loop hκ hκs (single ((1 : ℕ) : ℤ) 1 ⊗ₜ x)) (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)))
  simp only [loop_lie_loop, map_add, map_smul, N.ρ.map_center, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, Module.End.mul_apply, h, map_zero, hreg, LinearMap.add_apply,
    LinearMap.smul_apply, HahnSeries.single_mul_single, residuePairing_single_single] at h1
  have h2 := hreg 0 ⁅x, D.rootVector i⁆
  simp at h1 h2
  rw [h2, zero_add, smul_eq_zero, smul_eq_zero] at h1
  exact h1.elim hx fun h1 => h1.elim (by exact_mod_cast hℓ) N.isVacuumModule.ne_zero

/-- The vectors killed by the monomials without pole are multiples of the vacuum. -/
theorem VacuumModule.mem_span_of_modeMap {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (u : N.V)
    (hu : ∀ (n : ℕ) (x : PointDerivation ℂ H), modeMap N.ρ n x u = 0) :
    u ∈ Submodule.span ℂ {N.v₀} := N.mem_span u fun f hf x => by
  obtain ⟨M, hM⟩ := N.isSmooth u
  rw [loop_apply_eq_sum N.ρ (fun d hd => hM d x hd) (lo := 0) (hi := M) hf (by omega)]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 hk).1
  rw [hu, smul_zero]

/-- Off one value of the parameters the vector of the word is a multiple of that of a pole. -/
theorem VacuumModule.exists_pole_eq_smul [Algebra.FiniteType ℂ H]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (i : ι)
    {z : LaurentSeries ℂ} (hz : z - single 1 1 ∈ degreeGE 2) {α β : ℂ} (h : 1 + α * β ≠ 0) :
    ∃ c : ℂ, D.wordApply N.ρ [(D.opp i, β • z), (i, single (-1) α)] N.v₀ =
      c • D.wordApply N.ρ [(i, single (-1) (α / (1 + α * β)))] N.v₀ := by
  let j : PowerSeries ℂ →ₐ[ℂ] LaurentSeries ℂ := HahnSeries.ofPowerSeriesAlg ℤ ℂ (A := ℂ)
  have hc : ∀ m : ℤ, (z * single (-1) 1).coeff m = z.coeff (m + 1) := fun m => by
    have h1 := HahnSeries.coeff_mul_single_add (r := (1 : ℂ)) (x := z) (a := m + 1) (b := -1)
    rwa [add_neg_cancel_right, mul_one] at h1
  have hz' : ∀ m : ℤ, m < 2 → z.coeff m = (single (1 : ℤ) (1 : ℂ)).coeff m := fun m hm =>
    sub_eq_zero.1 (hz m hm)
  obtain ⟨Z, hZ⟩ : ∃ Z : PowerSeries ℂ, j Z = z * single (-1) 1 :=
    LaurentSeries.mem_degreeGE_zero_iff.1 fun m hm => by
      rw [hc, hz' _ (by omega), HahnSeries.coeff_single_of_ne (by omega)]
  have hZ0 : PowerSeries.constantCoeff Z = 1 := by
    have h1 := congrArg (fun f => HahnSeries.coeff f ((0 : ℕ) : ℤ)) hZ
    simp only [hc] at h1
    rw [hz' _ (by simp), Nat.cast_zero, zero_add, HahnSeries.coeff_single_same] at h1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h1]
    exact (HahnSeries.ofPowerSeries_apply_coeff Z 0).symm
  obtain ⟨e, he⟩ : IsUnit (1 + (α * β) • Z) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [hZ0] using h
  have hα : single (-1) α = HahnSeries.C α * single (-1) (1 : ℂ) := by simp
  have he' : 1 + β • z * single (-1) α = j e := by
    rw [he, map_add, map_one, map_smul, hZ, hα, ← HahnSeries.C_mul_eq_smul,
      ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  have he0 : 1 + β • z * single (-1) α ≠ 0 := by
    rw [he']
    exact (e.isUnit.map j).ne_zero
  -- the inverse of the unit
  set u : PowerSeries ℂ := ↑e⁻¹ with hu
  have hu1 : j e * j u = 1 := by rw [← map_mul, hu, e.mul_inv, map_one]
  have hu0 : PowerSeries.constantCoeff u = (1 + α * β)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have h1 : PowerSeries.constantCoeff ((e : PowerSeries ℂ) * u) = 1 := by
      rw [hu, e.mul_inv, map_one]
    rw [map_mul, he] at h1
    simpa [hZ0] using h1
  obtain ⟨Y, hY⟩ : ∃ Y, u = PowerSeries.X * Y + PowerSeries.C (PowerSeries.constantCoeff u) :=
    ⟨_, PowerSeries.eq_X_mul_shift_add_const u⟩
  have hX : single (-1) (1 : ℂ) * j PowerSeries.X = 1 := by
    change single (-1) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X = 1
    rw [HahnSeries.ofPowerSeries_X]
    simp
  have hC : j (PowerSeries.C (PowerSeries.constantCoeff u)) = HahnSeries.C (1 + α * β)⁻¹ := by
    rw [hu0]
    exact HahnSeries.ofPowerSeries_C _
  have hdiv : single (-1) α / (1 + β • z * single (-1) α) =
      single (-1) (α / (1 + α * β)) + j (α • Y) := by
    have h1 : single (-1) (α / (1 + α * β)) =
        HahnSeries.C α * HahnSeries.C (1 + α * β)⁻¹ * single (-1) (1 : ℂ) := by
      rw [← map_mul, div_eq_mul_inv]
      simp
    have h2 : j (α • Y) = HahnSeries.C α * j Y := by
      rw [map_smul, HahnSeries.C_mul_eq_smul]
    have h3 : j u = j PowerSeries.X * j Y + HahnSeries.C (1 + α * β)⁻¹ := by
      conv_lhs => rw [hY]
      rw [map_add, map_mul, hC]
    rw [he', div_eq_iff (he' ▸ he0), hα, h1, h2]
    linear_combination (-HahnSeries.C α * single (-1) (1 : ℂ)) * hu1 +
      HahnSeries.C α * j e * single (-1) (1 : ℂ) * h3 + HahnSeries.C α * j e * j Y * hX
  have hz0 : β • z / (1 + β • z * single (-1) α) = j (β • (PowerSeries.X * Z * u)) := by
    rw [he', div_eq_iff (he' ▸ he0), map_smul, map_mul, map_mul, hZ, ← HahnSeries.C_mul_eq_smul,
      ← HahnSeries.C_mul_eq_smul]
    linear_combination (-HahnSeries.C β * z) * (single (-1) (1 : ℂ) * j PowerSeries.X * hu1 + hX)
  have hcot : pointsMap ℂ H j (D.cotor (D.opp i) e) = D.cotor (D.opp i) (Units.mk0 _ he0) := by
    rw [show Units.mk0 _ he0 = Units.map (j : PowerSeries ℂ →* LaurentSeries ℂ) e from
      Units.ext he', cotor, cotor, D.map_tor]
    congr 1
    ext y
    simp [cocharacterPoint, ← map_zpow]
  have key : D.wordLoop [(D.opp i, β • z), (i, single (-1) α)] =
      D.wordLoop [(i, single (-1) (α / (1 + α * β)))] * pointsMap ℂ H j
        (D.x i (α • Y) * D.cotor (D.opp i) e * D.x (D.opp i) (β • (PowerSeries.X * Z * u))) := by
    have h1 := D.x_swap (D.opp i) (β • z) (single (-1) α) he0
    rw [D.opp_opp, hdiv, D.x_add, hz0] at h1
    simp only [wordLoop, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h1,
      map_mul, D.map_x, hcot, mul_assoc]
  obtain ⟨c, hc⟩ := D.exists_unit_wordVector N.isSmooth N.isVacuumModule N.mem_span_of_modeMap key
  refine ⟨c, (TensorProduct.lid ℂ N.V).symm.injective ?_⟩
  rw [D.wordVector_eq_tmul, D.wordVector_eq_tmul] at hc
  exact hc.trans (TensorProduct.tmul_smul _ _ _).symm

/-- The exponential of a multiple of a loop of a root vector. -/
theorem wordApply_smul_cons {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : LevelModule hκ hκs ℓ V) (w : List (ι × LaurentSeries ℂ)) {v : V} (i : ι)
    (f : LaurentSeries ℂ) {M : ℕ}
    (hM : (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ M) (D.wordApply ρ w v) = 0) (b : ℂ) :
    D.wordApply ρ ((i, b • f) :: w) v = ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹ * b ^ n) •
      (ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ n) (D.wordApply ρ w v) := by
  have h1 : ρ.toLieHom (loop hκ hκs ((b • f) ⊗ₜ D.rootVector i)) =
      b • ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) := by
    rw [← map_smul, ← map_smul]
    rfl
  change LieAlgebra.expSum (ρ.toLieHom (loop hκ hκs ((b • f) ⊗ₜ D.rootVector i)))
    (D.wordApply ρ w v) = _
  rw [h1, LieAlgebra.expSum_eq_sum (N := M) (by rw [smul_pow, LinearMap.smul_apply, hM, smul_zero])]
  exact Finset.sum_congr rfl fun n _ => by rw [smul_pow, LinearMap.smul_apply, smul_smul]

/-- **The vanishing at a word with a pole.** -/
theorem VacuumModule.apply_pole_eq_zero [Algebra.FiniteType ℂ H]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] (hκ₀ : κ ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (N : D.VacuumModule hκ hκs ℓ) {χ : Module.Dual ℂ N.V}
    (hχ : ∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V),
      χ (N.ρ.toLieHom (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x)) v) = 0) (i : ι)
    {z : LaurentSeries ℂ} (hz : z - HahnSeries.single 1 1 ∈ degreeGE 2) {α β : ℂ}
    (h : α * β = -1) :
    χ (D.wordApply N.ρ [(D.opp i, β • z), (i, HahnSeries.single (-1) α)] N.v₀) = 0 := by
  classical
  have hα : α ≠ 0 := by
    rintro rfl
    simp at h
  have hn := D.exists_pow_rootLoop_eq_zero N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero
  have hB1 := N.pole_apply_ne_zero hκ₀ hℓ i
  -- the highest power of the pole that does not kill the vacuum
  obtain ⟨m, hm, hm'⟩ : ∃ m,
      (N.ρ.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)) ^ (m + 1)) N.v₀ ≠ 0 ∧
      (N.ρ.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)) ^ (m + 2)) N.v₀ = 0 := by
    have hex := hn i (single (-1) 1) N.v₀
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 2 := by
      refine Nat.exists_eq_add_of_le' ?_
      by_contra! h1
      interval_cases h2 : Nat.find hex
      · exact N.isVacuumModule.ne_zero (by simpa [h2] using Nat.find_spec hex)
      · exact hB1 (by simpa [h2] using Nat.find_spec hex)
    exact ⟨m, Nat.find_min hex (by omega), hm ▸ Nat.find_spec hex⟩
  obtain ⟨ψ, hψ⟩ := not_forall.1 fun h1 => hm ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h1)
  have hE : ∀ (φ : Module.Dual ℂ N.V) (x : ℂ), φ (D.wordApply N.ρ [(i, single (-1) x)] N.v₀) =
      ∑ n ∈ Finset.range (m + 2), ((n.factorial : ℂ)⁻¹ * x ^ n) *
        φ ((N.ρ.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)) ^ n) N.v₀) := fun φ x => by
    rw [show single (-1) x = x • single (-1 : ℤ) (1 : ℂ) by rw [← HahnSeries.C_mul_eq_smul]; simp,
      D.wordApply_smul_cons N.ρ [] i _ hm', map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, smul_eq_mul]; rfl
  have hχE : ∀ x, χ (D.wordApply N.ρ [(i, single (-1) x)] N.v₀) = χ N.v₀ := fun x => by
    rw [hE, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · simp
    · intro n _
      rw [pow_succ' (N.ρ.toLieHom _), Module.End.mul_apply]
      exact mul_eq_zero_of_right _ (hχ 1 _ _)
  obtain ⟨M, hM⟩ := hn (D.opp i) z (D.wordApply N.ρ [(i, single (-1) α)] N.v₀)
  have hW : ∀ φ : Module.Dual ℂ N.V, Continuous fun b : ℂ =>
      φ (D.wordApply N.ρ [(D.opp i, b • z), (i, single (-1) α)] N.v₀) := fun φ => by
    simp only [D.wordApply_smul_cons N.ρ [(i, single (-1) α)] (D.opp i) z hM, map_sum, map_smul,
      smul_eq_mul]
    fun_prop
  have key := congrFun (Continuous.ext_on (dense_compl_singleton β)
    (f := fun b => (1 + α * b) ^ (m + 1) * χ N.v₀ *
      ψ (D.wordApply N.ρ [(D.opp i, b • z), (i, single (-1) α)] N.v₀))
    (g := fun b => χ (D.wordApply N.ρ [(D.opp i, b • z), (i, single (-1) α)] N.v₀) *
      ∑ n ∈ Finset.range (m + 2), ((n.factorial : ℂ)⁻¹ * (α ^ n * (1 + α * b) ^ (m + 1 - n))) *
        ψ ((N.ρ.toLieHom (loop hκ hκs (single (-1) 1 ⊗ₜ D.rootVector i)) ^ n) N.v₀))
    (Continuous.mul (by fun_prop) (hW ψ)) ((hW χ).mul (by fun_prop)) fun b hb => ?_) β
  · have h0 : 1 + α * β = 0 := by rw [h, add_neg_cancel]
    simp only [h0, zero_pow m.succ_ne_zero, zero_mul] at key
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at key
    · refine (mul_eq_zero.1 key.symm).resolve_right ?_
      simp [hα, hψ, Nat.factorial_ne_zero]
    · intro n hn
      rw [zero_pow (by have := Finset.mem_range.1 hn; omega), mul_zero, mul_zero, zero_mul]
  · have h0 : 1 + α * b ≠ 0 := fun h0 => hb (mul_left_cancel₀ hα (by
      rw [h]
      linear_combination h0))
    obtain ⟨c, hc⟩ := N.exists_pole_eq_smul i hz h0
    simp only [hc, map_smul, hχE, smul_eq_mul]
    rw [hE, mul_comm c (χ N.v₀), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [div_pow, ← pow_sub_mul_pow (1 + α * b) (Nat.le_of_lt_succ (Finset.mem_range.1 hn))]
    field_simp

end HopfAlgebra.CellDatum

end
