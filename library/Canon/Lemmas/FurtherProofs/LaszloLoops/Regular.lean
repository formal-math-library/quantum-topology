/-
Words of root loops whose product is regular, on the vacuum vectors.
-/
import Canon.Lemmas.ConformalBlock.Integrable.HighestVectors
import Canon.Lemmas.FurtherProofs.LaszloLoops.Cocycle
import Canon.Lemmas.FurtherProofs.LaszloLoops.Tensor

/-!
# Regular loops and the vacuum vector

A word of root loops whose product is a matrix of power series multiplies the vacuum vector of
level `K` by the power `K` of one number.  So words with the same product, up to a matrix of power
series on the right, have proportional vectors at all levels, with powers of one factor.

## Main definitions

* `LaszloLoops.regularLoops`: the matrices of power series.
* `LaszloLoops.inverseWord`: the inverse of a word.

## Main results

* `LaszloLoops.exists_seriesOperator_eq_pow_smul`: regular words.
* `LaszloLoops.exists_forall_seriesOperator_eq`: words with the same product.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
  QuantumRep.SUn FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

/-- The matrices of determinant one over the power series, among those over the Laurent series. -/
def regularLoops (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) :=
  (Matrix.SpecialLinearGroup.map (HahnSeries.ofPowerSeries ℤ ℂ)).range

/-- A power series vanishes below zero. -/
theorem vanishesBelow_ofPowerSeries (p : PowerSeries ℂ) :
    VanishesBelow 0 (HahnSeries.ofPowerSeries ℤ ℂ p) := fun n hn => by
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, hm⟩
  have : (m : ℤ) = n := hm
  omega

/-- A matrix is regular if its entries are. -/
theorem mem_regularLoops_iff {N : ℕ}
    {B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} :
    B ∈ regularLoops N ↔ ∀ i j, VanishesBelow 0 (B.1 i j) := by
  constructor
  · rintro ⟨A, rfl⟩ i j
    exact vanishesBelow_ofPowerSeries _
  · intro h
    have hp : ∀ i j, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n => (B.1 i j).coeff n) =
        B.1 i j := fun i j => by
      ext n
      rcases lt_or_ge n 0 with hn | hn
      · rw [h i j n hn, vanishesBelow_ofPowerSeries _ n hn]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    have hA : (Matrix.of fun i j => PowerSeries.mk fun n => (B.1 i j).coeff n).map
        (HahnSeries.ofPowerSeries ℤ ℂ) = B.1 := Matrix.ext hp
    refine ⟨⟨Matrix.of fun i j => PowerSeries.mk fun n => (B.1 i j).coeff n,
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩, Subtype.ext hA⟩
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, B.2, map_one]

/-- Entries of products of matrices vanish below the sums of the bounds. -/
theorem vanishesBelow_mul {N : ℕ} {X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} {a b : ℤ}
    (hX : ∀ i j, VanishesBelow a (X i j)) (hY : ∀ i j, VanishesBelow b (Y i j)) (i j : Fin N) :
    VanishesBelow (a + b) ((X * Y) i j) := fun n hn => by
  rw [Matrix.mul_apply, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (hX i l).mul (hY l j) n hn

/-- The residue of the conjugation by a regular matrix vanishes on regular matrices. -/
theorem conjugationResidue_eq_zero {N : ℕ}
    {B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} (hB : B ∈ regularLoops N)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hX : ∀ i j, VanishesBelow 0 (X i j)) :
    conjugationResidue B X = 0 := by
  have h1 : ∀ i j, VanishesBelow 1 (eulerMatrix B.1 i j) := fun i j n hn => by
    change (n : ℂ) * (B.1 i j).coeff n = 0
    rcases (show n < 0 ∨ n = 0 by omega) with h | rfl
    · rw [mem_regularLoops_iff.1 hB i j n h, mul_zero]
    · rw [Int.cast_zero, zero_mul]
  have h2 := vanishesBelow_mul (vanishesBelow_mul (mem_regularLoops_iff.1 (inv_mem hB)) h1) hX
  rw [conjugationResidue, Matrix.trace, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i _ => h2 i i 0 (by norm_num)

variable {N : ℕ} (hN : 2 ≤ N) (K : ℕ)

section

variable [NeZero N]

/-- The regular matrices kill the vacuum vector. -/
theorem matrixAction_slHighestVector {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : ∀ i j, VanishesBelow 0 (X i j)) :
    matrixAction (vacuumRep hN K) X (slHighestVector hN (vacuumWeight hN K)) = 0 := by
  rw [matrixAction, LinearMap.comp_apply, matrixLoop_apply]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    slRep_apply_eq_zero_of_weight_zero hN _ rfl _ (hX i j) _

/-- **An automorphism over a regular matrix multiplies the vacuum vector by a number.** -/
theorem IsLoopOperator.apply_slHighestVector
    {B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    {T : vacuumModule hN K ≃ₗ[ℂ] vacuumModule hN K} (hT : IsLoopOperator (vacuumRep hN K) B T)
    (hB : B ∈ regularLoops N) :
    ∃ c : ℂ, c ≠ 0 ∧ T (slHighestVector hN (vacuumWeight hN K)) =
      c • slHighestVector hN (vacuumWeight hN K) := by
  set v := slHighestVector hN (vacuumWeight hN K)
  have hv0 : v ≠ 0 := (isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)).2.1
  have hkill : ∀ (f : LaurentSeries ℂ), VanishesBelow 0 f → ∀ x : sl (Fin N) ℂ,
      op (vacuumRep hN K) f x (T v) = 0 := by
    intro f hf x
    set X := x.1.map fun a => a • f
    have hX : ∀ i j, VanishesBelow 0 (X i j) := fun i j n hn => by
      change (x.1 i j • f).coeff n = 0
      rw [HahnSeries.coeff_smul, hf n hn, smul_zero]
    have htr : X.trace = 0 := by
      change ∑ i, x.1 i i • f = 0
      rw [← Finset.sum_smul, show ∑ i, x.1 i i = 0 from (x.2 : x.1.trace = 0), zero_smul]
    have hconj := vanishesBelow_mul (vanishesBelow_mul (mem_regularLoops_iff.1 (inv_mem hB)) hX)
      (mem_regularLoops_iff.1 hB)
    have hBB : B.1 * (B⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have htr' : ((B⁻¹).1 * X * B.1).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, hBB, one_mul, htr]
    have h1 := hT.apply_eq htr' v
    rw [matrixAction_slHighestVector hN K hconj, map_zero, conjugationResidue_eq_zero hB hconj,
      mul_zero, zero_smul, add_zero, show B.1 * ((B⁻¹).1 * X * B.1) * (B⁻¹).1 =
        B.1 * (B⁻¹).1 * X * (B.1 * (B⁻¹).1) by simp only [mul_assoc], hBB, one_mul, mul_one] at h1
    rw [op, ← matrixLoop_map]
    exact h1.symm
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hone : VanishesBelow 0 (1 : LaurentSeries ℂ) := fun k hk => by
    rw [HahnSeries.coeff_one, if_neg hk.ne]
  have hv := fun f hf => slRep_apply_eq_zero_of_weight_zero hN (vacuumWeight hN K) rfl f hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_span_singleton_of_highest (fun _ _ => rfl)
    (isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)).2.2.2.2.2 hv0
    (fun f x hf => hv f (fun k hk => hf k hk.le) x) (fun i j h _ => hv 1 hone _)
    (fun i => ⟨0, (hv 1 hone _).trans (zero_smul ℂ _).symm⟩)
    (fun f x hf => hkill f (fun k hk => hf k hk.le) x) (fun i j h _ => hkill 1 hone _)
    fun i => ⟨0, (hkill 1 hone _).trans (zero_smul ℂ _).symm⟩)
  refine ⟨c, fun h0 => hv0 (T.injective ?_), hc.symm⟩
  rw [← hc, h0, zero_smul, map_zero]

end

/-- The vacuum vector is not zero. -/
theorem slHighestVector_ne_zero : slHighestVector hN (vacuumWeight hN K) ≠ 0 :=
  (isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)).2.1

/-- **A word whose product is regular** multiplies the vacuum vector of level `K` by the power `K`
of one number. -/
theorem exists_seriesOperator_eq_pow_smul {w : List (SeriesFactor N)}
    (hw : seriesMatrix w ∈ regularLoops N) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, seriesOperator hN K w (slHighestVector hN (vacuumWeight hN K)) =
      χ ^ K • slHighestVector hN (vacuumWeight hN K) := by
  have : NeZero N := ⟨by omega⟩
  choose c hc0 hc using fun K =>
    (isLoopOperator_seriesOperator hN K w).apply_slHighestVector hN K hw
  have hform : ∀ K, ∃ φ : Module.Dual ℂ (vacuumModule hN K),
      φ (slHighestVector hN (vacuumWeight hN K)) ≠ 0 := fun K => by
    by_contra! h
    exact slHighestVector_ne_zero hN K ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  have hadd : ∀ K K', c (K + K') = c K * c K' := fun K K' => by
    obtain ⟨φ, hφ⟩ := hform K
    obtain ⟨φ', hφ'⟩ := hform K'
    have h := congrArg (TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ φ'))
      (tensorHom_seriesOperator hN K K' w (slHighestVector hN (vacuumWeight hN (K + K'))))
    rw [hc, map_smul, tensorHom_slHighestVector, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, hc, hc, map_smul, TensorProduct.dualDistrib_apply,
      TensorProduct.dualDistrib_apply, map_smul, map_smul] at h
    simp only [smul_eq_mul] at h
    refine mul_right_cancel₀ (mul_ne_zero hφ hφ') (h.trans ?_)
    ring
  have hpow : ∀ K, c K = c 1 ^ K := fun K => by
    induction K with
    | zero =>
      have h := hadd 0 0
      rw [add_zero] at h
      rw [pow_zero]
      exact mul_right_cancel₀ (hc0 0) (h.symm.trans (one_mul _).symm)
    | succ K ih => rw [hadd, ih, pow_succ]
  exact ⟨c 1, hc0 1, fun K => by rw [hc, hpow]⟩

/-- The product of a joined word. -/
theorem seriesMatrix_append (w w' : List (SeriesFactor N)) :
    seriesMatrix (w ++ w') = seriesMatrix w * seriesMatrix w' := by
  rw [seriesMatrix, List.map_append, List.prod_append]
  rfl

/-- The action of a joined word. -/
theorem seriesOperator_append (w w' : List (SeriesFactor N)) (u : vacuumModule hN K) :
    seriesOperator hN K (w ++ w') u = seriesOperator hN K w (seriesOperator hN K w' u) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [List.cons_append, seriesOperator, LinearEquiv.trans_apply, ih]
    rfl

/-- The inverse of a word. -/
def inverseWord (w : List (SeriesFactor N)) : List (SeriesFactor N) :=
  (w.map fun f => (f.1, -f.2)).reverse

/-- The product of the inverse word. -/
theorem seriesMatrix_inverseWord (w : List (SeriesFactor N)) :
    seriesMatrix (inverseWord w) = (seriesMatrix w)⁻¹ := by
  rw [seriesMatrix, seriesMatrix, List.prod_inv_reverse, inverseWord, List.map_reverse,
    List.map_map, List.map_map]
  refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun f _ => ?_))
  exact (Matrix.SpecialLinearGroup.transvection_inv _ _).symm

/-- The action of the inverse word. -/
theorem seriesOperator_inverseWord (w : List (SeriesFactor N)) (u : vacuumModule hN K) :
    seriesOperator hN K (inverseWord w) (seriesOperator hN K w u) = u := by
  induction w generalizing u with
  | nil => rfl
  | cons f w ih =>
    rw [inverseWord, List.map_cons, List.reverse_cons, seriesOperator_append]
    refine Eq.trans (congrArg _ ?_) (ih u)
    set D := (vacuumRep hN K).toLieHom
      (loop _ _ (f.2 ⊗ₜ single f.1.1.1 f.1.1.2 f.1.2 (1 : ℂ)))
    have hD := exists_vacuumRep_pow_eq_zero hN K f.1.2 f.2
    refine Eq.trans (LinearMap.congr_fun (locExp_congr (B := -D) ?_
      (exists_vacuumRep_pow_eq_zero hN K f.1.2 (-f.2))
      (Module.End.exists_neg_pow_apply_eq_zero hD)) (seriesOperator hN K (f :: w) u))
      ((Module.End.locExpEquiv D hD).symm_apply_apply (seriesOperator hN K w u))
    rw [← neg_one_smul ℂ f.2, ← TensorProduct.smul_tmul', map_smul, map_smul, neg_one_smul]

/-- **Words with the same product**, up to a regular matrix on the right, have proportional vectors,
with powers of one factor at all levels. -/
theorem exists_forall_seriesOperator_eq {w w' : List (SeriesFactor N)}
    (h : (seriesMatrix w)⁻¹ * seriesMatrix w' ∈ regularLoops N) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, seriesOperator hN K w' (slHighestVector hN (vacuumWeight hN K)) =
      χ ^ K • seriesOperator hN K w (slHighestVector hN (vacuumWeight hN K)) := by
  rw [← seriesMatrix_inverseWord, ← seriesMatrix_append] at h
  obtain ⟨χ, hχ, hK⟩ := exists_seriesOperator_eq_pow_smul hN h
  refine ⟨χ, hχ, fun K => (seriesOperator hN K (inverseWord w)).injective ?_⟩
  rw [← seriesOperator_append, hK, map_smul, seriesOperator_inverseWord]

end LaszloLoops
