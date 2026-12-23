/-
The values of the diagonal factor of a universal K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Xi

/-!
# The values of `ξ`

The diagonal factor of a universal K-matrix is a function `ξ` on the weights with
`ξ (x + y) = ξ x ξ y q ^ (-(x + Θ x, y))` and `ξ (α_i) = γ_i q ^ (-(α_i, Θ α_i))`.  These two
properties determine it on the root lattice, and it is invariant under `W_X`.

## Main results

* `FurtherTheorems.QuasiKMatrix.scalar_weightWord`: the invariance under `W_X`.
* `FurtherTheorems.QuasiKMatrix.scalar_neg_single`: the values at the `-α_i`.
* `FurtherTheorems.QuasiKMatrix.scalar_neg_thetaWord`: the values at the `-Θ α_i`.
* `FurtherTheorems.QuasiKMatrix.exists_scalar`: `ξ` exists when the field has the necessary roots.
-/

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup CartanDatum Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {X : Set I} {τ : Equiv.Perm I} {w : List I} {ξ : (I → ℤ) → kˣ}

/-- The functional equation of `ξ` against an element of the root lattice. -/
theorem scalar_add_toWeight {s : kˣ} (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w)
    (hξ : ∀ x y, ξ (x + y) = ξ x * ξ y *
      s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y)) (x : I → ℤ) (ν : I →₀ ℤ) :
    ξ (x + C.toWeight ν) = ξ x * ξ (C.toWeight ν) *
      (s ^ C.index) ^ (-C.weight x (ν + C.thetaWord τ w ν)) := by
  rw [hξ, scaledWeightForm_comm, C.scaledWeightForm_toWeight, weight_add, AddMonoidHom.add_apply,
    C.weight_satakeThetaWeight hadm hw, map_add, ← mul_neg, zpow_mul]

variable {p : kˣ} (hξ : ∀ x (ν : I →₀ ℤ), ξ (x + C.toWeight ν) = ξ x * ξ (C.toWeight ν) *
    p ^ (-C.weight x (ν + C.thetaWord τ w ν)))
include hξ

omit [DecidableEq I] in
/-- `ξ` is `1` at the weight zero. -/
theorem scalar_zero : ξ 0 = 1 := by
  have h := hξ 0 0
  rw [map_zero, add_zero, map_zero, neg_zero, zpow_zero, mul_one, coe_zero, toWeight_zero,
    add_zero] at h
  exact mul_eq_left.1 h.symm

omit [DecidableEq I] in
/-- The value of `ξ` at the opposite of an element of the root lattice. -/
theorem scalar_toWeight_neg (ν : I →₀ ℤ) : ξ (C.toWeight (-ν : I →₀ ℤ)) =
    (ξ (C.toWeight ν))⁻¹ * p ^ (-C.weight (C.toWeight ν) (ν + C.thetaWord τ w ν)) := by
  have h := hξ (C.toWeight (-ν : I →₀ ℤ)) ν
  rw [coe_neg, toWeight_neg, neg_add_cancel, scalar_zero hξ, weight_neg, AddMonoidHom.neg_apply,
    neg_neg] at h
  rw [coe_neg, toWeight_neg, zpow_neg, ← mul_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h.symm)

/-- `ξ` is invariant under `W_X`. -/
theorem scalar_weightWord (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hξX : ∀ j ∈ X, ξ (C.toWeight (single j 1 : I →₀ ℤ)) =
      p ^ (-(RootDatum.rootLattice C).pairing j (single j 1))) {u : List I} (hu : ∀ j ∈ u, j ∈ X)
    (x : I → ℤ) : ξ (C.weightWord u x) = ξ x := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨hj, hu⟩ := List.forall_mem_cons.1 hu
    rw [weightWord_cons]
    refine Eq.trans ?_ (ih hu)
    generalize C.weightWord u x = y
    have hwt : ∀ y : I → ℤ, C.weight y (single j 1) = C.d j * y j := fun y => by
      simp [CartanDatum.weight]
    have hsingle : ∀ m : ℤ, C.toWeight (single j m : I →₀ ℤ) = m • C.simpleRoot j := fun m => by
      rw [single_eq_pi_single, ← C.toWeight_single, ← toWeight_smul, ← Pi.single_smul,
        smul_eq_mul, mul_one]
    have hstep : ∀ z, ξ (z + C.toWeight (single j 1 : I →₀ ℤ)) =
        ξ z * p ^ (-(2 * C.d j * (1 + z j) : ℤ)) := fun z => by
      rw [hξ, hadm.thetaWord_single_of_mem hw hj, hξX j hj, map_add, hwt,
        LatticeDatum.rootLattice_pairing, hwt, mul_assoc, ← zpow_add, simpleRoot, C.cartan_diag]
      congr 2
      ring
    have hrec : ∀ m : ℤ, ξ (y + C.toWeight (single j (m + 1) : I →₀ ℤ)) =
        ξ (y + C.toWeight (single j m : I →₀ ℤ)) *
          p ^ (-(2 * C.d j * (1 + (y j + m * 2)) : ℤ)) := fun m => by
      rw [hsingle, add_smul, ← hsingle 1, ← add_assoc, hstep, hsingle, Pi.add_apply, Pi.smul_apply,
        simpleRoot, C.cartan_diag, smul_eq_mul]
    have key : ∀ m : ℤ, ξ (y + C.toWeight (single j m : I →₀ ℤ)) =
        ξ y * p ^ (-(2 * C.d j * (m * m + m * y j) : ℤ)) := fun m => by
      induction m using Int.induction_on with
      | zero => simp [toWeight_zero]
      | succ m ih =>
        rw [hrec, ih, mul_assoc, ← zpow_add]
        congr 2
        ring
      | pred m ih =>
        have h := hrec (-m - 1)
        rw [sub_add_cancel, ih, ← div_eq_iff_eq_mul, div_eq_mul_inv, ← zpow_neg, mul_assoc,
          ← zpow_add] at h
        rw [← h]
        congr 2
        ring
    have h := key (-y j)
    rw [hsingle, neg_smul, ← sub_eq_add_neg] at h
    rw [simpleReflection, h]
    convert mul_one _ using 2
    convert zpow_zero p using 2
    ring

variable {γ : I → kˣ} (hpos : ∀ i, ξ (C.toWeight (single i 1 : I →₀ ℤ)) = γ i *
    p ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))))
include hpos

/-- The value of `ξ` at the opposite of a simple root. -/
theorem scalar_neg_single (i : I) : ξ (C.toWeight (-single i 1 : I →₀ ℤ)) =
    (γ i)⁻¹ * p ^ (-(RootDatum.rootLattice C).pairing i (single i 1)) := by
  rw [scalar_toWeight_neg hξ, hpos, map_add, single_eq_pi_single, toWeight_single,
    ← LatticeDatum.rootLattice_pairing, mul_inv, ← zpow_neg, neg_neg, mul_assoc, ← zpow_add]
  congr 2
  ring

/-- The value of `ξ` at `-Θ α_i`. -/
theorem scalar_neg_thetaWord (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hγ : ∀ j ∈ X, γ j = 1) (i : I) :
    ξ (C.toWeight (-C.thetaWord τ w (single i 1) : I →₀ ℤ)) = γ (τ i) *
      p ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))) := by
  have h1 := rootLattice_pairing_mapDomain C hadm.isFormAutomorphism i
    (C.thetaWord τ w (single i 1))
  have h2 : (C.thetaWord τ w (single i 1)).mapDomain τ = C.thetaWord τ w (single (τ i) 1) := by
    rw [← mapDomain_single (f := τ), thetaWord_apply, thetaWord_apply,
      hadm.wordProd_mapDomain hw (mapDomain τ (single i 1))]
    exact map_neg (mapDomain.addMonoidHom (M := ℤ) τ) _
  rw [h2] at h1
  rw [← h1, ← hpos, thetaWord_apply, neg_neg, mapDomain_single, toWeight_wordProd,
    scalar_weightWord hξ hadm hw (fun j hj => ?_) hw.1]
  rw [hpos, hγ j hj, one_mul, hadm.thetaWord_single_of_mem hw hj]

omit hξ hpos in
/-- The function `ξ` for scalars `γ_i` that are `1` on `X` and given outside `X`, when `s` is a
square and the given ones have roots of order the index. -/
theorem exists_scalar {s : kˣ} (hs : IsSquare (s : k)) (hD : C.index ≠ 0)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {b : {i // i ∉ X} → k}
    (hb : ∀ i, b i ≠ 0) (hr : ∀ i, ∃ r : k, r ^ C.index.natAbs = b i) :
    ∃ (γ : I → kˣ) (ξ : (I → ℤ) → kˣ), (∀ j ∈ X, γ j = 1) ∧
      (∀ i : {i // i ∉ X}, (γ i : k) = b i) ∧
      (∀ x y, ξ (x + y) = ξ x * ξ y *
        s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y)) ∧
      ∀ i, ξ (C.toWeight (single i 1 : I →₀ ℤ)) = γ i * (s ^ C.index) ^
        (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1))) := by
  classical
  set γ : I → kˣ := fun i => if h : i ∈ X then 1 else Units.mk0 (b ⟨i, h⟩) (hb _) with hγ
  have hγX : ∀ j ∈ X, γ j = 1 := fun j hj => dif_pos hj
  have hγr : ∀ i, ∃ r : kˣ, r ^ C.index = γ i := fun i => by
    by_cases h : i ∈ X
    · exact ⟨1, by rw [one_zpow, hγX i h]⟩
    obtain ⟨r, hr⟩ := hr ⟨i, h⟩
    have hr0 : r ≠ 0 := fun h0 => hb ⟨i, h⟩ (by
      rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 hD)])
    have hu : (Units.mk0 r hr0) ^ C.index.natAbs = γ i := Units.ext (by simp [hγ, dif_neg h, hr])
    rcases Int.natAbs_eq C.index with e | e
    · exact ⟨Units.mk0 r hr0, by rw [e, zpow_natCast, hu]⟩
    · exact ⟨(Units.mk0 r hr0)⁻¹, by rw [e, inv_zpow', neg_neg, zpow_natCast, hu]⟩
  have hs' : IsSquare s := by
    obtain ⟨r, hr⟩ := hs
    exact ⟨Units.mk0 r fun h0 => s.ne_zero (by rw [hr, h0, mul_zero]), Units.ext hr⟩
  obtain ⟨ξ, hξ, hξα⟩ := exists_kMatrixScalar hs' hD hadm hw γ hγr
  exact ⟨γ, ξ, hγX, fun i => by simp only [hγ, dif_neg i.2, Units.val_mk0], hξ,
    hξα⟩

end FurtherTheorems.QuasiKMatrix
