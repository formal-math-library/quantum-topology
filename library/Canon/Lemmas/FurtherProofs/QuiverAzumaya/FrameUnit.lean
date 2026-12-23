/-
Quantum matrices whose powers of the entries form a scalar matrix.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumMatrix.DetCentral
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameKernel
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quantum matrices whose powers form a scalar matrix

Let `X` satisfy `R X₂ X₁ = X₁ X₂ R₂₁`.  With its columns in the reverse order it is a quantum
matrix.  If the `ℓ`-th powers of its entries are those of an invertible scalar matrix, then `X` is
invertible.
-/

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} {B : Type*} [Ring B] {N : ℕ}

section CommRing

variable [CommRing k] {q : kˣ} [Algebra k B]

/-- A matrix of an edge with its columns in the reverse order is a quantum matrix. -/
theorem isQMatrix_rev {X : Matrix (Fin N) (Fin N) B}
    (h : rMat q N * legTwo N X * legOne X N = legOne X N * legTwo N X * rMat21 q N) :
    IsQMatrix q fun i j => X i j.rev := by
  refine ⟨fun i k l hkl => exch_same_row h i (Fin.rev_lt_rev.2 hkl),
    fun i j k hij => exch_same_col h hij _,
    fun i j k l hij hkl => (exch_commute h hij (Fin.rev_lt_rev.2 hkl)).eq.symm,
    fun i j k l hij hkl => ?_⟩
  have h₁ := exch_anti h hij (Fin.rev_lt_rev.2 hkl)
  have h₂ := (exch_commute h hij (Fin.rev_lt_rev.2 hkl)).eq
  rw [h₁, ← h₂, add_assoc, ← add_smul]
  simp

variable {M : Type*} [AddCommGroup M] [Module B M]

/-- A product vanishes on a set if one factor does and the later ones preserve the set. -/
theorem prod_ofFn_smul_eq_zero {P : Set M} :
    ∀ {n : ℕ} (f : Fin n → B) (i : Fin n), (∀ m ∈ P, f i • m = 0) →
      (∀ j > i, ∀ m ∈ P, f j • m ∈ P) → ∀ m ∈ P, (List.ofFn f).prod • m = 0
  | 0, _, i, _, _, _, _ => i.elim0
  | n + 1, f, i, h0, h1, m, hm => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, mul_smul]
    induction i using Fin.lastCases with
    | last => rw [h0 m hm, smul_zero]
    | cast i =>
      exact prod_ofFn_smul_eq_zero _ i h0 (fun j hj => h1 _ (Fin.castSucc_lt_castSucc_iff.2 hj)) _
        (h1 _ (Fin.castSucc_lt_last i) m hm)

/-- A permutation other than the reversal takes some index above its reverse, and all later ones to
their reverses. -/
theorem exists_rev_lt {σ : Equiv.Perm (Fin N)} (h : σ ≠ Fin.revPerm) :
    ∃ i, i.rev < σ i ∧ ∀ j > i, σ j = j.rev := by
  obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i | σ i ≠ i.rev}).exists_maximal
    (by
      by_contra hne
      exact h (Equiv.ext fun i => not_not.1 fun hi => hne ⟨i, hi⟩))
  have hlater : ∀ j > i, σ j = j.rev := fun j hj => by
    by_contra hne
    exact (hmax hne hj.le).not_gt hj
  refine ⟨i, lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm hi), hlater⟩
  have := hlater (σ i).rev (by rwa [gt_iff_lt, ← Fin.rev_lt_rev, Fin.rev_rev])
  rw [Fin.rev_rev] at this
  exact hlt.ne (by rw [← Fin.rev_eq_iff, σ.injective this])

/-- The quantum determinant on the common zeros of the entries below the antidiagonal. -/
theorem qdet_smul {X : Fin N → Fin N → B} (h : IsQMatrix q X) {m : M}
    (hm : ∀ a b : Fin N, b.rev < a → X a b • m = 0) :
    qdet q X • m = ((-(↑q⁻¹ : k)) ^ inversions (Fin.revPerm (n := N)) •
      (List.ofFn fun i : Fin N => X i.rev i).prod) • m := by
  let P : Set M := {m | ∀ a b : Fin N, b.rev < a → X a b • m = 0}
  have hP : ∀ i : Fin N, ∀ m ∈ P, X i.rev i • m ∈ P := fun i m hm a b hab => by
    have key : ∀ (r : k) {a' b' : Fin N} (c : B), b'.rev < a' → (r • (c * X a' b')) • m = 0 :=
      fun r a' b' c h => by
        rw [← smul_mul_assoc, mul_smul, hm a' b' h, smul_zero]
    have key' : ∀ {a' b' : Fin N} (c : B), b'.rev < a' → (c * X a' b') • m = 0 := fun c h => by
      rw [mul_smul, hm _ _ h, smul_zero]
    rw [← mul_smul]
    rcases lt_trichotomy a i.rev with ha | rfl | ha
    · rw [h.anti ha (Fin.rev_lt_rev.1 (hab.trans ha))]
      exact key' _ hab
    · rw [h.row _ (Fin.rev_lt_rev.1 hab)]
      exact key _ _ hab
    · rcases lt_trichotomy b i with hb | rfl | hb
      · rw [← h.anti ha hb]
        exact key' _ hab
      · rw [h.col ha]
        exact key _ _ hab
      · have e := h.diag ha hb
        rw [h.anti ha hb] at e
        rw [eq_sub_of_add_eq e.symm, sub_smul, key' _ hab, key _ _ (Fin.rev_lt_rev.2 hb), sub_zero]
  rw [qdet, Finset.sum_smul, Finset.sum_eq_single Fin.revPerm (fun σ _ hσ => ?_) (by simp)]
  · rfl
  obtain ⟨i, hi, hlater⟩ := exists_rev_lt hσ
  have h0 := prod_ofFn_smul_eq_zero (P := P) (fun i => X (σ i) i) i (fun m hm => hm _ _ hi)
    (fun j hj m hm => by
      simp only [hlater j hj]
      exact hP j m hm) m hm
  rw [Algebra.smul_def, mul_smul, h0, smul_zero]

end CommRing

variable [Field k] {q : kˣ} [Algebra k B]

/-- The quantum determinant has a left inverse if the powers form a scalar matrix. -/
theorem span_qdet_eq_top {X : Fin N → Fin N → B} (h : IsQMatrix q X) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {c : k}
    (hc : c ≠ 0) (hX : ∀ i j : Fin N, X i j ^ ℓ = if i = j.rev then algebraMap k B c else 0)
    (hcen : ∀ b, Commute (qdet q X) b) : Ideal.span {qdet q X} = ⊤ := by
  by_contra hne
  have : Nontrivial (B ⧸ Ideal.span {qdet q X}) := Submodule.Quotient.nontrivial_iff.2 hne
  obtain ⟨m, -, h0, hm⟩ := exists_ne_zero_of_isQMatrix (M := B ⧸ Ideal.span {qdet q X}) (L := ⊤) h
    (S := {u | u.2.rev < u.1})
    (fun i j a b hij hab hi _ => (Fin.rev_lt_rev.2 hab).trans hi)
    (fun u hu => ⟨ℓ, by rw [hX, if_neg (ne_of_gt hu)]⟩) top_ne_bot fun _ _ _ _ => trivial
  have hu : IsUnit ((-(↑q⁻¹ : k)) ^ inversions (Fin.revPerm (n := N)) •
      (List.ofFn fun i : Fin N => X i.rev i).prod) := by
    rw [Algebra.smul_def]
    refine (IsUnit.map _ (q⁻¹.isUnit.neg.pow _)).mul (List.prod_isUnit fun b hb => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    refine (isUnit_pow_iff hℓ).1 ?_
    rw [hX, if_pos rfl]
    exact (IsUnit.mk0 c hc).map _
  refine h0 (hu.smul_eq_zero.1 ?_)
  rw [← qdet_smul h fun a b hab => hm (a, b) hab]
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, (hcen b).eq]
  exact Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self _)

/-- **Invertible quantum matrices.**  A matrix with `R X₂ X₁ = X₁ X₂ R₂₁` is invertible if the
`ℓ`-th powers of its entries are those of an invertible scalar matrix. -/
theorem isUnit_of_pow {X : Matrix (Fin N) (Fin N) B}
    (h : rMat q N * legTwo N X * legOne X N = legOne X N * legTwo N X * rMat21 q N) {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) {c : k} (hc : c ≠ 0)
    (hX : ∀ i j, X i j ^ ℓ = if i = j then algebraMap k B c else 0) : IsUnit X := by
  cases N with
  | zero => exact isUnit_of_subsingleton X
  | succ N =>
    let A := Algebra.adjoin k (Set.range fun u : Fin (N + 1) × Fin (N + 1) => X u.1 u.2)
    let Y : Fin (N + 1) → Fin (N + 1) → A := fun i j =>
      ⟨X i j.rev, Algebra.subset_adjoin ⟨(i, j.rev), rfl⟩⟩
    have hXq := isQMatrix_rev h
    have hY : IsQMatrix q Y := ⟨fun i k l hkl => Subtype.ext (hXq.row i hkl),
      fun i j k hij => Subtype.ext (hXq.col hij k),
      fun i j k l hij hkl => Subtype.ext (hXq.anti hij hkl),
      fun i j k l hij hkl => Subtype.ext (hXq.diag hij hkl)⟩
    have hcen : ∀ b, Commute (qdet q Y) b := by
      rintro ⟨b, hb⟩
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨u, rfl⟩ := hb
        have := hY.qdet_commute u.1 u.2.rev
        simpa only [Y, Fin.rev_rev] using this
      | algebraMap r => exact (Algebra.commutes r (qdet q Y)).symm
      | add b c _ _ hb hc => exact hb.add_right hc
      | mul b c _ _ hb hc => exact hb.mul_right hc
    have hpow : ∀ i j, Y i j ^ ℓ = if i = j.rev then algebraMap k A c else 0 := fun i j => by
      refine Subtype.ext ((hX i j.rev).trans ?_)
      split_ifs <;> rfl
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
      ((Ideal.eq_top_iff_one _).1 (span_qdet_eq_top hY hℓ hc hpow hcen))
    have hb' : qdet q Y * b = 1 := by rw [(hcen b).eq, hb]
    obtain ⟨F, hF⟩ := hY.exists_left_inverse
    obtain ⟨U, hU⟩ : IsUnit (Matrix.of Y) := by
      refine isUnit_iff_exists_and_exists.2
        ⟨⟨Matrix.of fun i j => (((-(q : k)) ^ (j : ℕ) * (-(↑q⁻¹ : k)) ^ (i : ℕ)) •
          qdet q fun a b => Y (j.succAbove a) (i.succAbove b)) * b, ?_⟩,
        ⟨Matrix.of fun i j => b * F i j, ?_⟩⟩
      · ext i j : 1
        rw [Matrix.mul_apply, Matrix.one_apply]
        have := congrArg (· * b) (hY.sum_mul_cofactor i j)
        simpa only [Finset.sum_mul, ite_mul, zero_mul, hb', mul_assoc, Matrix.of_apply] using this
      · ext i j : 1
        rw [Matrix.mul_apply, Matrix.one_apply]
        have := congrArg (b * ·) (hF i j)
        simpa only [Finset.mul_sum, mul_ite, mul_zero, hb, ← mul_assoc, Matrix.of_apply] using
          this
    have hXY : X = (U.val.map A.val).submatrix id Fin.revPerm := by
      ext i j
      simp [hU, Y]
    refine ⟨⟨X, (U.inv.map A.val).submatrix Fin.revPerm id, ?_, ?_⟩, rfl⟩
    · rw [hXY, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, U.val_inv]
      simp
    · rw [hXY, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← Matrix.map_mul,
        U.inv_val]
      simp

end FurtherProofs.QuiverAzumaya
