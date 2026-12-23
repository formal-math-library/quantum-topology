/-
Symmetries of the parameter of the Hecke algebra and the element of a power sum.
-/
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.LMOV.Congruence.CycleCharacter
import Canon.Lemmas.LMOV.Congruence.StandardTrace
import Canon.Lemmas.LMOV.Configuration.BaseChange

/-!
# Symmetries of the parameter

An involution `σ` of a field with `σ s = η c s` for a sign `η`, with `σ t - 1 = c (t - 1)` and
`σ [n] = (κ c) ^ (n - 1) [n]`, extends to a semilinear ring map of the Hecke algebras at `t = s²`
that takes `T` to `c T` and the crossing `s⁻¹ T` to `η` times itself.  This covers `s ↦ -s`
(`η = -1`, `c = 1`, `κ = 1`) and `s ↦ -s⁻¹` (`η = 1`, `c = -t⁻¹`, `κ = -1`).

The map respects the Ocneanu traces and the top trace.  The Casimir pairing makes it orthogonal on
block traces, so it takes an element whose block traces are the characters at the cycle of length
`n` to one whose block traces are `κ ^ (n - 1)` times these characters.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep HeckeAlgebraB.Induced Braid YoungDiagram

variable {K : Type*} [Field K]

/-- An involution of the field that acts on the coordinates of the skein relation as a symmetry,
with the sign `η` on the crossings and the factor `c` on the generators; `κ` is the sign of the
quantum integers. -/
structure IsParamSymmetry (s : Kˣ) (σ : K →+* K) (η c κ : Kˣ) : Prop where
  /-- The image of `s`. -/
  map_unit : σ (s : K) = η * c * s
  /-- The crossings change by a sign. -/
  mul_self : η * η = 1
  /-- The quadratic relation is kept. -/
  map_sub_one : σ ((s ^ 2 : Kˣ) : K) - 1 = c * (((s ^ 2 : Kˣ) : K) - 1)
  /-- The quantum integers. -/
  map_qnum : ∀ n : ℕ, 0 < n →
    σ (qnum (s ^ 2) n) = (κ : K) ^ (n - 1) * (c : K) ^ (n - 1) * qnum (s ^ 2) n
  /-- The map is an involution. -/
  involutive : ∀ x, σ (σ x) = x

namespace IsParamSymmetry

variable {s : Kˣ} {σ : K →+* K} {η c κ : Kˣ} (h : IsParamSymmetry s σ η c κ)

include h

/-- The image of `t = s²`. -/
theorem map_sq : σ ((s ^ 2 : Kˣ) : K) = (c : K) ^ 2 * ((s ^ 2 : Kˣ) : K) := by
  have e : (η : K) * η = 1 := by rw [← Units.val_mul, h.mul_self, Units.val_one]
  rw [Units.val_pow_eq_pow_val, map_pow, h.map_unit, mul_pow, mul_pow, sq (η : K), e, one_mul]

/-- The semilinear ring map that takes `T` to `c T`. -/
def symHom (N : ℕ) : Hk s N →+* Hk s N :=
  ((rescaleInvHom N c (((s ^ 2 : Kˣ) : K) - 1) ((s ^ 2 : Kˣ) : K)).comp
    (congrParam N (show σ (((s ^ 2 : Kˣ) : K) - 1) = (c : K) * (((s ^ 2 : Kˣ) : K) - 1) by
      rw [map_sub, map_one, h.map_sub_one]) h.map_sq).toAlgHom).toRingHom.comp
    (mapRingHom σ _ _ N)

/-- The image of a generator. -/
theorem symHom_T (N : ℕ) (i : Fin (N - 1)) :
    h.symHom N (T _ _ i) = (c : K) • (T _ _ i : Hk s N) := by
  change rescaleInvHom N c _ _ (congrParam N _ _ (mapRingHom σ _ _ N (T _ _ i))) = _
  rw [mapRingHom_T, congrParam_apply_T, rescaleInvHom, lift_T]

/-- The map is semilinear. -/
theorem symHom_smul (N : ℕ) (r : K) (x : Hk s N) :
    h.symHom N (r • x) = σ r • h.symHom N x := by
  change rescaleInvHom N c _ _ (congrParam N _ _ (mapRingHom σ _ _ N (r • x))) =
    σ r • rescaleInvHom N c _ _ (congrParam N _ _ (mapRingHom σ _ _ N x))
  rw [mapRingHom_smul, map_smul, map_smul]

/-- The image of a scalar. -/
theorem symHom_algebraMap (N : ℕ) (r : K) :
    h.symHom N (algebraMap K _ r) = algebraMap K _ (σ r) := by
  rw [Algebra.algebraMap_eq_smul_one, h.symHom_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The image of an element of a smaller algebra. -/
theorem symHom_incl {m N : ℕ} (hm : m ≤ N) (x : Hk s m) :
    h.symHom N (incl _ _ hm x) = incl _ _ hm (h.symHom m x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => simp only [AlgHom.commutes, h.symHom_algebraMap]
  | gen i => rw [incl_T, h.symHom_T, h.symHom_T, map_smul, incl_T]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- The map commutes with the placing of elements on bundles. -/
theorem symHom_slot {l : ℕ} (N p : ℕ) (x : Hk s l) :
    h.symHom N (slot _ _ N p x) = slot _ _ N p (h.symHom l x) := by
  by_cases hp : p + l ≤ N
  · rw [slot_of_le _ _ hp, slot_of_le _ _ hp, h.symHom_incl]
    congr 1
    induction x using HeckeAlgebraB.induction_on with
    | scalar r => simp only [AlgHom.commutes, h.symHom_algebraMap]
    | gen i => rw [shift_T, h.symHom_T, h.symHom_T, map_smul, shift_T]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  · rw [slot, dif_neg hp, slot, dif_neg hp, map_one]

/-- The image of a product through the last generator. -/
theorem symHom_mid (m : ℕ) (x y : Hk s (m + 1)) :
    h.symHom (m + 1 + 1) (up m x * gen (m + 1) m * up m y) =
      (c : K) • (up m (h.symHom (m + 1) x) * gen (m + 1) m * up m (h.symHom (m + 1) y)) := by
  have hup : ∀ w, h.symHom (m + 1 + 1) (up m w) = up m (h.symHom (m + 1) w) :=
    h.symHom_incl (Nat.le_succ (m + 1))
  rw [map_mul (h.symHom _), map_mul (h.symHom _), hup, hup, gen_of_lt (Nat.lt_succ_self m),
    h.symHom_T, mul_smul_comm, smul_mul_assoc]

/-- **The Ocneanu traces are respected.** -/
theorem map_family {p p' : K} (hp : σ p = c * p') : ∀ (N : ℕ) (x : Hk s N),
    family p' N (h.symHom N x) = σ (family p N x) := by
  have hs : ∀ N, N ≤ 1 → ∀ x : Hk s N, family p' N (h.symHom N x) = σ (family p N x) :=
    fun N hN x => by
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one hN x
    rw [h.symHom_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, family_one, family_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  intro N
  induction N with
  | zero => exact hs 0 (Nat.zero_le 1)
  | succ N ih =>
    cases N with
    | zero => exact hs 1 le_rfl
    | succ m =>
      intro x
      induction x using Induced.induction_up with
      | hup y =>
        rw [show (Induced.up m y : Hk s (m + 1 + 1)) = incl _ _ (Nat.le_succ (m + 1)) y from rfl,
          h.symHom_incl, family_incl, family_incl, ih]
      | hmid y y' =>
        rw [h.symHom_mid, map_smul, smul_eq_mul]
        change (c : K) * trGen p' (m + 1) _ = σ (trGen p (m + 1) _)
        rw [trGen_mid, trGen_mid, map_mul σ, hp, mul_assoc]
        congr 2
        rw [← map_mul (h.symHom _)]
        exact ih _
      | hadd y y' hy hy' => simp only [map_add, hy, hy']

/-- **The top trace is respected up to a power of `c`.** -/
theorem map_topTrace : ∀ (n : ℕ) (x : Hk s n),
    topTrace (s ^ 2) n (h.symHom n x) = (c : K) ^ (n - 1) * σ (topTrace (s ^ 2) n x) := by
  have hs : ∀ n, n ≤ 1 → ∀ x : Hk s n,
      topTrace (s ^ 2) n (h.symHom n x) = (c : K) ^ (n - 1) * σ (topTrace (s ^ 2) n x) :=
    fun n hn x => by
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one hn x
    rw [h.symHom_algebraMap, show n - 1 = 0 by omega, pow_zero, one_mul]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul (topTrace (s ^ 2) n), topTrace_one hn,
      smul_eq_mul, mul_one]
  intro n
  induction n with
  | zero => exact hs 0 (Nat.zero_le 1)
  | succ n ih =>
    cases n with
    | zero => exact hs 1 le_rfl
    | succ m =>
      intro x
      induction x using Induced.induction_up with
      | hup y =>
        rw [show (Induced.up m y : Hk s (m + 1 + 1)) = incl _ _ (Nat.le_succ (m + 1)) y from rfl,
          h.symHom_incl, topTrace_incl, topTrace_incl, map_zero, mul_zero]
      | hmid y y' =>
        rw [h.symHom_mid, map_smul, topTrace_mid, topTrace_mid, smul_eq_mul,
          ← map_mul (h.symHom _), ih, show m + 1 + 1 - 1 = m + 1 - 1 + 1 by omega, pow_succ (c : K)]
        ring
      | hadd y y' hy hy' => simp only [map_add, hy, hy', mul_add]

/-- **The image of a braid.** -/
theorem symHom_crossHom (N : ℕ) (β : BraidGroup N) :
    h.symHom N (crossHom s N β : Hk s N) =
      ((η ^ Multiplicative.toAdd (BraidGroup.exponentSum N β) : Kˣ) : K) •
        (crossHom s N β : Hk s N) := by
  let F : BraidGroup N →* (Hk s N)ˣ :=
    MonoidHom.mk'
      (fun β => Units.map (algebraMap K (Hk s N) : K →* Hk s N)
          (η ^ Multiplicative.toAdd (BraidGroup.exponentSum N β)) * crossHom s N β)
      fun α β => Units.ext (by
        simp only [Units.val_mul, map_mul, toAdd_mul, zpow_add, Units.coe_map, MonoidHom.coe_coe]
        exact (Algebra.commute_algebraMap_left _ _).mul_mul_mul_comm _ _)
  have e : (Units.map (h.symHom N).toMonoidHom).comp (crossHom s N) = F :=
    BraidGroup.hom_ext fun i => Units.ext (by
      change h.symHom N (crossHom s N (BraidGroup.σ i) : Hk s N) =
        algebraMap K (Hk s N) _ * (crossHom s N (BraidGroup.σ i) : Hk s N)
      rw [BraidGroup.exponentSum_σ, toAdd_ofAdd, zpow_one, crossHom, BraidGroup.lift_σ,
        ← Algebra.smul_def]
      change h.symHom N (((s⁻¹ : Kˣ) : K) • T _ _ i) =
        (η : K) • (((s⁻¹ : Kˣ) : K) • T _ _ i : Hk s N)
      rw [h.symHom_smul, h.symHom_T, smul_smul, smul_smul]
      congr 1
      have e : (η : K) * η = 1 := by rw [← Units.val_mul, h.mul_self, Units.val_one]
      rw [Units.val_inv_eq_inv_val, map_inv₀, h.map_unit]
      field_simp
      linear_combination -e)
  rw [Algebra.smul_def]
  exact congrArg Units.val (DFunLike.congr_fun e β)

/-- The image of the lift of a permutation. -/
theorem symHom_permT {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    h.symHom (m + 1) (permT (s ^ 2) w) =
      (c : K) ^ Garside.Perm.invCount w • permT (s ^ 2) w := by
  obtain ⟨l, rfl, hl⟩ := Garside.Perm.exists_isReduced w
  rw [permT, Garside.Perm.permBraid_wordPerm (braidRel_genT _) hl, hl]
  clear hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.length_cons, pow_succ' (c : K),
      show h.symHom (m + 1) (genT (s ^ 2) i) = (c : K) • genT (s ^ 2) i from
        h.symHom_T (m + 1) i,
      smul_mul_smul_comm]

variable [DecidableEq YoungDiagram] (ht : Admissible (s ^ 2))

/-- **The pairing of block traces is respected.** -/
theorem map_sum_blockTrace_mul {m : ℕ} (g k : Hk s (m + 1)) :
    σ (∑ ν ∈ diagramsOfSize (m + 1),
        Matrix.blockTrace (seminormalRep ht (m + 1) g) Std.shape ν *
          Matrix.blockTrace (seminormalRep ht (m + 1) k) Std.shape ν) =
      ∑ ν ∈ diagramsOfSize (m + 1),
        Matrix.blockTrace (seminormalRep ht (m + 1) (h.symHom _ g)) Std.shape ν *
          Matrix.blockTrace (seminormalRep ht (m + 1) (h.symHom _ k)) Std.shape ν := by
  rw [← image_shape_eq_diagramsOfSize (m + 1), ← sum_trGen_permT_mul ht,
    ← sum_trGen_permT_mul ht, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf := h.map_family (p := 0) (p' := 0) (by simp) (m + 1)
    (permT (s ^ 2) w * g * permT (s ^ 2) w⁻¹ * k)
  change trGen (0 : K) m _ = σ (trGen (0 : K) m _) at hf
  rw [map_mul σ, ← hf, map_mul (h.symHom _), map_mul (h.symHom _), map_mul (h.symHom _),
    h.symHom_permT, h.symHom_permT, Garside.Perm.invCount_inv]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Units.val_pow_eq_pow_val, map_pow, Units.val_inv_eq_inv_val, map_inv₀, h.map_sq, mul_inv,
    mul_pow, mul_assoc, ← mul_pow (c : K), ← sq, mul_right_comm, ← mul_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 c.ne_zero), one_pow, one_mul]

omit [DecidableEq YoungDiagram] in
/-- The map is surjective. -/
theorem symHom_surjective (N : ℕ) : Function.Surjective (h.symHom N) := by
  intro x
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨algebraMap K _ (σ r), by rw [h.symHom_algebraMap, h.involutive]⟩
  | gen i =>
    exact ⟨σ ((c⁻¹ : Kˣ) : K) • T _ _ i, by
      rw [h.symHom_smul, h.symHom_T, h.involutive, smul_smul, Units.inv_mul, one_smul]⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | mul x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u * v, map_mul _ _ _⟩

variable [CharZero K]

/-- **The element of the power sum is respected up to a sign.** -/
theorem blockTrace_symHom_eq {n : ℕ} {D : Hk s n}
    (hD : ∀ ν : YoungDiagram, ν.card = n →
      Matrix.blockTrace (seminormalRep ht n D) Std.shape ν = (cycleCharacter n ν : K))
    {ν : YoungDiagram} (hν : ν.card = n) :
    Matrix.blockTrace (seminormalRep ht n (h.symHom n D)) Std.shape ν =
      (κ : K) ^ (n - 1) * (cycleCharacter n ν : K) := by
  cases n with
  | zero =>
    have h0 : (cycleCharacter 0 ν : K) = 0 := by simp [cycleCharacter]
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_le_one (Nat.zero_le 1) D
    have hr := congrArg σ ((hD ν hν).trans h0)
    rw [h0, mul_zero, h.symHom_algebraMap]
    simp only [AlgHom.commutes, Matrix.blockTrace, Matrix.algebraMap_matrix_apply, map_sum,
      map_zero, if_true, Algebra.algebraMap_self, RingHom.id_apply] at hr ⊢
    exact hr
  | succ m =>
    obtain ⟨U, hU, e⟩ := exists_shapeIdem_eq ht hν
    obtain ⟨k, hk⟩ := h.symHom_surjective (m + 1) (matUnit ht U U)
    have hδ : ∀ μ, Matrix.blockTrace (seminormalRep ht (m + 1) (matUnit ht U U)) Std.shape μ =
        if μ = ν then (1 : K) else 0 := fun μ => by
      rw [seminormalRep_matUnit ht rfl, Matrix.blockTrace, Finset.sum_filter,
        Fintype.sum_eq_single U fun V hV => by simp [Ne.symm hV], hU]
      by_cases hμ : μ = ν
      · simp [hμ]
      · simp [hμ, Ne.symm hμ]
    have hmem : ν ∈ diagramsOfSize (m + 1) := LMOV.mem_diagramsOfSize.2 hν
    have h1 := h.map_sum_blockTrace_mul ht D k
    rw [Finset.sum_congr rfl fun μ hμ => by rw [hD μ (LMOV.mem_diagramsOfSize.1 hμ)],
      sum_cycleCharacter_mul_blockTrace ht m.succ_pos, map_mul, h.map_qnum _ m.succ_pos,
      hk] at h1
    have h2 := sum_cycleCharacter_mul_blockTrace ht m.succ_pos (matUnit ht U U)
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hmem] at h1 h2
    rw [← h1, h2, ← hk, h.map_topTrace]
    ring

end IsParamSymmetry

end LMOV.Congruence

end
