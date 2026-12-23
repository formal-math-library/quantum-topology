/-
The data at a root of unity for decorated bundles, and the bounds at one twist.
-/
import Canon.Lemmas.LMOV.Assembly.PureCongruence
import Canon.Lemmas.LMOV.Configuration.Error
import Canon.Lemmas.LMOV.Congruence.BlockExpectation
import Canon.Lemmas.LMOV.Congruence.CycleCharacter

/-!
# The bounds at one twist

A twisted link is one of decorated bundles whose sizes divide `n`.  The bounds on the cumulants of
configurations over the local ring give those on the cumulants of such bundles with power sums as
decorations over the field.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_cumulant_eq_of_ordinary`: some bundle is smaller than `n`.
* `LMOV.Assembly.exists_cumulant_sub_eq_of_allMarked`: all bundles have `n` strands.
* `LMOV.Assembly.exists_sq_mul_cumulant_eq_of_allMarked`: the bound of order two.
-/

noncomputable section

namespace LMOV.Assembly

open Finset Congruence Configuration Cumulant HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- The block traces of the unit on one strand. -/
theorem blockTrace_one_strand [DecidableEq YoungDiagram] {K : Type*} [Field K] [CharZero K]
    {u : Kˣ} (ht : Admissible (u ^ 2)) {ν : YoungDiagram} (hν : ν.card = 1) :
    Matrix.blockTrace (seminormalRep ht 1 (1 : Hk u 1)) Std.shape ν =
      (cycleCharacter 1 ν : K) := by
  classical
  have hbox : ∀ (U : Std 1) (j : Fin 1), U.box j = (0, 0) := fun U j => by
    have h1 := U.isStdSeq.fst_le j
    have h2 := U.isStdSeq.snd_le j
    have hj := j.isLt
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  obtain ⟨U, hU, -⟩ := exists_std_rowReading ν hν
  have huniq : ∀ V : Std 1, V = U := fun V => Std.ext fun j => by rw [hbox, hbox]
  have hrow : ν.rowLen 1 = 0 := Nat.eq_zero_of_not_pos fun h => by
    rw [← hU] at h
    obtain ⟨a, ha⟩ := Std.mem_shape.1 (mem_iff_lt_rowLen.2 h : ((1, 0) : ℕ × ℕ) ∈ U.shape)
    rw [hbox] at ha
    exact absurd ha (by simp)
  have hcol : ν.colLen 0 ≤ 1 := by
    by_contra h
    have h2 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 h) : ((1, 0) : ℕ × ℕ) ∈ ν)
    omega
  have hf : (univ.filter fun V : Std 1 => V.shape = ν) = {U} := by
    ext V
    simp [huniq V, hU]
  rw [cycleCharacter_eq one_pos hν, hookSign, if_pos (by omega),
    show ν.colLen 0 - 1 = 0 by omega, Matrix.blockTrace, hf]
  simp

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type} [Field K] [CharZero K]
  [DecidableEq YoungDiagram] (f : R →+* K) (P : Setting R)

/-- A setting over a local ring in a field at a root of unity where `q²` has order `n`. -/
structure IsRootSetting (ε : Rˣ) (ht : Admissible (Units.map (f : R →* K) P.s ^ 2)) : Prop where
  /-- The relations between the parameters. -/
  standard : P.IsStandard
  /-- The same relations at the powers. -/
  levelOne_standard : (P.levelOne f).IsStandard
  /-- The ring lies in the field. -/
  injective : Function.Injective f
  /-- The uniformiser is not zero. -/
  e_ne_zero : skeinE P.s P.n ≠ 0
  /-- Denominators are powers of the uniformiser. -/
  exists_mul_mem : ∀ x : K, ∃ (a : ℕ) (r : R), f (skeinE P.s P.n) ^ a * x = f r
  /-- The size is positive. -/
  n_pos : 0 < P.n
  /-- The value of `s ^ n` is a sign. -/
  sign_sq : ε ^ 2 = 1
  /-- The value of `s ^ n`. -/
  dvd_sub : skeinE P.s P.n ∣ ((P.s ^ P.n : Rˣ) : R) - ε
  /-- The weight is the sign to `n - 1`. -/
  weight_eq : P.weight = ((ε ^ (P.n - 1) : Rˣ) : R)
  /-- The decoration is `e` times the power sum. -/
  blockTrace_deco : ∀ ν : YoungDiagram, ν.card = P.n →
    Matrix.blockTrace (seminormalRep ht P.n (mapHk f P.s P.n P.deco)) Std.shape ν =
      f (skeinE P.s P.n) * (cycleCharacter P.n ν : K)
  /-- The power sums of the proper divisors have coefficients in the ring. -/
  exists_small : ∀ g, g ∣ P.n → g < P.n → ∃ y : Hk P.s g, ∀ ν : YoungDiagram, ν.card = g →
    Matrix.blockTrace (seminormalRep ht g (mapHk f P.s g y)) Std.shape ν =
      (cycleCharacter g ν : K)

/-- The bounds on the cumulants of configurations. -/
structure HasKhatBounds : Prop where
  /-- With an ordinary class. -/
  ordinary : ∀ (C : Config) (N : ℕ), C.IsValid → C.strands P.n C.classes ≤ N →
    (∃ c ∈ C.classes, C.marked c = false) →
      skeinE P.s P.n ^ (2 * C.markedCount C.classes) ∣ C.khat P N C.classes
  /-- With all classes marked. -/
  allMarked : ∀ (C : Config) (N : ℕ), C.IsValid → C.strands P.n C.classes ≤ N →
    (∀ c ∈ C.classes, C.marked c = true) → C.classes.Nonempty →
      ∃ y r : R,
        C.khat (P.levelOne f) N C.classes =
            f (skeinE P.s P.n ^ (2 * (C.classes.card - 1)) * y) ∧
          C.khat P N C.classes = skeinE P.s P.n ^ (2 * (C.classes.card - 1)) *
            ((P.n : R) ^ (C.classes.card - 1) * y + skeinE P.s P.n ^ 2 * r)

variable {f P} {ε : Rˣ} {ht : Admissible (Units.map (f : R →* K) P.s ^ 2)}
  (h : IsRootSetting f P ε ht) (hk : HasKhatBounds f P)
include h

omit [Algebra ℚ R] [CharZero K] in
/-- The uniformiser is not zero in the field. -/
theorem IsRootSetting.map_e_ne_zero : f (skeinE P.s P.n) ≠ 0 :=
  (map_ne_zero_iff f h.injective).2 h.e_ne_zero

omit [Algebra ℚ R] [CharZero K] in
/-- The image of the decoration on the first strands of `n`. -/
theorem IsRootSetting.blockTrace_slot_deco {g : ℕ} (hg : g = P.n) {ν : YoungDiagram}
    (hν : ν.card = g) :
    Matrix.blockTrace (seminormalRep ht g (mapHk f P.s g (slot _ _ g 0 P.deco))) Std.shape ν =
      f (skeinE P.s P.n) * (cycleCharacter g ν : K) := by
  subst hg
  rw [slot_zero_eq_tower le_rfl, incl_refl_apply]
  exact h.blockTrace_deco ν hν

omit [Algebra ℚ R] [CharZero K] h in
/-- Over the field the decorations of the ring are those of the power sums with the factor `e` on
the bundles of `n` strands. -/
theorem cumulant_map_eq {B : Bundled} (hB : B.IsValid) {N : ℕ}
    (hN : B.strands B.classes ≤ N) (DR : ∀ c, Hk P.s (B.size c))
    (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (B.size c)) (lam : ℕ → K)
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K))
    (hDR : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (mapHk f P.s (B.size c) (DR c))) Std.shape ν =
        lam c * (cycleCharacter (B.size c) ν : K)) :
    f (cumulant (B.value P.s P.circle P.param N DR) B.classes) = (∏ c ∈ B.classes, lam c) *
      cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D) B.classes := by
  rw [map_cumulant]
  simp only [Bundled.map_value]
  rw [← (Bundled.isMultilinearMoments_value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param)
    hB hN).cumulant_smul subset_rfl lam (fun c => lam c • D c) D fun _ _ => rfl]
  refine Bundled.cumulant_eq_of_blockTrace_eq _ _ _ ht hB hN fun c hc ν hν => ?_
  simp only [Matrix.blockTrace, map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_sum]
  exact (hDR c hc ν hν).trans (congrArg (lam c * ·) (hD c hc ν hν).symm)

omit [Algebra ℚ R] [CharZero K] in
/-- **Some bundle is smaller than `n`.** -/
theorem exists_cumulant_eq_of_ordinary
    (hord : ∀ (B : Bundled) (N : ℕ) (mk : ℕ → Bool) (D : ∀ c, Hk P.s (B.size c)),
      B.IsValid → B.strands B.classes ≤ N → (∀ c ∈ B.classes, mk c = false → 0 < B.size c) →
      (∀ c ∈ B.classes, mk c = true → B.size c = P.n ∧ D c = slot _ _ (B.size c) 0 P.deco) →
      (∃ c ∈ B.classes, mk c = false) →
        skeinE P.s P.n ^ (2 * (B.classes.filter fun c => mk c = true).card) ∣
          cumulant (B.value P.s P.circle P.param N D) B.classes)
    {B : Bundled} (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N)
    (hsize : ∀ c ∈ B.classes, B.size c ∣ P.n) (hlt : ∃ c ∈ B.classes, B.size c ≠ P.n)
    (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (B.size c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K)) :
    ∃ y : R, cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D)
        B.classes =
      f (skeinE P.s P.n ^ (B.classes.filter fun c => B.size c = P.n).card * y) := by
  classical
  have hex : ∀ c, ∃ y : Hk P.s (B.size c), (B.size c = P.n → y = slot _ _ _ 0 P.deco) ∧
      (c ∈ B.classes → ∀ ν : YoungDiagram, ν.card = B.size c →
        Matrix.blockTrace (seminormalRep ht (B.size c) (mapHk f P.s (B.size c) y)) Std.shape ν =
          (if B.size c = P.n then f (skeinE P.s P.n) else 1) *
            (cycleCharacter (B.size c) ν : K)) := fun c => by
    by_cases hc : B.size c = P.n
    · exact ⟨_, fun _ => rfl, fun _ ν hν => by rw [if_pos hc, h.blockTrace_slot_deco hc hν]⟩
    by_cases hcB : c ∈ B.classes
    · obtain ⟨y, hy⟩ := h.exists_small _ (hsize c hcB)
        (lt_of_le_of_ne (Nat.le_of_dvd h.n_pos (hsize c hcB)) hc)
      exact ⟨y, fun e => absurd e hc, fun _ ν hν => by rw [if_neg hc, one_mul, hy ν hν]⟩
    · exact ⟨0, fun e => absurd e hc, fun e => absurd e hcB⟩
  choose DR hmk hDR using hex
  obtain ⟨z, hz⟩ := hord B N (fun c => decide (B.size c = P.n)) DR hB hN
    (fun c hc _ => Nat.pos_of_dvd_of_pos (hsize c hc) h.n_pos)
    (fun c _ hc => ⟨of_decide_eq_true hc, hmk c (of_decide_eq_true hc)⟩)
    (by simpa using hlt)
  have e := cumulant_map_eq (ht := ht) hB hN DR D _ hD hDR
  rw [hz, prod_ite, prod_const, prod_const_one, mul_one, map_mul, map_pow] at e
  simp only [decide_eq_true_eq] at e
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero _ h.map_e_ne_zero) (e.symm.trans ?_)⟩
  rw [map_mul, map_pow, ← mul_assoc, ← pow_add, two_mul]

variable {k : ℕ} {word : List (ℕ × Bool)} {lab : ℕ → ℕ} {N : ℕ}

omit [Algebra ℚ R] [DecidableEq YoungDiagram] h in
/-- A configuration with all classes marked is valid when its bundles are. -/
theorem isValid_allMarked {size : ℕ → ℕ} (hB : (Bundled.mk k word lab size).IsValid) :
    (Config.mk k word lab fun _ => true).IsValid :=
  ⟨hB.isWordOn, hB.lab_perm, fun p hp q hq e _ => hB.sameCycle p hp q hq e⟩

omit [Algebra ℚ R] [DecidableEq YoungDiagram] h in
/-- The bundles of one strand are fewer strands. -/
theorem strands_one_le (hn : 0 < P.n) (S : Finset ℕ) :
    (Bundled.mk k word lab fun _ => 1).strands S ≤
      (Bundled.mk k word lab fun _ => P.n).strands S :=
  sum_le_sum fun p _ => by
    simp only [Bundled.sizes]
    split_ifs with hc
    · exact hn
    · exact le_rfl

include hk

omit [Algebra ℚ R] [CharZero K] in
/-- **All bundles have `n` strands:** the congruence with single strands at the powers. -/
theorem exists_cumulant_sub_eq_of_allMarked
    (hB : (Bundled.mk k word lab fun _ => P.n).IsValid)
    (hN : (Bundled.mk k word lab fun _ => P.n).strands ((range k).image lab) ≤ N)
    (hne : ((range k).image lab).Nonempty) (D : ℕ → Hk (Units.map (f : R →* K) P.s) P.n)
    (hD : ∀ c ∈ (range k).image lab, ∀ ν : YoungDiagram, ν.card = P.n →
      Matrix.blockTrace (seminormalRep ht P.n (D c)) Std.shape ν = (cycleCharacter P.n ν : K)) :
    ∃ y : R, f (∏ c ∈ (range k).image lab,
          P.weight ^ (((range k).filter fun p => lab p = c).card - 1)) *
        cumulant ((Bundled.mk k word lab fun _ => P.n).value (Units.map (f : R →* K) P.s)
          (f P.circle) (f P.param) N D) ((range k).image lab) -
      (P.n : K) ^ (((range k).image lab).card - 1) *
        cumulant ((Bundled.mk k word lab fun _ => 1).value (P.levelOne f).s
          (P.levelOne f).circle (P.levelOne f).param N fun _ => 1) ((range k).image lab) =
      f (skeinE P.s P.n ^ ((range k).image lab).card * y) := by
  classical
  obtain ⟨r, hr⟩ := exists_cumulant_eq_levelOne_of_khat f (k := k) (word := word) (lab := lab)
    (P := P) ⟨hB.isWordOn, hB.lab_perm, hB.sameCycle⟩
    ((strands_one_le h.n_pos _).trans hN)
    (hk.allMarked (Config.mk k word lab fun _ => true) N (isValid_allMarked hB) hN
      (fun _ _ => rfl) hne) hne
  have e := cumulant_map_eq (ht := ht) hB hN (fun _ => P.deco) D (fun _ => f (skeinE P.s P.n)) hD
    fun c _ ν hν => h.blockTrace_deco ν hν
  rw [prod_const] at e
  simp only [Bundled.classes] at e
  rw [map_mul] at hr
  refine ⟨r, mul_left_cancel₀
    (pow_ne_zero ((range k).image lab).card h.map_e_ne_zero) ?_⟩
  rw [mul_sub, mul_left_comm, ← e, hr, mul_left_comm, add_sub_cancel_left, map_mul, map_mul,
    map_pow, map_pow, ← mul_assoc, ← pow_add, two_mul]

omit [Algebra ℚ R] [CharZero K] in
/-- **All bundles have `n` strands:** the bound of order two. -/
theorem exists_sq_mul_cumulant_eq_of_allMarked
    (hB : (Bundled.mk k word lab fun _ => P.n).IsValid)
    (hN : (Bundled.mk k word lab fun _ => P.n).strands ((range k).image lab) ≤ N)
    (hne : ((range k).image lab).Nonempty) (D : ℕ → Hk (Units.map (f : R →* K) P.s) P.n)
    (hD : ∀ c ∈ (range k).image lab, ∀ ν : YoungDiagram, ν.card = P.n →
      Matrix.blockTrace (seminormalRep ht P.n (D c)) Std.shape ν = (cycleCharacter P.n ν : K)) :
    ∃ y : R, f (skeinE P.s P.n) ^ 2 * cumulant ((Bundled.mk k word lab fun _ => P.n).value
        (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D) ((range k).image lab) =
      f (skeinE P.s P.n ^ ((range k).image lab).card * y) := by
  classical
  obtain ⟨y, r, -, hP⟩ := hk.allMarked (Config.mk k word lab fun _ => true) N
    (isValid_allMarked hB) hN (fun _ _ => rfl) hne
  rw [Config.khat_eq_mul_cumulant _ _ subset_rfl,
    show (Config.mk k word lab fun _ => true).bundledDeco P = fun _ => P.deco from
      funext fun c => dif_pos rfl] at hP
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, ∏ c ∈ (range k).image lab,
      (Config.mk k word lab fun _ => true).classWeight P c = u := by
    refine ⟨∏ c ∈ (range k).image lab,
      (ε ^ (P.n - 1)) ^ (((range k).filter fun p => lab p = c).card - 1), ?_⟩
    simp [Units.coe_prod, classWeight_allMarked, h.weight_eq]
  refine ⟨((u⁻¹ : Rˣ) : R) * ((P.n : R) ^ (((range k).image lab).card - 1) * y +
    skeinE P.s P.n ^ 2 * r),
    mul_left_cancel₀ (pow_ne_zero ((range k).image lab).card h.map_e_ne_zero) ?_⟩
  have e := cumulant_map_eq (ht := ht) hB hN (fun _ => P.deco) D (fun _ => f (skeinE P.s P.n)) hD
    fun c _ ν hν => h.blockTrace_deco ν hν
  rw [prod_const] at e
  simp only [Bundled.classes] at e
  have hc : cumulant ((Bundled.mk k word lab fun _ => P.n).value P.s P.circle P.param N
      fun _ => P.deco) ((range k).image lab) =
      ((u⁻¹ : Rˣ) : R) * (skeinE P.s P.n ^ (2 * (((range k).image lab).card - 1)) *
        ((P.n : R) ^ (((range k).image lab).card - 1) * y + skeinE P.s P.n ^ 2 * r)) := by
    have hP' := congrArg (((u⁻¹ : Rˣ) : R) * ·) hP
    simp only [← mul_assoc (((u⁻¹ : Rˣ) : R))] at hP' ⊢
    refine Eq.trans ?_ hP'
    rw [show ((u⁻¹ : Rˣ) : R) * ∏ c ∈ (Config.mk k word lab fun _ => true).classes,
      (Config.mk k word lab fun _ => true).classWeight P c = 1 from
        (congrArg _ hu).trans u.inv_mul, one_mul]
    rfl
  rw [mul_left_comm, ← e, hc]
  simp only [← map_pow, ← map_mul]
  congr 1
  have hl : skeinE P.s P.n ^ ((range k).image lab).card *
      skeinE P.s P.n ^ ((range k).image lab).card =
      skeinE P.s P.n ^ 2 * skeinE P.s P.n ^ (2 * (((range k).image lab).card - 1)) := by
    rw [← pow_add, ← pow_add]
    exact congrArg _ (by have := hne.card_pos; omega)
  linear_combination (-((u⁻¹ : Rˣ) : R) *
    ((P.n : R) ^ (((range k).image lab).card - 1) * y + skeinE P.s P.n ^ 2 * r)) * hl

end LMOV.Assembly

end
