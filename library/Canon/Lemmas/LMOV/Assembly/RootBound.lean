/-
The bounds at a root of unity for power sums on the components of a labelled word.
-/
import Canon.Lemmas.LMOV.Assembly.OrdinaryClasses
import Canon.Lemmas.LMOV.Assembly.RootSetting
import Canon.Lemmas.LMOV.Assembly.TwistedDecoration
import Canon.Lemmas.LMOV.Assembly.Twisting

/-!
# The root bounds of decorated bundles

Let `q²` have order `n` at the root.  For a labelled word with the power sum of `b c` on the class
`c`, twisting by `t` turns it into bundles whose sizes divide `n`, for which the bounds of
configurations apply; as they hold for infinitely many `t` they hold without twist.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_cumulant_eq_pow_mul`: some size is not a multiple of `n`.
* `LMOV.Assembly.exists_cumulant_sub_eq_pow_mul`: all sizes are multiples of `n`.
* `LMOV.Assembly.exists_sq_mul_cumulant_eq`: the bound of order two.
-/

noncomputable section

namespace LMOV.Configuration.Bundled

/-- The sizes divided by `n`. -/
def divideSize (B : Bundled) (n : ℕ) : Bundled :=
  { B with size := fun c => B.size c / n }

/-- Division keeps a valid word valid. -/
theorem IsValid.divideSize {B : Bundled} (hB : B.IsValid) (n : ℕ) : (B.divideSize n).IsValid :=
  ⟨hB.isWordOn, hB.lab_perm, hB.sameCycle⟩

/-- Division adds no strands. -/
theorem strands_divideSize_le (B : Bundled) (n : ℕ) (S : Finset ℕ) :
    (B.divideSize n).strands S ≤ B.strands S :=
  Finset.sum_le_sum fun p _ => by
    show (if p < B.k ∧ B.lab p ∈ S then B.size (B.lab p) / n else 0) ≤
      if p < B.k ∧ B.lab p ∈ S then B.size (B.lab p) else 0
    split_ifs
    · exact Nat.div_le_self _ _
    · exact le_rfl

end LMOV.Configuration.Bundled

namespace LMOV.Assembly

open Finset Congruence Configuration Cumulant HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- A positive power of an admissible unit is admissible. -/
theorem admissible_pow {K : Type*} [Field K] {t : Kˣ} (ht : Admissible t) {n : ℕ} (hn : 0 < n) :
    Admissible (t ^ n) := fun k => by
  have key : ∀ j : ℕ, qnum t ((n * j : ℕ) : ℤ) = qnum t n * qnum (t ^ n) j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.cast_add, qnum_add, ih, Nat.cast_succ, qnum_add_one, mul_add]
      simp only [zp, zpow_natCast, pow_mul]
      ring
  rw [← Nat.cast_succ]
  refine isUnit_of_mul_isUnit_right (x := qnum t n) ?_
  rw [← key]
  exact ht.isUnit_qnum (by have := Nat.mul_pos hn k.succ_pos; omega)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : Type} [Field K] [CharZero K]
  [DecidableEq YoungDiagram] {f : R →+* K} {P : Setting R} {ε : Rˣ}
  {ht : Admissible (Units.map (f : R →* K) P.s ^ 2)}

/-- The size of the parts of a class of the twisted word. -/
def partSizeAt (n : ℕ) (B : Bundled) (c : ℕ) : ℕ :=
  if c ∈ B.classes then n.gcd (B.size c) else n

omit [Algebra ℚ R] [CharZero K] [DecidableEq YoungDiagram] in
/-- A kink is worth `v⁻¹` in the field. -/
theorem map_kink (hP : P.IsStandard) :
    f P.circle * crossValue (Units.map (f : R →* K) P.s) (f P.param) = f (P.v⁻¹ : Rˣ) := by
  rw [← hP.circle_mul_crossValue, map_mul, crossValue, crossValue, map_mul]
  rfl

omit [DecidableEq YoungDiagram] in
/-- The value at more strands. -/
theorem cumulant_eq_of_le {B : Bundled} (hB : B.IsValid) {S : Type*} [CommRing S] {s : Sˣ}
    (circle param : S) {N N' : ℕ} (hN : B.strands B.classes ≤ N) (h : N ≤ N')
    (D : ∀ c, Hk s (B.size c)) :
    cumulant (B.value s circle param N' D) B.classes =
      cumulant (B.value s circle param N D) B.classes :=
  cumulant_congr fun _ hT _ => Bundled.value_eq_value_of_le circle param hB.isWordOn h _
    ((B.strands_mono hT).trans hN) D

/-- The cumulant of a twisted word is a multiple of that of the twisted power sums. -/
theorem cumulant_twisted_eq {B : Bundled} (hB : B.IsValid) {u : Kˣ} (cK pK : K)
    (htu : Admissible (u ^ 2)) {m g r : ℕ → ℕ}
    (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hr : ∀ c ∈ B.classes, (m c).Coprime (r c)) (hg : ∀ c ∈ B.classes, 0 < g c) {N : ℕ}
    (hN : (B.twisted m g r).strands B.classes ≤ N) (D : ∀ c, Hk u (g c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = g c →
      Matrix.blockTrace (seminormalRep htu (g c) (D c)) Std.shape ν =
        (cycleCharacter (g c) ν : K)) :
    cumulant ((B.twisted m g r).value u cK pK N D) B.classes =
      (∏ c ∈ B.classes, (cK * crossValue u pK) ^ (r c * g c)) *
        cumulant (B.value u cK pK N fun c => ∑ ν ∈ diagramsOfSize (B.size c),
          ((cycleCharacter (B.size c) ν : K) *
            zp u ((r c : ℤ) * (2 * contentSum ν / (m c : ℤ)))) •
              shapeIdem htu (B.size c) ν) B.classes := by
  rw [← cumulant_prod_mul]
  refine cumulant_congr fun T hT _ => ?_
  have h := Bundled.value_twisted_powerSum u cK pK htu hB hm hr hg
    (((B.twisted m g r).strands_mono hT).trans hN) D (fun _ => 1)
    fun c hc _ lam hl => (hD c hc lam hl).trans (one_mul _).symm
  simp only [one_mul] at h
  rw [h, prod_pow_eq_pow_sum, Finset.filter_mem_eq_inter, inter_eq_right.2 hT]

variable (h : IsRootSetting f P ε ht) (hk : HasKhatBounds f P)
include h

omit [Algebra ℚ R] [CharZero K] in
/-- The weight is a unit. -/
theorem IsRootSetting.isUnit_weight : IsUnit P.weight := by
  rw [h.weight_eq]
  exact Units.isUnit _

omit [Algebra ℚ R] [CharZero K] in
/-- The twists at which the sizes of the twisted word divide `n`. -/
theorem twist_params {B : Bundled} (hpos : ∀ c ∈ B.classes, 0 < B.size c) {t : ℕ}
    (hT : t ∈ oddTwists (∏ c ∈ B.classes, B.size c)) :
    ∀ c ∈ B.classes, 0 < partSizeAt P.n B c ∧ partSizeAt P.n B c ∣ P.n ∧
      (0 < B.size c / partSizeAt P.n B c ∧
        B.size c = B.size c / partSizeAt P.n B c * partSizeAt P.n B c) ∧
      (B.size c / partSizeAt P.n B c).Coprime (t * (P.n / partSizeAt P.n B c)) ∧
      t * (P.n / partSizeAt P.n B c) * partSizeAt P.n B c = P.n * t := by
  intro c hc
  have hgd : partSizeAt P.n B c = P.n.gcd (B.size c) := if_pos hc
  have hgn := Nat.gcd_dvd_left P.n (B.size c)
  have hgb := Nat.gcd_dvd_right P.n (B.size c)
  have hg : 0 < P.n.gcd (B.size c) := Nat.gcd_pos_of_pos_left _ h.n_pos
  rw [hgd]
  refine ⟨hg, hgn, ⟨Nat.div_pos (Nat.le_of_dvd (hpos c hc) hgb) hg,
    (Nat.div_mul_cancel hgb).symm⟩, ?_, ?_⟩
  · exact Nat.Coprime.mul_right
      ((coprime_of_mem_oddTwists hT
        ((Nat.div_dvd_of_dvd hgb).trans (dvd_prod_of_mem _ hc))).symm)
      (Nat.coprime_div_gcd_div_gcd hg).symm
  · rw [mul_assoc, Nat.div_mul_cancel hgn, mul_comm]

omit [Algebra ℚ R] in
/-- The cumulant of the power sums twisted `t` times through the twisted word. -/
theorem cumulant_twistWord_eq {B : Bundled} (hB : B.IsValid) {t : ℕ} {m g r : ℕ → ℕ}
    (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hr : ∀ c ∈ B.classes, (m c).Coprime (r c)) (hg : ∀ c ∈ B.classes, 0 < g c)
    (hrg : ∀ c ∈ B.classes, r c * g c = P.n * t) {N : ℕ}
    (hN : (B.twisted m g r).strands B.classes ≤ N)
    (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (g c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = g c →
      Matrix.blockTrace (seminormalRep ht (g c) (D c)) Std.shape ν =
        (cycleCharacter (g c) ν : K)) :
    cumulant ((B.twisted m g r).value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D)
        B.classes =
      f ((P.v⁻¹ ^ (B.classes.card * (P.n * t)) : Rˣ) : R) *
        cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N
          (twisted f (P.s ^ P.n) (cycleCoeff B.size) (shapeExponent B.size)
            (shapeComponent f P.s ht B.size) t)) B.classes := by
  rw [cumulant_twisted_eq hB _ _ ht hm hr hg hN D hD, map_kink h.standard,
    prod_congr rfl fun c hc => congrArg _ (hrg c hc), prod_const, ← pow_mul,
    mul_comm (P.n * t)]
  refine congrArg₂ (· * ·)
    ((map_pow f _ _).symm.trans (congrArg f (Units.val_pow_eq_pow_val _ _).symm))
    (cumulant_congr fun T hTB _ => Bundled.value_congr _ _ _ fun c hc _ =>
      (twisted_eq_sum_torus f P.s ht B.size (hm c hc).1 (hm c hc).2 (hrg c hc)).symm)

include hk

/-- **Some size is not a multiple of `n`:** the cumulant vanishes to the number of those that
are. -/
theorem exists_cumulant_eq_pow_mul {B : Bundled} (hB : B.IsValid)
    (hpos : ∀ c ∈ B.classes, 0 < B.size c) (hnd : ∃ c ∈ B.classes, ¬P.n ∣ B.size c) {N : ℕ}
    (hN : B.strands B.classes ≤ N) (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (B.size c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K)) :
    ∃ y : R, cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D)
        B.classes =
      f (skeinE P.s P.n ^ (B.classes.filter fun c => P.n ∣ B.size c).card * y) := by
  obtain ⟨y, hy⟩ := exists_cumulant_eq_pow_mul_of_forall_odd f h.injective h.e_ne_zero
    h.exists_mul_mem (P.s ^ P.n) ε h.sign_sq h.dvd_sub
    (Bundled.isMultilinearMoments_value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) hB hN)
    (cycleCoeff B.size) (shapeExponent B.size) (shapeComponent f P.s ht B.size)
    (fun c => (B.size c : ℤ) - 1) (fun c j => two_dvd_twistExponent_sub _ _)
    (B.classes.filter fun c => P.n ∣ B.size c).card
    (oddTwists_infinite (prod_pos hpos)) (fun _ => odd_of_mem_oddTwists) fun t hT => by
    have hp := twist_params h hpos hT
    set B' := B.twisted (fun c => B.size c / partSizeAt P.n B c) (partSizeAt P.n B)
      fun c => t * (P.n / partSizeAt P.n B c) with hB'
    have hm := fun c hc => (hp c hc).2.2.1
    have hv : B'.IsValid := hB.twisted hm fun c hc => (hp c hc).2.2.2.1
    have hcl : B'.classes = B.classes := Bundled.classes_twisted hm
    set N' := max N (B'.strands B.classes)
    have hdeco := fun c (ν : YoungDiagram) (hν : ν.card = partSizeAt P.n B c) =>
      blockTrace_components_powerSum f P.s ht (partSizeAt P.n B) c hν
    obtain ⟨c₀, hc₀, hc₀'⟩ := hnd
    obtain ⟨z, hz⟩ := exists_cumulant_eq_of_ordinary h (fun B₀ N₀ mk D₀ hB₀ hN₀ hsz hmk hord =>
      Bundled.dvd_cumulant_of_khat h.isUnit_weight hk.ordinary hB₀ hN₀ mk hsz D₀ hmk hord)
        hv (N := N') (hcl ▸ le_max_right _ _)
      (fun c hc => (hp c (hcl ▸ hc)).2.1)
      ⟨c₀, hcl ▸ hc₀, fun e => hc₀' <| by
        rw [show B'.size c₀ = partSizeAt P.n B c₀ from rfl, partSizeAt, if_pos hc₀] at e
        exact e ▸ Nat.gcd_dvd_right _ _⟩
      (components (cycleCoeff (partSizeAt P.n B)) (shapeComponent f P.s ht (partSizeAt P.n B)))
      fun c _ => hdeco c
    rw [hcl] at hz
    have e := (cumulant_twistWord_eq h hB hm (fun c hc => (hp c hc).2.2.2.1)
      (fun c hc => (hp c hc).1) (fun c hc => (hp c hc).2.2.2.2) (le_max_right _ _) _
      fun c _ => hdeco c).symm.trans hz
    rw [cumulant_eq_of_le hB _ _ hN (le_max_left _ _)] at e
    refine ⟨((P.v ^ (B.classes.card * (P.n * t)) : Rˣ) : R) * z, ?_⟩
    rw [mul_left_comm, map_mul, show B.classes.filter (fun c => P.n ∣ B.size c) =
      B.classes.filter fun c => B'.size c = P.n from filter_congr fun c hc => by
        rw [show B'.size c = partSizeAt P.n B c from rfl, partSizeAt, if_pos hc,
          Nat.gcd_eq_left_iff_dvd], ← e, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one, map_one, one_mul]
  exact ⟨y, (Bundled.cumulant_eq_of_blockTrace_eq (Units.map (f : R →* K) P.s) _ _ ht hB hN
    fun c hc ν hν => (hD c hc ν hν).trans
    (blockTrace_components_powerSum f P.s ht B.size c hν).symm).trans hy⟩

omit hk [Algebra ℚ R] [CharZero K] in
/-- The idempotents of the shapes at the powers. -/
theorem admissible_levelOne : Admissible ((P.levelOne f).s ^ 2) := by
  rw [show (P.levelOne f).s ^ 2 = (Units.map (f : R →* K) P.s ^ 2) ^ P.n from
    (pow_right_comm (Units.map (f : R →* K) P.s) P.n 2)]
  exact admissible_pow ht h.n_pos

omit [Algebra ℚ R] hk in
/-- The cumulant of the power sums twisted `t` times at the powers through the twisted word. -/
theorem cumulant_twistWord_levelOne_eq {B : Bundled} (hB : B.IsValid)
    (ht₁ : Admissible ((P.levelOne f).s ^ 2)) {t : ℕ}
    (hpos : ∀ c ∈ B.classes, 0 < B.size c) (hr : ∀ c ∈ B.classes, (B.size c).Coprime t) {N : ℕ}
    (hN : (B.twisted B.size (fun _ => 1) fun _ => t).strands B.classes ≤ N) :
    cumulant ((B.twisted B.size (fun _ => 1) fun _ => t).value (P.levelOne f).s
        (P.levelOne f).circle (P.levelOne f).param N fun _ => 1) B.classes =
      f ((P.v⁻¹ ^ (B.classes.card * (P.n * t)) : Rˣ) : R) *
        cumulant (B.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N
          (twisted f (P.s ^ P.n) (cycleCoeff B.size) (shapeExponent B.size)
            (fun c ν => shapeIdem ht₁ (B.size c) ν.1) t)) B.classes := by
  refine (cumulant_twisted_eq (B := B) hB _ _ ht₁ (m := B.size) (g := fun _ => 1) (r := fun _ => t)
    (fun c hc => ⟨hpos c hc, (mul_one _).symm⟩) hr (fun _ _ => one_pos) hN (fun _ => 1)
    fun c _ ν hν => blockTrace_one_strand ht₁ hν).trans ?_
  rw [h.levelOne_standard.circle_mul_crossValue]
  refine congrArg₂ (· * ·) ?_ (cumulant_congr fun T hTB _ =>
    Bundled.value_congr _ _ _ fun c hc _ => ?_)
  · rw [prod_const, mul_one, ← pow_mul, mul_comm t]
    show ((((Units.map (f : R →* K) P.v ^ P.n)⁻¹ : Kˣ) : K)) ^ _ = _
    rw [← inv_pow, ← map_inv, ← Units.val_pow_eq_pow_val, ← pow_mul,
      show P.n * (B.classes.card * t) = B.classes.card * (P.n * t) by ring, ← map_pow]
    rfl
  · have hy : twisted f (P.s ^ P.n) (cycleCoeff B.size) (shapeExponent B.size)
        (fun c ν => shapeIdem ht₁ (B.size c) ν.1) t c =
        twisted (RingHom.id K) ((P.levelOne f).s ^ 1) (cycleCoeff B.size) (shapeExponent B.size)
          (fun c ν => shapeIdem ht₁ (B.size c) ν.1) t c := by
      refine sum_congr rfl fun ν _ => ?_
      rw [pow_one, show f (((P.s ^ P.n) ^ ((t : ℤ) * shapeExponent B.size c ν) : Rˣ) : R) =
        (((P.levelOne f).s ^ ((t : ℤ) * shapeExponent B.size c ν) : Kˣ) : K) by
          rw [show (P.levelOne f).s = Units.map (f : R →* K) (P.s ^ P.n) from (map_pow _ _ _).symm,
            ← map_zpow]
          rfl]
      rfl
    rw [hy]
    exact (twisted_eq_sum_torus (RingHom.id K) (P.levelOne f).s ht₁ B.size (n := 1) (t := t)
      (m := B.size c) (g := 1) (r := t) (hpos c hc) (mul_one _).symm
      (by rw [mul_one, one_mul])).symm

omit hk [Algebra ℚ R] [CharZero K] in
/-- The weights of the twisted word have the parity of the parts. -/
theorem prod_weight_twisted {B : Bundled} {m g r : ℕ → ℕ}
    (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) {t : ℕ} (ht' : Odd t)
    (hr : ∀ c ∈ B.classes, r c = t)
    (hodd : ∀ c ∈ B.classes, Odd ((range B.k).filter fun p => B.lab p = c).card) :
    ∏ c ∈ B.classes, P.weight ^
        (((range (B.twisted m g r).k).filter fun p => (B.twisted m g r).lab p = c).card - 1) =
      ((∏ c ∈ B.classes, ε ^ ((P.n - 1) * m c) : Rˣ) : R) := by
  rw [Units.coe_prod]
  refine prod_congr rfl fun c hc => ?_
  rw [Bundled.card_positions_twisted hm hc, h.weight_eq, ← Units.val_pow_eq_pow_val, ← pow_mul]
  refine congrArg Units.val ?_
  obtain ⟨i, hi⟩ := hodd c hc
  obtain ⟨j, hj⟩ := ht'
  rw [hr c hc, hi, hj, show m c * (2 * i + 1) + (2 * j + 1) - 1 = m c + 2 * (m c * i + j) by
    rw [show m c * (2 * i + 1) + (2 * j + 1) = m c + 2 * (m c * i + j) + 1 by ring,
      Nat.add_sub_cancel],
    mul_add, pow_add, Nat.mul_left_comm, pow_mul ε 2, h.sign_sq, one_pow, mul_one]

/-- **All sizes are multiples of `n`:** the congruence with the sizes divided by `n` at the
powers. -/
theorem exists_cumulant_sub_eq_pow_mul {B : Bundled} (hB : B.IsValid)
    (hpos : ∀ c ∈ B.classes, 0 < B.size c) (hdvd : ∀ c ∈ B.classes, P.n ∣ B.size c)
    (hodd : ∀ c ∈ B.classes, Odd ((range B.k).filter fun p => B.lab p = c).card)
    (hne : B.classes.Nonempty) {N : ℕ}
    (hN : B.strands B.classes ≤ N) (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (B.size c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K))
    (ht₁ : Admissible ((P.levelOne f).s ^ 2))
    (D₁ : ∀ c, Hk (P.levelOne f).s (B.size c / P.n))
    (hD₁ : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c / P.n →
      Matrix.blockTrace (seminormalRep ht₁ (B.size c / P.n) (D₁ c)) Std.shape ν =
        (cycleCharacter (B.size c / P.n) ν : K)) :
    ∃ y : R, cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D)
        B.classes -
      (P.n : K) ^ (B.classes.card - 1) * cumulant ((B.divideSize P.n).value (P.levelOne f).s
        (P.levelOne f).circle (P.levelOne f).param N D₁) B.classes =
      f (skeinE P.s P.n ^ B.classes.card * y) := by
  set B₁ := B.divideSize P.n with hB₁
  have hcl₁ : B₁.classes = B.classes := rfl
  have hsize : ∀ c ∈ B.classes, B.size c = B.size c / P.n * P.n := fun c hc =>
    (Nat.div_mul_cancel (hdvd c hc)).symm
  have hpos₁ : ∀ c ∈ B.classes, 0 < B.size c / P.n := fun c hc =>
    Nat.div_pos (Nat.le_of_dvd (hpos c hc) (hdvd c hc)) h.n_pos
  have hm : ∀ c ∈ B.classes, 0 < B.size c / P.n ∧ B.size c = B.size c / P.n * P.n :=
    fun c hc => ⟨hpos₁ c hc, hsize c hc⟩
  obtain ⟨y, hy⟩ := exists_cumulant_sub_eq_pow_mul_of_forall_odd f h.injective h.e_ne_zero
    h.exists_mul_mem (P.s ^ P.n) ε h.sign_sq h.dvd_sub
    (Bundled.isMultilinearMoments_value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) hB hN)
    (cycleCoeff B.size) (shapeExponent B.size) (shapeComponent f P.s ht B.size)
    (hcl₁ ▸ Bundled.isMultilinearMoments_value (P.levelOne f).s (P.levelOne f).circle
      (P.levelOne f).param (hB.divideSize P.n) ((B.strands_divideSize_le _ _).trans hN))
    (cycleCoeff B₁.size) (shapeExponent B₁.size) (fun c ν => shapeIdem ht₁ (B₁.size c) ν.1)
    (fun c => (B.size c : ℤ) - 1) (fun c => (B₁.size c : ℤ) - 1)
    (fun c j => two_dvd_twistExponent_sub _ _) (fun c j => two_dvd_twistExponent_sub _ _)
    (f ((∏ c ∈ B.classes, ε ^ ((P.n - 1) * (B.size c / P.n)) : Rˣ) : R))
    ((P.n : K) ^ (B.classes.card - 1)) B.classes.card
    (oddTwists_infinite (prod_pos hpos)) (fun _ => odd_of_mem_oddTwists) fun t hT => by
    have hr₁ : ∀ c ∈ B.classes, (B.size c / P.n).Coprime t := fun c hc =>
      (coprime_of_mem_oddTwists hT
        ((Nat.div_dvd_of_dvd (hdvd c hc)).trans (dvd_prod_of_mem _ hc))).symm
    have hcl : (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).classes =
      B.classes := Bundled.classes_twisted hm
    have hv := hB.twisted hm hr₁ (r := fun _ => t)
    set N' := max N ((B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).strands
      B.classes) with hN'
    have hdeco := fun c (ν : YoungDiagram) (hν : ν.card = P.n) =>
      blockTrace_components_powerSum f P.s ht (fun _ => P.n) c hν
    obtain ⟨z, hz⟩ := exists_cumulant_sub_eq_of_allMarked h hk
      (k := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).k)
      (word := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).word)
      (lab := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).lab)
      (N := N') hv ((congrArg _ hcl).trans_le (le_max_right _ _)) (show
        (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).classes.Nonempty by
        rwa [hcl]) _
      fun c _ => hdeco c
    have hle : ((B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t) :
        Bundled).strands B.classes ≤ N' := le_max_right _ _
    have eq₁ : ({ B.twisted (fun c => B.size c / P.n) (fun _ => P.n) (fun _ => t) with
        size := fun _ => 1 } : Bundled) = B₁.twisted B₁.size (fun _ => 1) fun _ => t :=
      (Bundled.twisted_withSize (B := B) (m := fun c => B.size c / P.n) (g := fun _ => P.n)
        (r := fun _ => t) (fun c => B.size c / P.n) (fun _ => 1)).symm
    have hle₁ : (B₁.twisted B₁.size (fun _ => 1) fun _ => t).strands B₁.classes ≤ N' := by
      rw [← eq₁, hcl₁]
      exact (strands_one_le (R := R) (P := P) h.n_pos _).trans hle
    have hsame : ∀ B₀ B₀' : Bundled, B₀ = B₀' →
        cumulant (B₀.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N'
          fun _ => 1) B.classes =
        cumulant (B₀'.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N'
          fun _ => 1) B.classes := fun _ _ e => e ▸ rfl
    have e : f (∏ c ∈ B.classes, P.weight ^
          (((range (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).k).filter
            fun p => (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).lab p =
              c).card - 1)) *
        cumulant ((B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).value
          (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N'
          (components (cycleCoeff (K := K) fun _ => P.n) (shapeComponent f P.s ht fun _ => P.n)))
          B.classes -
      (P.n : K) ^ (B.classes.card - 1) *
        cumulant ((B₁.twisted B₁.size (fun _ => 1) fun _ => t).value (P.levelOne f).s
          (P.levelOne f).circle (P.levelOne f).param N' fun _ => 1) B₁.classes =
      f (skeinE P.s P.n ^ B.classes.card * z) := by
      rw [hcl₁, ← hsame _ _ eq₁, ← hcl]
      exact hz
    rw [prod_weight_twisted h hm (odd_of_mem_oddTwists hT) (fun _ _ => rfl) hodd] at e
    have e₁ := cumulant_twistWord_eq h hB hm hr₁ (fun _ _ => h.n_pos) (fun _ _ => mul_comm t P.n)
      hle (components (cycleCoeff (K := K) fun _ => P.n) (shapeComponent f P.s ht fun _ => P.n))
      fun c _ => hdeco c
    have e₂ := cumulant_twistWord_levelOne_eq h (hB.divideSize P.n) ht₁ hpos₁ hr₁ hle₁
    rw [cumulant_eq_of_le hB _ _ hN (le_max_left _ _)] at e₁
    rw [cumulant_eq_of_le (hB.divideSize P.n) _ _ ((B.strands_divideSize_le _ _).trans hN)
      (le_max_left _ _)] at e₂
    have e' := (congrArg₂
      (fun x y => f ((∏ c ∈ B.classes, ε ^ ((P.n - 1) * (B.size c / P.n)) : Rˣ) : R) * x -
        (P.n : K) ^ (B.classes.card - 1) * y) e₁ e₂).symm.trans e
    replace e := e'
    refine ⟨((P.v ^ (B.classes.card * (P.n * t)) : Rˣ) : R) * z, ?_⟩
    rw [mul_left_comm, map_mul, ← e, hcl₁]
    generalize f ((∏ c ∈ B.classes, ε ^ ((P.n - 1) * (B.size c / P.n)) : Rˣ) : R) = a
    generalize (P.n : K) ^ (B.classes.card - 1) = a'
    have hx : f ((P.v ^ (B.classes.card * (P.n * t)) : Rˣ) : R) *
        f ((P.v⁻¹ ^ (B.classes.card * (P.n * t)) : Rˣ) : R) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, map_one]
    generalize f ((P.v ^ (B.classes.card * (P.n * t)) : Rˣ) : R) = F at hx ⊢
    generalize f ((P.v⁻¹ ^ (B.classes.card * (P.n * t)) : Rˣ) : R) = G at hx ⊢
    rw [show ∀ x y : K, F * (a * (G * x) - a' * (G * y)) = F * G * (a * x - a' * y) from
      fun x y => by ring, hx, one_mul]
  have hsign : (∏ c ∈ B.classes, ε ^ ((P.n - 1) * (B.size c / P.n))) *
      ε ^ ∑ c ∈ B.classes, ((B.size c : ℤ) - 1) =
      ε ^ ∑ c ∈ B.classes, ((B₁.size c : ℤ) - 1) := by
    simp only [← zpow_natCast]
    rw [prod_zpow_exp, ← zpow_add]
    refine sign_zpow_eq h.sign_sq ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine dvd_sum fun c hc => ?_
    obtain ⟨d, hd⟩ : ∃ d, P.n = d + 1 := ⟨P.n - 1, by have := h.n_pos; omega⟩
    have hb : (B.size c : ℤ) = (B.size c / P.n : ℕ) * ((d : ℤ) + 1) := by
      exact_mod_cast (hd ▸ hsize c hc : B.size c = B.size c / P.n * (d + 1))
    rw [hb, show B₁.size c = B.size c / P.n from rfl, hd, Nat.add_sub_cancel]
    exact ⟨(d : ℤ) * (B.size c / (d + 1) : ℕ), by push_cast; ring⟩
  have eD := Bundled.cumulant_eq_of_blockTrace_eq (Units.map (f : R →* K) P.s) (f P.circle)
    (f P.param) ht hB hN (D := D) (D' := components (cycleCoeff (K := K) B.size)
      (shapeComponent f P.s ht B.size)) fun c hc ν hν =>
    (hD c hc ν hν).trans (blockTrace_components_powerSum f P.s ht B.size c hν).symm
  have eD₁ := Bundled.cumulant_eq_of_blockTrace_eq (P.levelOne f).s (P.levelOne f).circle
    (P.levelOne f).param ht₁ (hB.divideSize P.n) ((B.strands_divideSize_le _ _).trans hN)
    (D := D₁) (D' := components (cycleCoeff (K := K) B₁.size)
      (fun c ν => shapeIdem ht₁ (B₁.size c) ν.1)) fun c hc ν hν =>
    (hD₁ c hc ν hν).trans
      (blockTrace_components_powerSum (RingHom.id K) (P.levelOne f).s ht₁ B₁.size c hν).symm
  refine ⟨(((ε ^ ∑ c ∈ B.classes, ((B₁.size c : ℤ) - 1))⁻¹ : Rˣ) : R) * y, ?_⟩
  rw [mul_left_comm, map_mul, ← hy, eD]
  rw [show ((B.divideSize P.n).value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N
      D₁) = (B₁.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N D₁) from rfl]
  rw [show cumulant (B₁.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N D₁)
    B.classes = cumulant (B₁.value (P.levelOne f).s (P.levelOne f).circle (P.levelOne f).param N
      (components (cycleCoeff (K := K) B₁.size) fun c ν => shapeIdem ht₁ (B₁.size c) ν.1))
      B.classes from eD₁]
  rw [← map_mul f, ← Units.val_mul, hsign, mul_sub, ← mul_assoc, ← map_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, map_one, one_mul, ← mul_assoc, ← mul_assoc,
    mul_right_comm _ ((P.n : K) ^ _), ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    map_one, one_mul]

/-- **All sizes are multiples of `n`:** the bound of order two. -/
theorem exists_sq_mul_cumulant_eq {B : Bundled} (hB : B.IsValid)
    (hpos : ∀ c ∈ B.classes, 0 < B.size c) (hdvd : ∀ c ∈ B.classes, P.n ∣ B.size c)
    (hne : B.classes.Nonempty) {N : ℕ}
    (hN : B.strands B.classes ≤ N) (D : ∀ c, Hk (Units.map (f : R →* K) P.s) (B.size c))
    (hD : ∀ c ∈ B.classes, ∀ ν : YoungDiagram, ν.card = B.size c →
      Matrix.blockTrace (seminormalRep ht (B.size c) (D c)) Std.shape ν =
        (cycleCharacter (B.size c) ν : K)) :
    ∃ y : R, f (skeinE P.s P.n) ^ 2 *
        cumulant (B.value (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N D) B.classes =
      f (skeinE P.s P.n ^ B.classes.card * y) := by
  have hm : ∀ c ∈ B.classes, 0 < B.size c / P.n ∧ B.size c = B.size c / P.n * P.n :=
    fun c hc => ⟨Nat.div_pos (Nat.le_of_dvd (hpos c hc) (hdvd c hc)) h.n_pos,
      (Nat.div_mul_cancel (hdvd c hc)).symm⟩
  have hV := Bundled.isMultilinearMoments_value (Units.map (f : R →* K) P.s) (f P.circle)
    (f P.param) hB hN
  obtain ⟨y, hy⟩ := exists_cumulant_sub_eq_pow_mul_of_forall_odd f h.injective h.e_ne_zero
    h.exists_mul_mem (P.s ^ P.n) ε h.sign_sq h.dvd_sub
    hV (cycleCoeff B.size) (shapeExponent B.size) (shapeComponent f P.s ht B.size)
    hV (cycleCoeff B.size) (shapeExponent B.size) (shapeComponent f P.s ht B.size)
    (fun c => (B.size c : ℤ) - 1) (fun c => (B.size c : ℤ) - 1)
    (fun c j => two_dvd_twistExponent_sub _ _) (fun c j => two_dvd_twistExponent_sub _ _)
    (f (skeinE P.s P.n) ^ 2) 0 B.classes.card
    (oddTwists_infinite (prod_pos hpos)) (fun _ => odd_of_mem_oddTwists) fun t hT => by
    have hr : ∀ c ∈ B.classes, (B.size c / P.n).Coprime t := fun c hc =>
      (coprime_of_mem_oddTwists hT
        ((Nat.div_dvd_of_dvd (hdvd c hc)).trans (dvd_prod_of_mem _ hc))).symm
    have hcl : (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).classes =
      B.classes := Bundled.classes_twisted hm
    set N' := max N ((B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).strands
      B.classes) with hN'
    have hdeco := fun c (ν : YoungDiagram) (hν : ν.card = P.n) =>
      blockTrace_components_powerSum f P.s ht (fun _ => P.n) c hν
    obtain ⟨z, hz⟩ := exists_sq_mul_cumulant_eq_of_allMarked h hk
      (k := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).k)
      (word := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).word)
      (lab := (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).lab)
      (N := N') (hB.twisted hm hr) ((congrArg _ hcl).trans_le (le_max_right _ _))
      (show (B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).classes.Nonempty by
        rwa [hcl]) (components (cycleCoeff (K := K) fun _ => P.n)
          (shapeComponent f P.s ht fun _ => P.n)) fun c _ => hdeco c
    have e₁ := cumulant_twistWord_eq h hB hm hr (fun _ _ => h.n_pos) (fun _ _ => mul_comm t P.n)
      (le_max_right _ _ : _ ≤ N') (components (cycleCoeff (K := K) fun _ => P.n)
        (shapeComponent f P.s ht fun _ => P.n)) fun c _ => hdeco c
    rw [cumulant_eq_of_le hB _ _ hN (le_max_left _ _)] at e₁
    have e : f (skeinE P.s P.n) ^ 2 *
        cumulant ((B.twisted (fun c => B.size c / P.n) (fun _ => P.n) fun _ => t).value
          (Units.map (f : R →* K) P.s) (f P.circle) (f P.param) N'
          (components (cycleCoeff (K := K) fun _ => P.n) (shapeComponent f P.s ht fun _ => P.n)))
          B.classes = f (skeinE P.s P.n ^ B.classes.card * z) := by
      rw [← hcl]
      exact hz
    refine ⟨((P.v ^ (B.classes.card * (P.n * t)) : Rˣ) : R) * z, ?_⟩
    rw [mul_left_comm, map_mul, ← (congrArg (f (skeinE P.s P.n) ^ 2 * ·) e₁).symm.trans e,
      mul_left_comm (f (skeinE P.s P.n) ^ 2), ← mul_assoc, ← map_mul, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one, map_one, one_mul, zero_mul, sub_zero]
  rw [zero_mul, zero_mul, sub_zero] at hy
  refine ⟨(((ε ^ ∑ c ∈ B.classes, ((B.size c : ℤ) - 1))⁻¹ : Rˣ) : R) * y, ?_⟩
  rw [Bundled.cumulant_eq_of_blockTrace_eq (Units.map (f : R →* K) P.s) (f P.circle)
    (f P.param) ht hB hN (D := D) (D' := components (cycleCoeff (K := K) B.size)
      (shapeComponent f P.s ht B.size)) fun c hc ν hν =>
    (hD c hc ν hν).trans (blockTrace_components_powerSum f P.s ht B.size c hν).symm,
    mul_left_comm (skeinE P.s P.n ^ _), map_mul, ← hy, mul_comm (f (skeinE P.s P.n) ^ 2) (f _),
    ← mul_assoc, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
    one_mul]

end LMOV.Assembly

end
