import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankOne
import Canon.Other.Proofs.QuantumGroup.Cluster.QuantumSeed
import Canon.Published3.Cluster.CompatiblePair
import Canon.Published3.Cluster.WallFactorization

/-!
# The factors of a series in the quantum torus at a point

The series in the quantum torus of a pair of matrices multiply like formal power series whose
coefficients lie in a ring that contains the monomials of the torus.  Under this identification the
three factors of a series at a point are the official ones, and so are the factorisations.

## Main definitions and results

* `Published3.Links.WallFactors.IsTorus`, `Published3.Links.WallFactors.torusSeries`: the monomials
  in a ring, and the formal power series; `Published3.Links.WallFactors.exists_isTorus` and
  `Published3.Links.WallFactors.isTorus_seed` give such rings.
* `Published3.Links.WallFactors.IsTorus.isFactorizationAt_iff`: the factorisations.
* `Published3.Links.WallFactors.leftFactor_eq`, `Published3.Links.WallFactors.middleFactor_eq`,
  `Published3.Links.WallFactors.rightFactor_eq`: the factors.
* `Published3.Links.WallFactors.compatCoeff_eq`: the entries of a compatible pair.
-/

noncomputable section

open Finset Matrix Canon.QuantumSeed

namespace Published3.Links.WallFactors

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The power of the variable in the product of the monomials of degrees `a` and `b`. -/
def twist (a b : ex →₀ ℕ) : RatFunc ℚ :=
  ((qUnit ^ seriesPairing B Λ b (seriesExponent B a) : (RatFunc ℚ)ˣ) : RatFunc ℚ)

/-- The elements `w n` of a ring multiply like the monomials of the quantum torus. -/
structure IsTorus {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (w : (ex →₀ ℕ) → A) : Prop where
  /-- The monomial of degree zero is one. -/
  zero : w 0 = 1
  /-- The rule of multiplication. -/
  mul : ∀ a b, w a * w b = twist B Λ a b • w (a + b)
  /-- Monomials are not zero. -/
  ne_zero : ∀ n, w n ≠ 0

/-- The monomials of the quantum torus act on the span of all monomials by multiplication from the
left. -/
theorem exists_isTorus : ∃ w : (ex →₀ ℕ) → Module.End (RatFunc ℚ) ((ex →₀ ℕ) →₀ RatFunc ℚ),
    IsTorus B Λ w := by
  let w : (ex →₀ ℕ) → Module.End (RatFunc ℚ) ((ex →₀ ℕ) →₀ RatFunc ℚ) := fun a =>
    Finsupp.lsum (RatFunc ℚ) fun b => twist B Λ a b • Finsupp.lsingle (a + b)
  have hw : ∀ a b c, w a (Finsupp.single b c) = Finsupp.single (a + b) (twist B Λ a b * c) :=
    fun a b c => by simp [w]
  refine ⟨w, ?_, fun a b => ?_, fun n h => ?_⟩
  · refine Finsupp.lhom_ext fun c r => ?_
    rw [hw]
    simp [twist, seriesPairing_zero_right]
  · refine Finsupp.lhom_ext fun c r => ?_
    have h : twist B Λ a (b + c) * twist B Λ b c = twist B Λ a b * twist B Λ (a + b) c := by
      simp only [twist, ← Units.val_mul, ← zpow_add, seriesPairing_add, seriesExponent_add,
        seriesPairing_add_right]
      congr 2
      ring
    rw [Module.End.mul_apply, LinearMap.smul_apply, hw, hw, hw, Finsupp.smul_single, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, h, add_assoc]
  · have h1 := DFunLike.congr_fun h (Finsupp.single 0 1)
    rw [hw, mul_one, LinearMap.zero_apply, Finsupp.single_eq_zero] at h1
    exact Units.ne_zero _ h1

/-- The monomials of a quantum seed. -/
theorem isTorus_seed [DecidableEq ι] {F : Type*} [DivisionRing F] [Algebra (RatFunc ℚ) F]
    (S : Canon.QuantumSeed (qUnit : (RatFunc ℚ)ˣ) F ex) :
    IsTorus S.B S.Λ fun n => S.M (seriesExponent S.B n) where
  zero := by rw [seriesExponent_zero, S.M_zero]
  mul a b := by rw [S.M_mul, seriesExponent_add]; rfl
  ne_zero n := S.M_ne_zero _

variable {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]

/-- A series in the monomials `w n` as a formal power series. -/
def torusSeries (w : (ex →₀ ℕ) → A) (f : (ex →₀ ℕ) → RatFunc ℚ) : MvPowerSeries ex A :=
  fun n => f n • w n

omit [Fintype ι] in
/-- The coefficients of the formal power series. -/
theorem coeff_torusSeries (w : (ex →₀ ℕ) → A) (f : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    MvPowerSeries.coeff n (torusSeries w f) = f n • w n :=
  rfl

/-- The point of the official factorisation: its pairing with a degree is the opposite of the
pairing `Λ(x, B n)`. -/
def wallPoint (x : ι → ℤ) (j : ex) : ℝ :=
  -((x ᵥ* (Λ * B)) j : ℤ)

/-- For a compatible pair the point has the coordinates `-d j * x j`. -/
theorem wallPoint_eq (h : ∀ (i : ι) (j : ex), i ≠ j → (Λ * B) i j = 0) (x : ι → ℤ) (j : ex) :
    wallPoint B Λ x j = -(compatCoeff B Λ j * x j : ℤ) := by
  rw [wallPoint, vecMul, dotProduct, Finset.sum_eq_single (j : ι)
    (fun i _ hi => by rw [h i j hi, mul_zero]) fun h => absurd (Finset.mem_univ _) h, mul_comm]

/-- The pairings are opposite. -/
theorem linearCombination_wallPoint (x : ι → ℤ) (n : ex →₀ ℕ) :
    Finsupp.linearCombination ℕ (wallPoint B Λ x) n = -(seriesPairing B Λ n x : ℝ) := by
  have h : seriesPairing B Λ n x = ∑ j, (x ᵥ* (Λ * B)) j * n j := by
    rw [seriesPairing, seriesExponent, mulVec_mulVec, dotProduct_mulVec]
    rfl
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun _ => by simp]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wallPoint, nsmul_eq_mul]
  ring

/-- **The entries of a compatible pair agree.** -/
theorem compatCoeff_eq (j : ex) : compatCoeff B Λ j = Published3.QuantumSeed.compatDiagonal B Λ j :=
  rfl

variable {B Λ} {w : (ex →₀ ℕ) → A} (hw : IsTorus B Λ w)
include hw

namespace IsTorus

/-- A series is known from its formal power series. -/
theorem torusSeries_injective : Function.Injective (torusSeries w) := by
  refine fun f g h => funext fun n => ?_
  have h1 : f n • w n = g n • w n := congrFun h n
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
  exact h1.resolve_right (hw.ne_zero n)

/-- The exponents of the terms of the formal power series. -/
theorem mem_unipotentOn {f : (ex →₀ ℕ) → RatFunc ℚ} {T : Set (ex →₀ ℕ)} :
    torusSeries w f ∈ MvPowerSeries.unipotentOn T ↔ f 0 = 1 ∧ ∀ n, n ≠ 0 → f n ≠ 0 → n ∈ T := by
  refine and_congr ?_ (forall₂_congr fun n _ => ?_)
  · rw [coeff_torusSeries, ← hw.zero, ← sub_eq_zero, ← sub_eq_zero (a := f 0)]
    nth_rw 2 [← one_smul (RatFunc ℚ) (w 0)]
    rw [← sub_smul, smul_eq_zero, or_iff_left (hw.ne_zero 0)]
  · rw [coeff_torusSeries, smul_eq_zero, or_iff_left (hw.ne_zero n)]
    exact not_imp_comm

/-- The product of series in the quantum torus is the product of formal power series. -/
theorem torusSeries_seriesMul (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    torusSeries w (seriesMul B Λ f g) = torusSeries w f * torusSeries w g := by
  classical
  refine MvPowerSeries.ext fun n => ?_
  rw [MvPowerSeries.coeff_mul, coeff_torusSeries, seriesMul, Finset.sum_smul]
  refine Finset.sum_congr (by congr) fun p hp => ?_
  rw [coeff_torusSeries, coeff_torusSeries, smul_mul_smul_comm, hw.mul,
    mem_antidiagonal.1 hp, smul_smul, mul_comm (f p.1 * g p.2), ← mul_assoc]
  rfl

/-- **Factorisations agree.**  A factorisation at the point `x` is an official factorisation at the
point `wallPoint B Λ x`. -/
theorem isFactorizationAt_iff (x : ι → ℤ) (g a b c : (ex →₀ ℕ) → RatFunc ℚ) :
    IsFactorizationAt B Λ x g a b c ↔ Cluster.IsWallFactorization (wallPoint B Λ x)
      (torusSeries w g) (torusSeries w a) (torusSeries w b) (torusSeries w c) := by
  have hpos : ∀ n, n ∈ {n : ex →₀ ℕ | 0 < Finsupp.linearCombination ℕ (wallPoint B Λ x) n} ↔
      seriesPairing B Λ n x < 0 := fun n => by
    rw [Set.mem_ofPred_eq, linearCombination_wallPoint, neg_pos, Int.cast_lt_zero]
  have hzero : ∀ n, n ∈ {n : ex →₀ ℕ | Finsupp.linearCombination ℕ (wallPoint B Λ x) n = 0} ↔
      seriesPairing B Λ n x = 0 := fun n => by
    rw [Set.mem_ofPred_eq, linearCombination_wallPoint, neg_eq_zero, Int.cast_eq_zero]
  have hneg : ∀ n, n ∈ {n : ex →₀ ℕ | Finsupp.linearCombination ℕ (wallPoint B Λ x) n < 0} ↔
      0 < seriesPairing B Λ n x := fun n => by
    rw [Set.mem_ofPred_eq, linearCombination_wallPoint, neg_lt_zero, Int.cast_pos]
  have hmul : torusSeries w g = torusSeries w a * torusSeries w b * torusSeries w c ↔
      g = seriesMul B Λ (seriesMul B Λ a b) c := by
    rw [← hw.torusSeries_seriesMul, ← hw.torusSeries_seriesMul, hw.torusSeries_injective.eq_iff]
  constructor
  · intro h
    exact ⟨hw.mem_unipotentOn.2 ⟨h.left_zero, fun n hn h' => (hpos n).2 (h.left_neg n hn h')⟩,
      hw.mem_unipotentOn.2 ⟨h.middle_zero, fun n hn h' => (hzero n).2 (h.middle_eq n hn h')⟩,
      hw.mem_unipotentOn.2 ⟨h.right_zero, fun n hn h' => (hneg n).2 (h.right_pos n hn h')⟩,
      hmul.2 h.eq_mul⟩
  · intro h
    have h1 := hw.mem_unipotentOn.1 h.pos
    have h2 := hw.mem_unipotentOn.1 h.zero
    have h3 := hw.mem_unipotentOn.1 h.neg
    exact ⟨h1.1, h2.1, h3.1, fun n hn h' => (hpos n).1 (h1.2 n hn h'),
      fun n hn h' => (hzero n).1 (h2.2 n hn h'), fun n hn h' => (hneg n).1 (h3.2 n hn h'),
      hmul.1 h.eq_mul⟩

variable (x : ι → ℤ) {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1)

include hg in
/-- The formal power series of a series with constant term one has constant coefficient one. -/
theorem constantCoeff_eq : MvPowerSeries.constantCoeff (torusSeries w g) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_torusSeries, hg, one_smul, hw.zero]

/-- The three factors at a point are the official ones. -/
theorem factors_eq :
    torusSeries w (leftFactor B Λ x g) =
        Cluster.positiveFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) ∧
      torusSeries w (middleFactor B Λ x g) =
        Cluster.wallFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) ∧
      torusSeries w (rightFactor B Λ x g) =
        Cluster.negativeFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) :=
  ((hw.isFactorizationAt_iff x _ _ _ _).1 (isFactorizationAt_factors B Λ x hg)).unique
    (Cluster.exists_isWallFactorization (wallPoint B Λ x) (hw.constantCoeff_eq hg)).choose_spec

end IsTorus

variable (x : ι → ℤ) {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1)

/-- **The left factor is the positive factor.** -/
theorem leftFactor_eq : torusSeries w (leftFactor B Λ x g) =
    Cluster.positiveFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) :=
  (hw.factors_eq x hg).1

/-- **The middle factor is the factor of the wall.** -/
theorem middleFactor_eq : torusSeries w (middleFactor B Λ x g) =
    Cluster.wallFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) :=
  (hw.factors_eq x hg).2.1

/-- **The right factor is the negative factor.** -/
theorem rightFactor_eq : torusSeries w (rightFactor B Λ x g) =
    Cluster.negativeFactor (wallPoint B Λ x) (torusSeries w g) (hw.constantCoeff_eq hg) :=
  (hw.factors_eq x hg).2.2

end Published3.Links.WallFactors

end
