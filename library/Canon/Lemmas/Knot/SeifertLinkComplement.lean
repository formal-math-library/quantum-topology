/-
The complement of the Seifert link `S(p, q | ∅)` as the interior of a Seifert manifold.
-/
import Canon.Knot.SeifertLink
import Canon.Lemmas.Knot.ConjPow
import Canon.Manifold3.SeifertManifold
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.HoledAnnulus
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# The complement of `S(p, q | ∅)`

For coprime non-zero `p`, `q` with `p m - l q = 1` a point of the three-sphere off the two circles
`z₁ = 0`, `z₂ = 0` has the directions `A`, `B` of its coordinates, and `(W, T) = (A ^ p B ^ (-q),
A ^ l B ^ (-m))` are coordinates of the torus with inverse `A = W ^ m T ^ (-q)`,
`B = W ^ l T ^ (-p)`. With a radius that is affine in `|z₁|` they identify a shell of the sphere
with an annulus times the circle. The link `S(g p, g q | ∅)` lies over the centres of the `g`
evenly spaced holes, and the rest of the sphere consists of two solid tori with the slopes `m/q`
and `-l/p`. Opening the punctures to holes gives the homeomorphism.

* `Knot.SeifertComplement.exists_isSeifertManifold_homeomorph`: the complement of `S(p, q | ∅)`
  is the interior of `M(0, gcd(p, q); m/q', -l/p')`.
-/

open Set Metric Topology
open Manifold3 (holedAnnulus holeCentre boundaryCircle boundaryTorus slopeCurve IsSeifertManifold)
open Manifold3.AnnulusOuterFilling (dir Ann)

noncomputable section

namespace Knot.SeifertComplement

open OpenBook

/-- The three-sphere as the unit sphere of four-space. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A point of the sphere is determined by its two complex coordinates. -/
theorem sphere_ext {x y : S3} (h1 : z₁ x.1 = z₁ y.1) (h2 : z₂ x.1 = z₂ y.1) : x = y :=
  Subtype.ext (by rw [← pt_z₁_z₂ x.1, h1, h2, pt_z₁_z₂])

/-- The modulus of the second coordinate in terms of the first. -/
theorem norm_z₂_eq (x : S3) : ‖z₂ x.1‖ = √(1 - ‖z₁ x.1‖ ^ 2) := by
  have h := sq_add_sq_of_mem_sphere x
  rw [show 1 - ‖z₁ x.1‖ ^ 2 = ‖z₂ x.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

/-- The modulus of the first coordinate in terms of the second. -/
theorem norm_z₁_eq (x : S3) : ‖z₁ x.1‖ = √(1 - ‖z₂ x.1‖ ^ 2) := by
  have h := sq_add_sq_of_mem_sphere x
  rw [show 1 - ‖z₂ x.1‖ ^ 2 = ‖z₁ x.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

/-- The sum of squares of a number of modulus at most one and the cofactor on the sphere. -/
theorem sq_add_sq_cofactor {u : ℂ} (hu : ‖u‖ ≤ 1) (B : Circle) :
    ‖u‖ ^ 2 + ‖((√(1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (B : ℂ)‖ ^ 2 = 1 := by
  have h : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  ring

/-- The point with first coordinate `u` whose second coordinate has direction `B`. -/
def pairFst (u : ℂ) (hu : ‖u‖ ≤ 1) (B : Circle) : S3 :=
  ⟨pt u (((√(1 - ‖u‖ ^ 2) : ℝ) : ℂ) * (B : ℂ)), pt_mem_sphere (sq_add_sq_cofactor hu B)⟩

/-- The point with second coordinate `v` whose first coordinate has direction `A`. -/
def pairSnd (A : Circle) (v : ℂ) (hv : ‖v‖ ≤ 1) : S3 :=
  ⟨pt (((√(1 - ‖v‖ ^ 2) : ℝ) : ℂ) * (A : ℂ)) v,
    pt_mem_sphere (by rw [add_comm]; exact sq_add_sq_cofactor hv A)⟩

/-- The conjugate power of a multiple of a point of the circle. -/
theorem conjPow_real_mul (r : ℝ) (A : Circle) (n : ℤ) :
    conjPow ((r : ℂ) * (A : ℂ)) n = ((r ^ n.natAbs : ℝ) : ℂ) * ((A ^ n : Circle) : ℂ) := by
  unfold conjPow
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [mul_pow]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [map_mul, Complex.conj_ofReal, neg_neg, Int.toNat_natCast, mul_pow, zpow_neg, zpow_natCast,
      ← inv_pow, Circle.coe_pow, Circle.coe_inv_eq_conj, Int.natAbs_neg, Int.natAbs_natCast,
      Complex.ofReal_pow]

/-- The conjugate power of a point of the circle is its power. -/
theorem conjPow_coe (A : Circle) (n : ℤ) : conjPow (A : ℂ) n = ((A ^ n : Circle) : ℂ) := by
  have h := conjPow_real_mul 1 A n
  simpa using h

/-- Changes of coordinates of a commutative group by integer matrices. -/
theorem zpow_comb {G : Type*} [CommGroup G] (a b : G) (i j i' j' k k' : ℤ) :
    (a ^ i * b ^ j) ^ k * (a ^ i' * b ^ j') ^ k' =
      a ^ (i * k + i' * k') * b ^ (j * k + j' * k') := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, zpow_add, zpow_add,
    mul_mul_mul_comm]

/-- For an exponent `±1` the conjugate power is an involution preserving the modulus. -/
theorem conjPow_unit {e : ℤ} (he : e = 1 ∨ e = -1) :
    Continuous (fun z => conjPow z e) ∧
      ∀ z : ℂ, ‖conjPow z e‖ = ‖z‖ ∧ conjPow (conjPow z e) e = z := by
  rcases he with rfl | rfl
  · exact ⟨by simpa [conjPow] using continuous_id', fun z => by simp [conjPow]⟩
  · exact ⟨by simpa [conjPow] using Complex.continuous_conj, fun z => by simp [conjPow]⟩

/-- Minus the sign of a non-zero integer is `±1`. -/
theorem neg_sign_cases {a : ℤ} (ha : a ≠ 0) : -a.sign = 1 ∨ -a.sign = -1 := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact Or.inl (by rw [Int.sign_eq_neg_one_of_neg h, neg_neg])
  · exact Or.inr (by rw [Int.sign_eq_one_of_pos h])

/-- A quotient of coprime integers in lowest terms. -/
theorem num_den_div {a b : ℤ} (hb : b ≠ 0) (h : IsCoprime a b) :
    ((a : ℚ) / (b : ℚ)).num = b.sign * a ∧ ((((a : ℚ) / (b : ℚ)).den : ℕ) : ℤ) = b.sign * b := by
  have hc : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.1 h
  rcases lt_or_gt_of_ne hb with hb' | hb'
  · have e : (a : ℚ) / (b : ℚ) = ((-a : ℤ) : ℚ) / ((-b : ℤ) : ℚ) := by
      push_cast
      rw [neg_div_neg_eq]
    rw [e, Rat.num_div_eq_of_coprime (by omega) (by simpa using hc),
      Rat.den_div_eq_of_coprime (by omega) (by simpa using hc), Int.sign_eq_neg_one_of_neg hb']
    constructor <;> ring
  · rw [Rat.num_div_eq_of_coprime hb' hc, Rat.den_div_eq_of_coprime hb' hc,
      Int.sign_eq_one_of_pos hb', one_mul, one_mul]
    exact ⟨rfl, rfl⟩

/-- The data of the link `S(g p, g q | ∅)`: the coprime `p`, `q` with `p m - l q = 1` and the
modulus `s` of `z₁` on the link. -/
structure Data where
  /-- The number of components. -/
  g : ℕ
  /-- The reduced exponent of `z₁`. -/
  p : ℤ
  /-- The reduced exponent of `z₂`. -/
  q : ℤ
  /-- The coefficient of the torus coordinates paired with `p`. -/
  m : ℤ
  /-- The coefficient of the torus coordinates paired with `q`. -/
  l : ℤ
  /-- The modulus of `z₁` on the link. -/
  s : ℝ
  /-- There is at least one component. -/
  hg : 0 < g
  /-- The exponent of `z₁` is not zero. -/
  hp : p ≠ 0
  /-- The exponent of `z₂` is not zero. -/
  hq : q ≠ 0
  /-- The coefficients form a unimodular matrix. -/
  det : p * m - l * q = 1
  /-- The modulus of `z₁` on the link is positive. -/
  s_pos : 0 < s
  /-- The modulus of `z₁` on the link is less than one. -/
  s_lt : s < 1
  /-- The moduli of the two coordinates on the link balance the exponents. -/
  s_eq : s ^ p.natAbs = √(1 - s ^ 2) ^ q.natAbs

namespace Data

variable (d : Data)

/-- The modulus of the centres of the holes. -/
def mid₀ : ℝ := √(1 / 2 + (1 / (4 * (d.g : ℝ))) ^ 2)

/-- The centres of the holes lie between the radii `1/2` and `3/4`. -/
theorem mid₀_bounds : 1 / 2 ≤ d.mid₀ ∧ d.mid₀ ≤ 3 / 4 := by
  have h := Manifold3.norm_holeCentre_bounds d.g ⟨0, d.hg⟩
  rw [Manifold3.norm_holeCentre] at h
  have : (0 : ℝ) ≤ 1 / (4 * (d.g : ℝ)) := by positivity
  exact ⟨by unfold mid₀; linarith, h.2⟩

/-- The rate of change of `|z₁|` with the radius. -/
def rate : ℝ := min d.s (1 - d.s) / 4

/-- The rate is positive. -/
theorem rate_pos : 0 < d.rate := by
  have := d.s_pos
  have := d.s_lt
  unfold rate
  have : 0 < min d.s (1 - d.s) := lt_min (by linarith) (by linarith)
  positivity

/-- The modulus of `z₁` over the radius `ρ`. -/
def height (ρ : ℝ) : ℝ := d.s + d.rate * (ρ - d.mid₀)

/-- The height is continuous. -/
theorem continuous_height : Continuous d.height := by unfold height; fun_prop

/-- The height is strictly monotone. -/
theorem height_le_iff {ρ ρ' : ℝ} : d.height ρ ≤ d.height ρ' ↔ ρ ≤ ρ' := by
  unfold height
  rw [add_le_add_iff_left, mul_le_mul_iff_of_pos_left d.rate_pos, sub_le_sub_iff_right]

/-- The height is injective. -/
theorem height_inj {ρ ρ' : ℝ} : d.height ρ = d.height ρ' ↔ ρ = ρ' :=
  ⟨fun h => le_antisymm (d.height_le_iff.1 h.le) (d.height_le_iff.1 h.ge), congrArg _⟩

/-- The height is a modulus strictly between zero and one. -/
theorem height_mem {ρ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) : 0 < d.height ρ ∧ d.height ρ < 1 := by
  obtain ⟨hm1, hm2⟩ := d.mid₀_bounds
  have hs := d.s_pos
  have ht := d.s_lt
  have hk := d.rate_pos
  have hks : 4 * d.rate ≤ d.s := by unfold rate; linarith [min_le_left d.s (1 - d.s)]
  have hkt : 4 * d.rate ≤ 1 - d.s := by unfold rate; linarith [min_le_right d.s (1 - d.s)]
  unfold height
  constructor <;> nlinarith

/-- The lower end of the shell. -/
def low : ℝ := d.height (1 / 4)

/-- The upper end of the shell. -/
def high : ℝ := d.height 2

/-- The ends of the shell are moduli strictly between zero and one, in order. -/
theorem low_high : 0 < d.low ∧ d.low < d.high ∧ d.high < 1 :=
  ⟨(d.height_mem (by norm_num) (by norm_num)).1,
    lt_of_not_ge fun h => by have := d.height_le_iff.1 h; norm_num at this,
    (d.height_mem (by norm_num) le_rfl).2⟩

/-- The radius of the points with `|z₁| = a`. -/
def radiusAt (a : ℝ) : ℝ := d.mid₀ + (a - d.s) / d.rate

/-- The radius is inverse to the height. -/
theorem height_radiusAt (a : ℝ) : d.height (d.radiusAt a) = a := by
  have := d.rate_pos.ne'
  unfold height radiusAt
  field_simp
  ring

/-- The height is inverse to the radius. -/
theorem radiusAt_height (ρ : ℝ) : d.radiusAt (d.height ρ) = ρ :=
  d.height_inj.1 (d.height_radiusAt _)

/-- The direction of `z₁` over `(z, T)`. -/
def fstDir (y : Ann × Circle) : Circle := dir y.1 ^ d.m * y.2 ^ (-d.q)

/-- The direction of `z₂` over `(z, T)`. -/
def sndDir (y : Ann × Circle) : Circle := dir y.1 ^ d.l * y.2 ^ (-d.p)

/-- The modulus of the first coordinate of a point of the shell. -/
theorem norm_height_mul (y : Ann × Circle) :
    ‖((d.height ‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (d.fstDir y : ℂ)‖ = d.height ‖(y.1 : ℂ)‖ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg
      (d.height_mem (norm_nonneg _) (Manifold3.AnnulusOuterFilling.norm_le _)).1.le]

/-- The parametrisation of the shell by the annulus times the circle. -/
def shell (y : Ann × Circle) : S3 :=
  pairFst (((d.height ‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (d.fstDir y : ℂ))
    (by rw [norm_height_mul]
        exact (d.height_mem (norm_nonneg _) (Manifold3.AnnulusOuterFilling.norm_le _)).2.le)
    (d.sndDir y)

/-- The first coordinate over the shell. -/
theorem z₁_shell (y : Ann × Circle) :
    z₁ (d.shell y).1 = ((d.height ‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (d.fstDir y : ℂ) := z₁_pt _ _

/-- The second coordinate over the shell. -/
theorem z₂_shell (y : Ann × Circle) :
    z₂ (d.shell y).1 = ((√(1 - d.height ‖(y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (d.sndDir y : ℂ) := by
  rw [shell, pairFst, z₂_pt, norm_height_mul]

/-- The modulus of the first coordinate over the shell is the height. -/
theorem norm_z₁_shell (y : Ann × Circle) : ‖z₁ (d.shell y).1‖ = d.height ‖(y.1 : ℂ)‖ := by
  rw [z₁_shell, norm_height_mul]

/-- The directions depend continuously on the point of the annulus times the circle. -/
theorem continuous_dirs : Continuous d.fstDir ∧ Continuous d.sndDir := by
  have hW : Continuous fun y : Ann × Circle => dir (y.1 : ℂ) :=
    Manifold3.AnnulusOuterFilling.continuous_dir_comp (continuous_subtype_val.comp continuous_fst)
      fun y => Manifold3.AnnulusOuterFilling.ne_zero y.1
  exact ⟨(hW.zpow _).mul (continuous_snd.zpow _), (hW.zpow _).mul (continuous_snd.zpow _)⟩

/-- The parametrisation of the shell is continuous. -/
theorem continuous_shell : Continuous d.shell := by
  have hσ : Continuous fun y : Ann × Circle => d.height ‖(y.1 : ℂ)‖ :=
    d.continuous_height.comp (continuous_subtype_val.comp continuous_fst).norm
  have hu : Continuous fun y : Ann × Circle =>
      ((d.height ‖(y.1 : ℂ)‖ : ℝ) : ℂ) * (d.fstDir y : ℂ) :=
    (Complex.continuous_ofReal.comp hσ).mul (continuous_subtype_val.comp d.continuous_dirs.1)
  refine Continuous.subtype_mk (continuous_pt.comp (hu.prodMk ?_)) _
  exact (Complex.continuous_ofReal.comp
    (continuous_const.sub (hu.norm.pow 2)).sqrt).mul
    (continuous_subtype_val.comp d.continuous_dirs.2)

/-- The shell `low ≤ |z₁| ≤ high`. -/
def shellSet : Set S3 := {x | d.low ≤ ‖z₁ x.1‖ ∧ ‖z₁ x.1‖ ≤ d.high}

/-- The parametrisation lands in the shell. -/
theorem shell_mem (y : Ann × Circle) : d.shell y ∈ d.shellSet := by
  constructor <;> rw [norm_z₁_shell]
  · exact d.height_le_iff.2 (Manifold3.AnnulusOuterFilling.le_norm _)
  · exact d.height_le_iff.2 (Manifold3.AnnulusOuterFilling.norm_le _)

/-- The radius of a point of the shell lies between `1/4` and `2`. -/
theorem radiusAt_mem (x : d.shellSet) :
    1 / 4 ≤ d.radiusAt ‖z₁ x.1.1‖ ∧ d.radiusAt ‖z₁ x.1.1‖ ≤ 2 :=
  ⟨d.height_le_iff.1 (by rw [height_radiusAt]; exact x.2.1),
    d.height_le_iff.1 (by rw [height_radiusAt]; exact x.2.2)⟩

/-- The coordinates `(z, T)` of a point of the shell. -/
def coord (x : d.shellSet) : Ann × Circle :=
  (⟨((d.radiusAt ‖z₁ x.1.1‖ : ℝ) : ℂ) *
      ((dir (z₁ x.1.1) ^ d.p * dir (z₂ x.1.1) ^ (-d.q) : Circle) : ℂ), by
      obtain ⟨h1, h2⟩ := d.radiusAt_mem x
      have hn : ∀ w : Circle, ‖((d.radiusAt ‖z₁ x.1.1‖ : ℝ) : ℂ) * (w : ℂ)‖ =
          d.radiusAt ‖z₁ x.1.1‖ := fun w => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      refine ⟨mem_closedBall_zero_iff.2 (by rw [hn]; exact h2), ?_⟩
      rw [mem_ball_zero_iff, hn, not_lt]
      exact h1⟩,
    dir (z₁ x.1.1) ^ d.l * dir (z₂ x.1.1) ^ (-d.m))

/-- The directions of the coordinates of a point of the shell. -/
theorem dir_shell (y : Ann × Circle) :
    dir (z₁ (d.shell y).1) = d.fstDir y ∧ dir (z₂ (d.shell y).1) = d.sndDir y := by
  obtain ⟨h0, h1⟩ := d.height_mem (norm_nonneg (y.1 : ℂ))
    (Manifold3.AnnulusOuterFilling.norm_le y.1)
  rw [z₁_shell, z₂_shell]
  exact ⟨Manifold3.AnnulusOuterFilling.dir_mul_coe h0 _,
    Manifold3.AnnulusOuterFilling.dir_mul_coe (Real.sqrt_pos.2 (by nlinarith)) _⟩

/-- The coordinates are inverse to the parametrisation. -/
theorem coord_shell (y : Ann × Circle) : d.coord ⟨d.shell y, d.shell_mem y⟩ = y := by
  obtain ⟨hA, hB⟩ := d.dir_shell y
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((d.radiusAt ‖z₁ (d.shell y).1‖ : ℝ) : ℂ) *
      ((dir (z₁ (d.shell y).1) ^ d.p * dir (z₂ (d.shell y).1) ^ (-d.q) : Circle) : ℂ) = _
    rw [hA, hB, norm_z₁_shell, radiusAt_height, fstDir, sndDir, zpow_comb,
      show d.m * d.p + d.l * -d.q = 1 by linear_combination d.det,
      show -d.q * d.p + -d.p * -d.q = 0 by ring, zpow_one, zpow_zero, mul_one]
    exact Manifold3.AnnulusOuterFilling.norm_mul_coe_dir (Manifold3.AnnulusOuterFilling.ne_zero y.1)
  · show dir (z₁ (d.shell y).1) ^ d.l * dir (z₂ (d.shell y).1) ^ (-d.m) = _
    rw [hA, hB, fstDir, sndDir, zpow_comb, show d.m * d.l + d.l * -d.m = 0 by ring,
      show -d.q * d.l + -d.p * -d.m = 1 by linear_combination d.det, zpow_one, zpow_zero, one_mul]

/-- The parametrisation is inverse to the coordinates. -/
theorem shell_coord (x : d.shellSet) : d.shell (d.coord x) = x.1 := by
  obtain ⟨h1, h2⟩ := d.radiusAt_mem x
  obtain ⟨hl, -, hh⟩ := d.low_high
  have hu : (0 : ℝ) < ‖z₁ x.1.1‖ := hl.trans_le x.2.1
  have hv : z₂ x.1.1 ≠ 0 := fun h => by
    have := sq_add_sq_of_mem_sphere x.1
    rw [h, norm_zero] at this
    nlinarith [x.2.2]
  have hW : dir ((d.coord x).1 : ℂ) = dir (z₁ x.1.1) ^ d.p * dir (z₂ x.1.1) ^ (-d.q) :=
    Manifold3.AnnulusOuterFilling.dir_mul_coe (by linarith) _
  have hn : ‖((d.coord x).1 : ℂ)‖ = d.radiusAt ‖z₁ x.1.1‖ := by
    show ‖((d.radiusAt ‖z₁ x.1.1‖ : ℝ) : ℂ) * _‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hA : d.fstDir (d.coord x) = dir (z₁ x.1.1) := by
    rw [fstDir, hW]
    show _ * (dir (z₁ x.1.1) ^ d.l * dir (z₂ x.1.1) ^ (-d.m)) ^ (-d.q) = _
    rw [zpow_comb, show d.p * d.m + d.l * -d.q = 1 by linear_combination d.det,
      show -d.q * d.m + -d.m * -d.q = 0 by ring, zpow_one, zpow_zero, mul_one]
  have hB : d.sndDir (d.coord x) = dir (z₂ x.1.1) := by
    rw [sndDir, hW]
    show _ * (dir (z₁ x.1.1) ^ d.l * dir (z₂ x.1.1) ^ (-d.m)) ^ (-d.p) = _
    rw [zpow_comb, show d.p * d.l + d.l * -d.p = 0 by ring,
      show -d.q * d.l + -d.m * -d.p = 1 by linear_combination d.det, zpow_one, zpow_zero, one_mul]
  refine sphere_ext ?_ ?_
  · rw [z₁_shell, hn, height_radiusAt, hA,
      Manifold3.AnnulusOuterFilling.norm_mul_coe_dir (norm_pos_iff.1 hu)]
  · rw [z₂_shell, hn, height_radiusAt, hB, ← norm_z₂_eq,
      Manifold3.AnnulusOuterFilling.norm_mul_coe_dir hv]

/-- The shell is the annulus times the circle. -/
def shellHomeomorph : Ann × Circle ≃ₜ d.shellSet :=
  Continuous.homeoOfEquivCompactToT2
    (f := ⟨fun y => ⟨d.shell y, d.shell_mem y⟩, d.coord, d.coord_shell,
      fun x => Subtype.ext (d.shell_coord x)⟩)
    (d.continuous_shell.subtype_mk _)

/-- The parametrisation of the shell is injective. -/
theorem shell_injective : Function.Injective d.shell := fun y y' h => by
  rw [← d.coord_shell y, ← d.coord_shell y']
  simp only [h]

open Classical in
/-- The plane coordinate of a point of the shell, and `0` off the shell. -/
def planeCoord (x : S3) : ℂ :=
  if hx : x ∈ d.shellSet then ((d.coord ⟨x, hx⟩).1 : ℂ) else 0

open Classical in
/-- The fibre coordinate of a point of the shell, and `1` off the shell. -/
def fibreCoord (x : S3) : Circle :=
  if hx : x ∈ d.shellSet then (d.coord ⟨x, hx⟩).2 else 1

/-- The plane coordinate over the shell. -/
theorem planeCoord_shell (y : Ann × Circle) : d.planeCoord (d.shell y) = y.1 := by
  rw [planeCoord, dif_pos (d.shell_mem y), coord_shell]

/-- The fibre coordinate over the shell. -/
theorem fibreCoord_shell (y : Ann × Circle) : d.fibreCoord (d.shell y) = y.2 := by
  rw [fibreCoord, dif_pos (d.shell_mem y), coord_shell]

/-- Every point of the shell has coordinates. -/
theorem exists_shell_eq {x : S3} (hx : x ∈ d.shellSet) : ∃ y, d.shell y = x :=
  ⟨_, d.shell_coord ⟨x, hx⟩⟩

/-- The link `S(g p, g q | ∅)`. -/
def link : Set S3 := seifertLink ((d.g : ℤ) * d.p) ((d.g : ℤ) * d.q) ∅

/-- Membership in the link. -/
theorem mem_link {x : S3} :
    x ∈ d.link ↔ conjPow (z₁ x.1) (d.g * d.p) = conjPow (z₂ x.1) (d.g * d.q) := by
  have e1 : (⟨x.1 0, x.1 1⟩ : ℂ) = z₁ x.1 := Complex.ext (z₁_re _).symm (z₁_im _).symm
  have e2 : (⟨x.1 2, x.1 3⟩ : ℂ) = z₂ x.1 := Complex.ext (z₂_re _).symm (z₂_im _).symm
  simp only [link, seifertLink_eq_conjPow, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_and, or_false,
    e1, e2]

/-- Only the modulus `s` solves the equation of the link. -/
theorem eq_s_of_pow_eq {a : ℝ} (h0 : 0 ≤ a)
    (h : a ^ d.p.natAbs = √(1 - a ^ 2) ^ d.q.natAbs) : a = d.s := by
  have hp : d.p.natAbs ≠ 0 := Int.natAbs_ne_zero.2 d.hp
  rcases lt_trichotomy a d.s with hlt | heq | hgt
  · have h2 := pow_lt_pow_left₀ hlt h0 hp
    have h3 : √(1 - d.s ^ 2) ^ d.q.natAbs ≤ √(1 - a ^ 2) ^ d.q.natAbs :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith)) _
    linarith [d.s_eq]
  · exact heq
  · have h2 := pow_lt_pow_left₀ hgt d.s_pos.le hp
    have h3 : √(1 - a ^ 2) ^ d.q.natAbs ≤ √(1 - d.s ^ 2) ^ d.q.natAbs :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith [d.s_pos])) _
    linarith [d.s_eq]

/-- On the link the first coordinate has modulus `s`. -/
theorem norm_z₁_of_mem_link {x : S3} (hx : x ∈ d.link) : ‖z₁ x.1‖ = d.s := by
  have hnorm : ∀ (z : ℂ) (n : ℤ), ‖conjPow z n‖ = ‖z‖ ^ n.natAbs := fun z n => by
    obtain rfl | hz := eq_or_ne z 0
    · have h := conjPow_real_mul 0 1 n
      simp only [Complex.ofReal_zero, zero_mul] at h
      rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_zero, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · rw [← Manifold3.AnnulusOuterFilling.norm_mul_coe_dir hz, conjPow_real_mul, norm_mul,
        norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (norm_nonneg _)]
  have h := congrArg norm (d.mem_link.1 hx)
  rw [hnorm, hnorm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_comm d.g, pow_mul,
    mul_comm d.g, pow_mul] at h
  refine d.eq_s_of_pow_eq (norm_nonneg _) ?_
  rw [← norm_z₂_eq]
  exact (pow_left_inj₀ (by positivity) (by positivity) d.hg.ne').1 h

/-- A point of the shell is on the link exactly over the centres of the holes. -/
theorem shell_mem_link_iff (y : Ann × Circle) :
    d.shell y ∈ d.link ↔ ∃ j : Fin d.g, (y.1 : ℂ) = holeCentre d.g j := by
  have : NeZero d.g := ⟨d.hg.ne'⟩
  have hy := Manifold3.AnnulusOuterFilling.ne_zero y.1
  have hcomb : dir (y.1 : ℂ) ^ (d.g : ℤ) =
      d.fstDir y ^ ((d.g : ℤ) * d.p) * d.sndDir y ^ (-((d.g : ℤ) * d.q)) := by
    rw [fstDir, sndDir, zpow_comb,
      show -d.q * (↑d.g * d.p) + -d.p * -(↑d.g * d.q) = 0 by ring, zpow_zero, mul_one]
    congr 1
    linear_combination -(d.g : ℤ) * d.det
  have hexp : ∀ i : ℕ, ((Circle.exp (2 * Real.pi * i / d.g) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / d.g) ^ i := fun i => by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  constructor
  · intro hx
    have hs : d.height ‖(y.1 : ℂ)‖ = d.s := by
      rw [← norm_z₁_shell]
      exact d.norm_z₁_of_mem_link hx
    have hρ : ‖(y.1 : ℂ)‖ = d.mid₀ := d.height_inj.1 (hs.trans (by simp [height]))
    have h := d.mem_link.1 hx
    rw [z₁_shell, z₂_shell, hs, conjPow_real_mul, conjPow_real_mul, Int.natAbs_mul,
      Int.natAbs_mul, Int.natAbs_natCast, mul_comm d.g, pow_mul, mul_comm d.g, pow_mul,
      ← d.s_eq] at h
    have hA := Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (pow_ne_zero _ (pow_ne_zero _ d.s_pos.ne'))) h)
    have hW : (dir (y.1 : ℂ) : ℂ) ^ d.g = 1 := by
      rw [← Circle.coe_pow, ← zpow_natCast, hcomb, hA, zpow_neg, mul_inv_cancel, Circle.coe_one]
    obtain ⟨i, hi, he⟩ :=
      (Complex.isPrimitiveRoot_exp d.g d.hg.ne').eq_pow_of_pow_eq_one hW
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [← Manifold3.AnnulusOuterFilling.norm_mul_coe_dir hy, hρ, ← he, ← hexp]
    rfl
  · rintro ⟨j, hj⟩
    have hmid : 0 < d.mid₀ := lt_of_lt_of_le (by norm_num) d.mid₀_bounds.1
    have hρ : ‖(y.1 : ℂ)‖ = d.mid₀ := by rw [hj, Manifold3.norm_holeCentre]; rfl
    have hdir : dir (y.1 : ℂ) = Circle.exp (2 * Real.pi * j / d.g) := by
      rw [hj]
      exact Manifold3.AnnulusOuterFilling.dir_mul_coe hmid _
    have hone : dir (y.1 : ℂ) ^ (d.g : ℤ) = 1 := by
      apply Circle.ext
      rw [zpow_natCast, Circle.coe_pow, hdir, hexp, ← pow_mul, mul_comm (j : ℕ) d.g, pow_mul,
        (Complex.isPrimitiveRoot_exp d.g d.hg.ne').pow_eq_one, one_pow, Circle.coe_one]
    have hA : d.fstDir y ^ ((d.g : ℤ) * d.p) = d.sndDir y ^ ((d.g : ℤ) * d.q) := by
      rw [← mul_inv_eq_one, ← zpow_neg, ← hcomb, hone]
    have hh : d.height ‖(y.1 : ℂ)‖ = d.s := by rw [hρ]; simp [height]
    rw [mem_link, z₁_shell, z₂_shell, conjPow_real_mul, conjPow_real_mul, hA, hh]
    congr 2
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_comm d.g, pow_mul,
      mul_comm d.g, pow_mul, d.s_eq]

/-- The link lies in the shell. -/
theorem mem_shellSet_of_mem_link {x : S3} (hx : x ∈ d.link) : x ∈ d.shellSet := by
  have hm := d.mid₀_bounds
  have hs : d.height d.mid₀ = d.s := by simp [height]
  unfold shellSet
  rw [mem_ofPred_eq, d.norm_z₁_of_mem_link hx, ← hs]
  exact ⟨d.height_le_iff.2 (by linarith), d.height_le_iff.2 (by linarith)⟩

/-- The points that have their plane coordinate in `P` where it is defined. -/
def overSet (P : Set ℂ) : Set S3 := {x | x ∈ d.shellSet → d.planeCoord x ∈ P}

open Classical in
/-- The map of the sphere that applies `φ` to the plane coordinate in the shell. -/
def relabel (φ : ℂ → ℂ) (x : S3) : S3 :=
  if h : x ∈ d.shellSet ∧ φ (d.planeCoord x) ∈ Ann then
    d.shell (⟨φ (d.planeCoord x), h.2⟩, d.fibreCoord x) else x

/-- The relabelling off the shell. -/
theorem relabel_of_notMem (φ : ℂ → ℂ) {x : S3} (hx : x ∉ d.shellSet) : d.relabel φ x = x := by
  rw [relabel, dif_neg fun h => hx h.1]

/-- The relabelling in the shell. -/
theorem relabel_shell (φ : ℂ → ℂ) (y : Ann × Circle) (h : φ y.1 ∈ Ann) :
    d.relabel φ (d.shell y) = d.shell (⟨φ y.1, h⟩, y.2) := by
  rw [relabel, dif_pos ⟨d.shell_mem y, by rwa [planeCoord_shell]⟩]
  congr 2
  · exact Subtype.ext (congrArg φ (d.planeCoord_shell y))
  · exact d.fibreCoord_shell y

/-- A relabelling by a map that fixes the two round circles is continuous. -/
theorem continuous_relabel {φ : ℂ → ℂ} {P : Set ℂ} (hφ : ContinuousOn φ P)
    (hmaps : ∀ z ∈ P, z ∈ Ann → φ z ∈ Ann)
    (hfix : ∀ z ∈ Ann, ‖z‖ ≤ 1 / 4 ∨ 2 ≤ ‖z‖ → φ z = z) :
    Continuous fun x : d.overSet P => d.relabel φ x := by
  let U := d.overSet P
  have hc : Continuous fun x : U => ‖z₁ x.1.1‖ :=
    (continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)).norm
  let A : Set U := {x | d.low ≤ ‖z₁ x.1.1‖ ∧ ‖z₁ x.1.1‖ ≤ d.high}
  let C : Set U := {x | ‖z₁ x.1.1‖ ≤ d.low ∨ d.high ≤ ‖z₁ x.1.1‖}
  have hA : IsClosed A :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hC : IsClosed C :=
    (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
  have hcA : ContinuousOn (fun x : U => d.relabel φ x) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let co : A → Ann × Circle := fun x => d.shellHomeomorph.symm ⟨x.1.1, x.2⟩
    have hco : Continuous co :=
      d.shellHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hsh : ∀ x : A, d.shell (co x) = x.1.1 := fun x =>
      congrArg Subtype.val (d.shellHomeomorph.apply_symm_apply ⟨x.1.1, x.2⟩)
    have hmem : ∀ x : A, ((co x).1 : ℂ) ∈ P := fun x => by
      rw [← d.planeCoord_shell (co x), hsh]
      exact x.1.2 x.2
    have h : (A.domRestrict fun x : U => d.relabel φ x) = fun x =>
        d.shell (⟨φ (co x).1, hmaps _ (hmem x) (co x).1.2⟩, (co x).2) := by
      funext x
      rw [Set.domRestrict_apply, ← hsh x]
      exact d.relabel_shell φ (co x) _
    rw [h]
    exact d.continuous_shell.comp (((hφ.comp_continuous
      (continuous_subtype_val.comp (continuous_fst.comp hco)) hmem).subtype_mk _).prodMk
      (continuous_snd.comp hco))
  have hcC : ContinuousOn (fun x : U => d.relabel φ x) C := by
    refine continuous_subtype_val.continuousOn.congr fun x hx => ?_
    by_cases hM : x.1 ∈ d.shellSet
    · obtain ⟨y, hy⟩ := d.exists_shell_eq hM
      have hy2 : ‖(y.1 : ℂ)‖ ≤ 1 / 4 ∨ 2 ≤ ‖(y.1 : ℂ)‖ := by
        have hx' : ‖z₁ x.1.1‖ ≤ d.low ∨ d.high ≤ ‖z₁ x.1.1‖ := hx
        rw [← hy, norm_z₁_shell] at hx'
        exact hx'.imp d.height_le_iff.1 d.height_le_iff.1
      have hz := hfix _ y.1.2 hy2
      show d.relabel φ x.1 = x.1
      rw [← hy, d.relabel_shell φ y (by rw [hz]; exact y.1.2)]
      congr 2
      exact Subtype.ext hz
    · exact d.relabel_of_notMem φ hM
  rw [← continuousOn_univ]
  have hu : (univ : Set U) = A ∪ C := by
    refine (eq_univ_of_forall fun x => ?_).symm
    by_cases h1 : ‖z₁ x.1.1‖ ≤ d.low
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : d.high ≤ ‖z₁ x.1.1‖
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
  rw [hu]
  exact hcA.union_of_isClosed hcC hA hC

/-- Relabellings by inverse maps are inverse. -/
theorem relabel_spec {φ ψ : ℂ → ℂ} {P P' : Set ℂ}
    (h : ∀ z ∈ P, z ∈ Ann → φ z ∈ Ann ∧ φ z ∈ P' ∧ ψ (φ z) = z) {x : S3} (hx : x ∈ d.overSet P) :
    d.relabel φ x ∈ d.overSet P' ∧ d.relabel ψ (d.relabel φ x) = x := by
  by_cases hM : x ∈ d.shellSet
  · obtain ⟨y, rfl⟩ := d.exists_shell_eq hM
    have hyP : (y.1 : ℂ) ∈ P := by rw [← d.planeCoord_shell y]; exact hx hM
    obtain ⟨h1, h2, h3⟩ := h _ hyP y.1.2
    rw [d.relabel_shell φ y h1]
    refine ⟨fun _ => by rw [planeCoord_shell]; exact h2, ?_⟩
    rw [d.relabel_shell ψ _ (show ψ (φ y.1) ∈ Ann by rw [h3]; exact y.1.2)]
    congr 2
    exact Subtype.ext h3
  · rw [d.relabel_of_notMem φ hM]
    exact ⟨fun h => absurd h hM, d.relabel_of_notMem ψ hM⟩

/-- The points off the centres. -/
def punctured : Set ℂ := {z | ∀ j : Fin d.g, z ≠ holeCentre d.g j}

/-- The points off the closed discs of the holes. -/
def offDiscs : Set ℂ :=
  {z | ∀ j : Fin d.g, Manifold3.HoledAnnulus.radius d.g < ‖z - holeCentre d.g j‖}

/-- The complement of the link. -/
theorem compl_link : d.linkᶜ = d.overSet d.punctured := by
  ext x
  constructor
  · intro hx hM j hj
    obtain ⟨y, rfl⟩ := d.exists_shell_eq hM
    rw [planeCoord_shell] at hj
    exact hx ((d.shell_mem_link_iff y).2 ⟨j, hj⟩)
  · intro hx hL
    have hM := d.mem_shellSet_of_mem_link hL
    obtain ⟨y, rfl⟩ := d.exists_shell_eq hM
    obtain ⟨j, hj⟩ := (d.shell_mem_link_iff y).1 hL
    exact hx hM j (by rw [planeCoord_shell]; exact hj)

/-- A point between the radii `1/4` and `2` is in the annulus. -/
theorem mem_ann {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ Ann :=
  ⟨mem_closedBall_zero_iff.2 h2, by rw [mem_ball_zero_iff, not_lt]; exact h1⟩

/-- The bounds on a point of the annulus. -/
theorem bounds_ann {z : ℂ} (hz : z ∈ Ann) : 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 :=
  ⟨Manifold3.AnnulusOuterFilling.le_norm ⟨z, hz⟩, Manifold3.AnnulusOuterFilling.norm_le ⟨z, hz⟩⟩

open Manifold3.HoledAnnulus in
/-- The complement of the link is the sphere minus closed tubes. -/
def complHomeomorph : ↥d.linkᶜ ≃ₜ ↥(d.overSet d.offDiscs) :=
  have h1 : ∀ z ∈ d.punctured, z ∈ Ann →
      push d.g z ∈ Ann ∧ push d.g z ∈ d.offDiscs ∧ pull d.g (push d.g z) = z := fun z hz hA =>
    have h := push_mem_annulus hz (bounds_ann hA)
    ⟨mem_ann h.1 h.2, (push_spec hz).1, (push_spec hz).2⟩
  have h2 : ∀ z ∈ d.offDiscs, z ∈ Ann →
      pull d.g z ∈ Ann ∧ pull d.g z ∈ d.punctured ∧ push d.g (pull d.g z) = z := fun z hz hA =>
    have h := pull_mem_annulus hz (bounds_ann hA)
    ⟨mem_ann h.1 h.2, (pull_spec hz).1, (pull_spec hz).2⟩
  have hsub : d.offDiscs ⊆ d.punctured := fun z hz j hj => by
    have := hz j
    rw [hj, sub_self, norm_zero] at this
    linarith [radius_pos j]
  (Homeomorph.setCongr d.compl_link).trans
    { toFun := fun x => ⟨d.relabel (push d.g) x, (d.relabel_spec h1 x.2).1⟩
      invFun := fun x => ⟨d.relabel (pull d.g) x, (d.relabel_spec h2 x.2).1⟩
      left_inv := fun x => Subtype.ext (d.relabel_spec h1 x.2).2
      right_inv := fun x => Subtype.ext (d.relabel_spec h2 x.2).2
      continuous_toFun := (d.continuous_relabel (continuousOn_push d.g)
        (fun z hz hA => (h1 z hz hA).1) fun z _ hz => (push_pull_fix hz).1).subtype_mk _
      continuous_invFun := (d.continuous_relabel ((continuousOn_pull d.g).mono hsub)
        (fun z hz hA => (h2 z hz hA).1) fun z _ hz => (push_pull_fix hz).2).subtype_mk _ }

/-- The sphere minus open tubes around the link. -/
def exterior : Set S3 := d.overSet (holedAnnulus d.g)

/-- The annulus with holes lies in the annulus. -/
theorem holedAnnulus_subset_ann : holedAnnulus d.g ⊆ Ann := fun _ hz => hz.1

/-- The piece over the annulus with holes. -/
def piece (y : holedAnnulus d.g × Circle) : d.exterior :=
  ⟨d.shell (⟨y.1, d.holedAnnulus_subset_ann y.1.2⟩, y.2), fun _ => by
    rw [planeCoord_shell]; exact y.1.2⟩

/-- A point over the round circles of the annulus lies over the annulus with holes. -/
theorem mem_holed_of_round {z : ℂ} (hz : z ∈ Ann) (h : ‖z‖ ≤ 1 / 4 ∨ 2 ≤ ‖z‖) :
    z ∈ holedAnnulus d.g := by
  refine Manifold3.HoledAnnulus.mem_iff.2 ⟨bounds_ann hz, fun j => ?_⟩
  by_contra hlt
  have := Manifold3.HoledAnnulus.radius_pos j
  have hb := Manifold3.HoledAnnulus.norm_bounds_of_near (b := d.g) (j := j) (z := z) (by linarith)
  rcases h with h | h <;> linarith [hb.1, hb.2]

/-- The points outside the shell or on its ends belong to the exterior. -/
theorem mem_exterior_of_end {x : S3} (hx : ‖z₁ x.1‖ ≤ d.low ∨ d.high ≤ ‖z₁ x.1‖) :
    x ∈ d.exterior := fun hM => by
  obtain ⟨y, rfl⟩ := d.exists_shell_eq hM
  rw [norm_z₁_shell] at hx
  rw [planeCoord_shell]
  exact d.mem_holed_of_round y.1.2 (hx.imp d.height_le_iff.1 d.height_le_iff.1)

/-- The first coordinate on the inner solid torus. -/
theorem norm_inner (z : ℂ) :
    ‖(d.low : ℂ) * conjPow z (-d.p.sign)‖ = d.low * ‖z‖ := by
  rw [norm_mul, ((conjPow_unit (neg_sign_cases d.hp)).2 z).1, Complex.norm_real,
    Real.norm_of_nonneg d.low_high.1.le]

/-- The modulus of the second coordinate at the upper end. -/
def highCo : ℝ := √(1 - d.high ^ 2)

/-- The modulus of the second coordinate at the upper end is positive and at most one. -/
theorem highCo_mem : 0 < d.highCo ∧ d.highCo ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := d.low_high
  exact ⟨Real.sqrt_pos.2 (by nlinarith), Real.sqrt_le_one.2 (by nlinarith)⟩

/-- The second coordinate on the outer solid torus. -/
theorem norm_outer (z : ℂ) :
    ‖(d.highCo : ℂ) * conjPow z (-d.q.sign)‖ = d.highCo * ‖z‖ := by
  rw [norm_mul, ((conjPow_unit (neg_sign_cases d.hq)).2 z).1, Complex.norm_real,
    Real.norm_of_nonneg d.highCo_mem.1.le]

/-- The inner solid torus `|z₁| ≤ low`, in the sphere. -/
def innerTorus (w : closedBall (0 : ℂ) 1 × Circle) : S3 :=
  pairFst ((d.low : ℂ) * conjPow w.1 (-d.p.sign))
    (by rw [norm_inner]
        have := mem_closedBall_zero_iff.1 w.1.2
        nlinarith [d.low_high.1, d.low_high.2.1, d.low_high.2.2, norm_nonneg (w.1 : ℂ)]) w.2

/-- The outer solid torus `high ≤ |z₁|`, in the sphere. -/
def outerTorus (w : closedBall (0 : ℂ) 1 × Circle) : S3 :=
  pairSnd w.2 ((d.highCo : ℂ) * conjPow w.1 (-d.q.sign))
    (by rw [norm_outer]
        have := mem_closedBall_zero_iff.1 w.1.2
        nlinarith [d.highCo_mem.1, d.highCo_mem.2, norm_nonneg (w.1 : ℂ)])

/-- The first coordinate on the inner solid torus. -/
theorem norm_z₁_innerTorus (w : closedBall (0 : ℂ) 1 × Circle) :
    ‖z₁ (d.innerTorus w).1‖ = d.low * ‖(w.1 : ℂ)‖ := by
  rw [innerTorus, pairFst, z₁_pt, norm_inner]

/-- The second coordinate on the outer solid torus. -/
theorem norm_z₂_outerTorus (w : closedBall (0 : ℂ) 1 × Circle) :
    ‖z₂ (d.outerTorus w).1‖ = d.highCo * ‖(w.1 : ℂ)‖ := by
  rw [outerTorus, pairSnd, z₂_pt, norm_outer]

/-- The inner solid torus lies below the shell. -/
theorem innerTorus_le (w : closedBall (0 : ℂ) 1 × Circle) :
    ‖z₁ (d.innerTorus w).1‖ ≤ d.low := by
  rw [norm_z₁_innerTorus]
  exact mul_le_of_le_one_right d.low_high.1.le (mem_closedBall_zero_iff.1 w.1.2)

/-- The outer solid torus lies above the shell. -/
theorem le_outerTorus (w : closedBall (0 : ℂ) 1 × Circle) :
    d.high ≤ ‖z₁ (d.outerTorus w).1‖ := by
  rw [norm_z₁_eq, norm_z₂_outerTorus]
  apply Real.le_sqrt_of_sq_le
  have h : (d.highCo * ‖(w.1 : ℂ)‖) ^ 2 ≤ d.highCo ^ 2 :=
    pow_le_pow_left₀ (by have := d.highCo_mem.1; positivity)
      (mul_le_of_le_one_right d.highCo_mem.1.le (mem_closedBall_zero_iff.1 w.1.2)) 2
  have h2 : d.highCo ^ 2 = 1 - d.high ^ 2 := by
    obtain ⟨h1, h2, h3⟩ := d.low_high
    exact Real.sq_sqrt (by nlinarith)
  linarith

/-- The two solid tori, in the exterior. -/
def tori : Fin 2 → closedBall (0 : ℂ) 1 × Circle → d.exterior :=
  ![fun w => ⟨d.outerTorus w, d.mem_exterior_of_end (Or.inr (d.le_outerTorus w))⟩,
    fun w => ⟨d.innerTorus w, d.mem_exterior_of_end (Or.inl (d.innerTorus_le w))⟩]

/-- The solid tori are continuous. -/
theorem continuous_innerTorus_outerTorus : Continuous d.innerTorus ∧ Continuous d.outerTorus := by
  have hz : Continuous fun w : closedBall (0 : ℂ) 1 × Circle => (w.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hB : Continuous fun w : closedBall (0 : ℂ) 1 × Circle => (w.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  constructor
  · have hu := (continuous_const (y := (d.low : ℂ))).mul
      ((conjPow_unit (neg_sign_cases d.hp)).1.comp hz)
    exact Continuous.subtype_mk (continuous_pt.comp (hu.prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.sub (hu.norm.pow 2)).sqrt).mul hB))) _
  · have hv := (continuous_const (y := (d.highCo : ℂ))).mul
      ((conjPow_unit (neg_sign_cases d.hq)).1.comp hz)
    exact Continuous.subtype_mk (continuous_pt.comp
      (((Complex.continuous_ofReal.comp (continuous_const.sub (hv.norm.pow 2)).sqrt).mul
        hB).prodMk hv)) _

/-- The inner solid torus is embedded. -/
theorem innerTorus_injective : Function.Injective d.innerTorus := by
  intro w w' h
  obtain ⟨h0, -, h1⟩ := d.low_high
  have hu := congrArg (fun x : S3 => z₁ x.1) h
  have hv := congrArg (fun x : S3 => z₂ x.1) h
  simp only [innerTorus, pairFst, z₁_pt, z₂_pt] at hu hv
  have hz : (w.1 : ℂ) = w'.1 := by
    have := congrArg (fun z => conjPow z (-d.p.sign))
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') hu)
    simpa [((conjPow_unit (neg_sign_cases d.hp)).2 _).2] using this
  rw [hz] at hv
  refine Prod.ext (Subtype.ext hz) (Circle.ext (mul_left_cancel₀ ?_ hv))
  rw [Complex.ofReal_ne_zero]
  refine (Real.sqrt_pos.2 ?_).ne'
  have := d.innerTorus_le w'
  rw [norm_z₁_innerTorus, ← norm_inner] at this
  nlinarith [norm_nonneg ((d.low : ℂ) * conjPow (w'.1 : ℂ) (-d.p.sign)), d.low_high.2.1]

/-- The outer solid torus is embedded. -/
theorem outerTorus_injective : Function.Injective d.outerTorus := by
  intro w w' h
  obtain ⟨h0, h01, h1⟩ := d.low_high
  have hu := congrArg (fun x : S3 => z₁ x.1) h
  have hv := congrArg (fun x : S3 => z₂ x.1) h
  simp only [outerTorus, pairSnd, z₁_pt, z₂_pt] at hu hv
  have hz : (w.1 : ℂ) = w'.1 := by
    have := congrArg (fun z => conjPow z (-d.q.sign))
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 d.highCo_mem.1.ne') hv)
    simpa [((conjPow_unit (neg_sign_cases d.hq)).2 _).2] using this
  rw [hz] at hu
  refine Prod.ext (Subtype.ext hz) (Circle.ext (mul_left_cancel₀ ?_ hu))
  rw [Complex.ofReal_ne_zero]
  have h2 := d.le_outerTorus w'
  rw [norm_z₁_eq, norm_z₂_outerTorus, ← norm_outer] at h2
  exact (lt_of_lt_of_le (h0.trans h01) h2).ne'

/-- The range of the inner solid torus. -/
theorem range_innerTorus : range d.innerTorus = {x | ‖z₁ x.1‖ ≤ d.low} := by
  obtain ⟨h0, h01, h1⟩ := d.low_high
  ext x
  refine ⟨fun ⟨w, hw⟩ => hw ▸ d.innerTorus_le w, fun hx => ?_⟩
  have hx' : ‖z₁ x.1‖ ≤ d.low := hx
  obtain ⟨hf, hinv⟩ := (conjPow_unit (neg_sign_cases d.hp)).2 (z₁ x.1 / (d.low : ℂ))
  have hv : z₂ x.1 ≠ 0 := fun h => by
    have := sq_add_sq_of_mem_sphere x
    rw [h, norm_zero] at this
    nlinarith [norm_nonneg (z₁ x.1)]
  refine ⟨(⟨conjPow (z₁ x.1 / (d.low : ℂ)) (-d.p.sign), ?_⟩, dir (z₂ x.1)), ?_⟩
  · rw [mem_closedBall_zero_iff, hf, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
      div_le_one h0]
    exact hx'
  · have e : (d.low : ℂ) * conjPow (conjPow (z₁ x.1 / (d.low : ℂ)) (-d.p.sign)) (-d.p.sign) =
        z₁ x.1 := by
      rw [hinv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')]
    refine sphere_ext ?_ ?_
    · simp only [innerTorus, pairFst, z₁_pt, e]
    · simp only [innerTorus, pairFst, z₂_pt, e]
      rw [← norm_z₂_eq, Manifold3.AnnulusOuterFilling.norm_mul_coe_dir hv]

/-- The range of the outer solid torus. -/
theorem range_outerTorus : range d.outerTorus = {x | d.high ≤ ‖z₁ x.1‖} := by
  obtain ⟨h0, h01, h1⟩ := d.low_high
  ext x
  refine ⟨fun ⟨w, hw⟩ => hw ▸ d.le_outerTorus w, fun hx => ?_⟩
  have hx' : d.high ≤ ‖z₁ x.1‖ := hx
  have hu : z₁ x.1 ≠ 0 := fun h => by rw [h, norm_zero] at hx'; linarith
  obtain ⟨hf, hinv⟩ := (conjPow_unit (neg_sign_cases d.hq)).2 (z₂ x.1 / (d.highCo : ℂ))
  have hle : ‖z₂ x.1‖ ≤ d.highCo := by
    rw [norm_z₂_eq]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨(⟨conjPow (z₂ x.1 / (d.highCo : ℂ)) (-d.q.sign), ?_⟩, dir (z₁ x.1)), ?_⟩
  · rw [mem_closedBall_zero_iff, hf, norm_div, Complex.norm_real,
      Real.norm_of_nonneg d.highCo_mem.1.le, div_le_one d.highCo_mem.1]
    exact hle
  · have e : (d.highCo : ℂ) *
        conjPow (conjPow (z₂ x.1 / (d.highCo : ℂ)) (-d.q.sign)) (-d.q.sign) = z₂ x.1 := by
      rw [hinv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 d.highCo_mem.1.ne')]
    refine sphere_ext ?_ ?_
    · simp only [outerTorus, pairSnd, z₁_pt, e]
      rw [← norm_z₁_eq, Manifold3.AnnulusOuterFilling.norm_mul_coe_dir hu]
    · simp only [outerTorus, pairSnd, z₂_pt, e]

/-- The piece is embedded in the exterior. -/
theorem isClosedEmbedding_piece : IsClosedEmbedding d.piece := by
  have : CompactSpace (holedAnnulus d.g) :=
    isCompact_iff_compactSpace.1 (Manifold3.HoledAnnulus.isCompact d.g)
  refine Continuous.isClosedEmbedding ?_ fun y y' h => ?_
  · exact (d.continuous_shell.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd)).subtype_mk _
  · have h' := d.shell_injective (congrArg Subtype.val h)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2

/-- A point of the exterior in the shell is in the piece. -/
theorem exists_piece_eq {x : d.exterior} (hx : x.1 ∈ d.shellSet) : ∃ y, d.piece y = x := by
  obtain ⟨y, hy⟩ := d.exists_shell_eq hx
  have h : (y.1 : ℂ) ∈ holedAnnulus d.g := by
    rw [← d.planeCoord_shell y, hy]
    exact x.2 hx
  exact ⟨(⟨y.1, h⟩, y.2), Subtype.ext hy⟩

/-- Outer slope curve goes to the meridian. -/
theorem outer_meridian (t : Circle) :
    d.outerTorus (Manifold3.solidTorusMeridian t) =
      (d.piece (slopeCurve (boundaryCircle d.g 0) ((d.m : ℚ) / (d.q : ℚ)) t)).1 := by
  obtain ⟨hn, hd⟩ := num_den_div d.hq (a := d.m) ⟨d.p, -d.l, by linear_combination d.det⟩
  obtain ⟨hl, hlh, hh⟩ := d.low_high
  have hW : dir (((2 : ℝ) : ℂ) * ((t ^ ((d.m : ℚ) / (d.q : ℚ)).den : Circle) : ℂ)) =
      t ^ (d.q.sign * d.q) := by
    rw [Manifold3.AnnulusOuterFilling.dir_mul_coe two_pos, ← zpow_natCast, hd]
  have hρ : ‖((2 : ℝ) : ℂ) * ((t ^ ((d.m : ℚ) / (d.q : ℚ)).den : Circle) : ℂ)‖ = 2 := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  refine sphere_ext ?_ ?_
  · rw [piece, slopeCurve, z₁_shell]
    show _ = ((d.height ‖((2 : ℝ) : ℂ) * _‖ : ℝ) : ℂ) * _
    rw [hρ]
    show _ = _ * ((dir (((2 : ℝ) : ℂ) * _) ^ d.m * (t ^ _) ^ (-d.q) : Circle) : ℂ)
    rw [hW, hn, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show d.q.sign * d.q * d.m + d.q.sign * d.m * -d.q = 0 by ring, zpow_zero,
      Circle.coe_one, mul_one]
    simp only [outerTorus, pairSnd, z₁_pt, Manifold3.solidTorusMeridian, norm_outer,
      Circle.norm_coe, mul_one, Circle.coe_one]
    rw [highCo, Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq (by linarith)]
    rfl
  · rw [piece, slopeCurve, z₂_shell]
    show _ = ((√(1 - d.height ‖((2 : ℝ) : ℂ) * _‖ ^ 2) : ℝ) : ℂ) * _
    rw [hρ]
    show _ = _ * ((dir (((2 : ℝ) : ℂ) * _) ^ d.l * (t ^ _) ^ (-d.p) : Circle) : ℂ)
    rw [hW, hn, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show d.q.sign * d.q * d.l + d.q.sign * d.m * -d.p = -d.q.sign by
        linear_combination -d.q.sign * d.det]
    simp only [outerTorus, pairSnd, z₂_pt, Manifold3.solidTorusMeridian, conjPow_coe]
    rfl

/-- Inner slope curve goes to the meridian. -/
theorem inner_meridian (t : Circle) :
    d.innerTorus (Manifold3.solidTorusMeridian t) =
      (d.piece (slopeCurve (boundaryCircle d.g 1) (-((d.l : ℚ) / (d.p : ℚ))) t)).1 := by
  obtain ⟨hn, hd⟩ := num_den_div d.hp (a := d.l) ⟨-d.q, d.m, by linear_combination d.det⟩
  obtain ⟨hl, hlh, hh⟩ := d.low_high
  have hW : dir (((1 / 4 : ℝ) : ℂ) *
      (((t ^ (-((d.l : ℚ) / (d.p : ℚ))).den)⁻¹ : Circle) : ℂ)) = t ^ (-(d.p.sign * d.p)) := by
    rw [Manifold3.AnnulusOuterFilling.dir_mul_coe (by norm_num), Rat.den_neg_eq_den,
      ← zpow_natCast, hd, zpow_neg]
  have hρ : ‖((1 / 4 : ℝ) : ℂ) *
      (((t ^ (-((d.l : ℚ) / (d.p : ℚ))).den)⁻¹ : Circle) : ℂ)‖ = 1 / 4 := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  refine sphere_ext ?_ ?_
  · rw [piece, slopeCurve, z₁_shell]
    show _ = ((d.height ‖((1 / 4 : ℝ) : ℂ) * _‖ : ℝ) : ℂ) * _
    rw [hρ]
    show _ = _ * ((dir (((1 / 4 : ℝ) : ℂ) * _) ^ d.m * (t ^ _) ^ (-d.q) : Circle) : ℂ)
    rw [hW, Rat.num_neg_eq_neg_num, hn, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show -(d.p.sign * d.p) * d.m + -(d.p.sign * d.l) * -d.q = -d.p.sign by
        linear_combination -d.p.sign * d.det]
    simp only [innerTorus, pairFst, z₁_pt, Manifold3.solidTorusMeridian, conjPow_coe]
    rfl
  · rw [piece, slopeCurve, z₂_shell]
    show _ = ((√(1 - d.height ‖((1 / 4 : ℝ) : ℂ) * _‖ ^ 2) : ℝ) : ℂ) * _
    rw [hρ]
    show _ = _ * ((dir (((1 / 4 : ℝ) : ℂ) * _) ^ d.l * (t ^ _) ^ (-d.p) : Circle) : ℂ)
    rw [hW, Rat.num_neg_eq_neg_num, hn, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show -(d.p.sign * d.p) * d.l + -(d.p.sign * d.l) * -d.p = 0 by ring, zpow_zero]
    simp only [innerTorus, pairFst, z₂_pt, Manifold3.solidTorusMeridian, norm_inner,
      Circle.norm_coe, mul_one]
    rfl

/-- The slopes `m/q` and `-l/p`. -/
def slopes : List ℚ := [(d.m : ℚ) / (d.q : ℚ), -((d.l : ℚ) / (d.p : ℚ))]

/-- The exterior is the filling of the piece by the two solid tori. -/
theorem isDehnFillingGluing :
    Manifold3.IsDehnFillingGluing d.piece d.tori
      ![boundaryTorus d.g 0, boundaryTorus d.g 1]
      ![slopeCurve (boundaryCircle d.g 0) ((d.m : ℚ) / (d.q : ℚ)),
        slopeCurve (boundaryCircle d.g 1) (-((d.l : ℚ) / (d.p : ℚ)))] := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨hl, hlh, hh⟩ := d.low_high
  obtain ⟨hci, hco⟩ := d.continuous_innerTorus_outerTorus
  have hnorm : ∀ y : holedAnnulus d.g × Circle,
      ‖z₁ (d.piece y).1.1‖ = d.height ‖(y.1 : ℂ)‖ := fun y => d.norm_z₁_shell _
  have hend : ∀ y : holedAnnulus d.g × Circle,
      (‖z₁ (d.piece y).1.1‖ = d.low ↔ y ∈ boundaryTorus d.g 1) ∧
        (‖z₁ (d.piece y).1.1‖ = d.high ↔ y ∈ boundaryTorus d.g 0) := fun y => by
    rw [hnorm, Manifold3.HoledAnnulus.boundaryTorus_inner,
      Manifold3.HoledAnnulus.boundaryTorus_outer]
    exact ⟨d.height_inj, d.height_inj⟩
  have hpl : ∀ y : holedAnnulus d.g × Circle,
      d.low ≤ ‖z₁ (d.piece y).1.1‖ ∧ ‖z₁ (d.piece y).1.1‖ ≤ d.high := fun y => d.shell_mem _
  refine ⟨d.isClosedEmbedding_piece, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hco.subtype_mk _).isClosedEmbedding fun w w' h =>
        d.outerTorus_injective (congrArg Subtype.val h)
    · exact (hci.subtype_mk _).isClosedEmbedding fun w w' h =>
        d.innerTorus_injective (congrArg Subtype.val h)
  · have h01 : Disjoint (range (d.tori 0)) (range (d.tori 1)) := by
      rw [Set.disjoint_left]
      rintro x ⟨w, rfl⟩ ⟨w', hw'⟩
      have h1 := d.innerTorus_le w'
      have h2 := d.le_outerTorus w
      have e : d.innerTorus w' = d.outerTorus w := congrArg Subtype.val hw'
      rw [e] at h1
      linarith
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact h01
    · exact h01.symm
    · exact absurd rfl hik
  · refine eq_univ_of_forall fun x => ?_
    by_cases h1 : ‖z₁ x.1.1‖ ≤ d.low
    · obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_innerTorus x.1).2 h1
      exact Or.inr (mem_iUnion.2 ⟨1, w, Subtype.ext hw⟩)
    · by_cases h2 : d.high ≤ ‖z₁ x.1.1‖
      · obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_outerTorus x.1).2 h2
        exact Or.inr (mem_iUnion.2 ⟨0, w, Subtype.ext hw⟩)
      · exact Or.inl (d.exists_piece_eq ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩)
  · intro i
    fin_cases i
    · ext x
      constructor
      · rintro ⟨⟨y, rfl⟩, w, hw⟩
        have h := d.le_outerTorus w
        rw [show d.outerTorus w = (d.piece y).1 from congrArg Subtype.val hw] at h
        exact ⟨y, (hend y).2.1 (le_antisymm (hpl y).2 h), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_outerTorus (d.piece y).1).2
          ((hend y).2.2 hy).ge
        exact ⟨⟨y, rfl⟩, w, Subtype.ext hw⟩
    · ext x
      constructor
      · rintro ⟨⟨y, rfl⟩, w, hw⟩
        have h := d.innerTorus_le w
        rw [show d.innerTorus w = (d.piece y).1 from congrArg Subtype.val hw] at h
        exact ⟨y, (hend y).1.1 (le_antisymm h (hpl y).1), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_innerTorus (d.piece y).1).2
          ((hend y).1.2 hy).le
        exact ⟨⟨y, rfl⟩, w, Subtype.ext hw⟩
  · intro i
    fin_cases i
    · ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hz : ‖z₁ (d.outerTorus w).1‖ = d.high := by
          rw [norm_z₁_eq, norm_z₂_outerTorus, show ‖(w.1 : ℂ)‖ = 1 from hw, mul_one, highCo,
            Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq (by linarith)]
        obtain ⟨y, hy⟩ := d.exists_piece_eq (x := d.tori 0 w)
          ⟨by show d.low ≤ ‖z₁ (d.outerTorus w).1‖; rw [hz]; exact hlh.le, hz.le⟩
        refine ⟨y, (hend y).2.1 ?_, hy⟩
        rw [hy]
        exact hz
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_outerTorus (d.piece y).1).2
          ((hend y).2.2 hy).ge
        refine ⟨w, ?_, Subtype.ext hw⟩
        have h : ‖z₂ (d.outerTorus w).1‖ = d.highCo := by
          rw [hw, norm_z₂_eq, (hend y).2.2 hy]
          rfl
        rw [norm_z₂_outerTorus] at h
        exact mul_left_cancel₀ d.highCo_mem.1.ne' (h.trans (mul_one _).symm)
    · ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hz : ‖z₁ (d.innerTorus w).1‖ = d.low := by
          rw [norm_z₁_innerTorus, show ‖(w.1 : ℂ)‖ = 1 from hw, mul_one]
        obtain ⟨y, hy⟩ := d.exists_piece_eq (x := d.tori 1 w)
          ⟨hz.ge, by show ‖z₁ (d.innerTorus w).1‖ ≤ d.high; rw [hz]; exact hlh.le⟩
        refine ⟨y, (hend y).1.1 ?_, hy⟩
        rw [hy]
        exact hz
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw⟩ := (Set.ext_iff.1 d.range_innerTorus (d.piece y).1).2
          ((hend y).1.2 hy).le
        refine ⟨w, ?_, Subtype.ext hw⟩
        have h := (hend y).1.2 hy
        rw [← hw, norm_z₁_innerTorus] at h
        exact mul_left_cancel₀ hl.ne' (h.trans (mul_one _).symm)
  · intro i t
    fin_cases i
    · exact Subtype.ext (d.outer_meridian t)
    · exact Subtype.ext (d.inner_meridian t)

/-- The exterior is the Seifert manifold. -/
theorem isSeifertManifold : IsSeifertManifold 0 d.g d.slopes d.exterior := by
  have h0 : Manifold3.genusHoles 0 = 0 := rfl
  refine ⟨d.exterior, inferInstance, d.piece, id, ⟨d.tori, ?_⟩, IsQuotientMap.id,
    fun y y' => ⟨Or.inl, fun h => h.elim id fun ⟨x, x', hx, _⟩ => absurd hx ?_⟩⟩
  · have e1 : (fun i : Fin 2 => boundaryTorus d.g (i.castLE (Nat.le_add_left 2 d.g))) =
        ![boundaryTorus d.g 0, boundaryTorus d.g 1] := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i : Fin 2 => slopeCurve (boundaryCircle d.g (i.castLE (Nat.le_add_left 2 d.g)))
          (d.slopes.getD i 0)) =
        ![slopeCurve (boundaryCircle d.g 0) ((d.m : ℚ) / (d.q : ℚ)),
          slopeCurve (boundaryCircle d.g 1) (-((d.l : ℚ) / (d.p : ℚ)))] := by
      funext i
      fin_cases i <;> rfl
    have h := d.isDehnFillingGluing
    rw [← e1, ← e2] at h
    exact h
  · rintro ⟨i, i', u, t, -, h⟩
    rw [if_pos le_rfl] at h
    obtain ⟨⟨k, hk⟩, -⟩ := h
    have := i.isLt
    have := i'.isLt
    have hlen : d.slopes.length = 2 := rfl
    omega

/-- The interior of the exterior is the sphere minus closed tubes. -/
theorem notMem_boundary_iff (x : d.exterior) :
    x ∉ TopManifold.boundary 3 d.exterior ↔ x.1 ∈ d.overSet d.offDiscs := by
  have hT : ∀ i, ![boundaryTorus d.g 0, boundaryTorus d.g 1] i ⊆
      TopManifold.boundary 3 (holedAnnulus d.g × Circle) := fun i => by
    rw [Manifold3.HoledAnnulus.boundary_prod_circle]
    fin_cases i
    · intro y hy
      exact Or.inl ((Set.ext_iff.1
        (Manifold3.HoledAnnulus.boundaryTorus_outer d.g) y).1 hy)
    · intro y hy
      exact Or.inr (Or.inl ((Set.ext_iff.1
        (Manifold3.HoledAnnulus.boundaryTorus_inner d.g) y).1 hy))
  rw [d.isDehnFillingGluing.boundary_eq
    (Manifold3.HoledAnnulus.isTopologicalManifold_prod_circle d.g) hT,
    Manifold3.HoledAnnulus.boundary_prod_circle]
  constructor
  · intro hx hM j
    obtain ⟨y, rfl⟩ := d.exists_piece_eq hM
    rw [piece, planeCoord_shell]
    refine lt_of_le_of_ne ((Manifold3.HoledAnnulus.mem_iff.1 y.1.2).2 j) fun heq => hx ?_
    refine ⟨y, ⟨Or.inr (Or.inr ⟨j, heq.symm⟩), ?_⟩, rfl⟩
    have hr := Manifold3.HoledAnnulus.radius_pos j
    have hb := Manifold3.HoledAnnulus.norm_bounds_of_near (b := d.g) (j := j) (z := (y.1 : ℂ))
      (by linarith)
    rintro ⟨_, ⟨i, rfl⟩, hy⟩
    fin_cases i
    · have hy' : ‖(y.1 : ℂ)‖ = 2 :=
        (Set.ext_iff.1 (Manifold3.HoledAnnulus.boundaryTorus_outer d.g) y).1 hy
      linarith [hb.2]
    · have hy' : ‖(y.1 : ℂ)‖ = 1 / 4 :=
        (Set.ext_iff.1 (Manifold3.HoledAnnulus.boundaryTorus_inner d.g) y).1 hy
      linarith [hb.1]
  · rintro hx ⟨y, ⟨hy, hyT⟩, rfl⟩
    rcases hy with hy | hy | ⟨j, hj⟩
    · exact hyT (mem_iUnion.2 ⟨0,
        (Set.ext_iff.1 (Manifold3.HoledAnnulus.boundaryTorus_outer d.g) y).2 hy⟩)
    · exact hyT (mem_iUnion.2 ⟨1,
        (Set.ext_iff.1 (Manifold3.HoledAnnulus.boundaryTorus_inner d.g) y).2 hy⟩)
    · have h := hx (d.shell_mem _) j
      rw [piece, planeCoord_shell] at h
      exact h.ne' hj

/-- The interior of the exterior as a subspace of the sphere. -/
def interiorHomeomorph :
    ↥(TopManifold.boundary 3 d.exterior)ᶜ ≃ₜ ↥(d.overSet d.offDiscs) where
  toFun x := ⟨x.1.1, (d.notMem_boundary_iff x.1).1 x.2⟩
  invFun x := ⟨⟨x.1, fun hM => by
      obtain ⟨y, hy⟩ := d.exists_shell_eq hM
      rw [← hy, planeCoord_shell]
      exact Manifold3.HoledAnnulus.mem_iff.2 ⟨bounds_ann y.1.2, fun j => by
        have h := x.2 hM j
        rw [← hy, planeCoord_shell] at h
        exact h.le⟩⟩, (d.notMem_boundary_iff _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Data

/-- There is exactly one modulus at which the link meets a meridian disc: existence. -/
theorem exists_modulus {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ a = √(1 - s ^ 2) ^ b := by
  have hc : ContinuousOn (fun s : ℝ => s ^ a - √(1 - s ^ 2) ^ b) (Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc zero_le_one hc
    (show (0 : ℝ) ∈ _ by simp [zero_pow ha, zero_pow hb])
  have h0 : s ≠ 0 := by
    rintro rfl
    simp [zero_pow ha] at hs
  have h1 : s ≠ 1 := by
    rintro rfl
    simp [zero_pow hb] at hs
  exact ⟨s, lt_of_le_of_ne hs0 h0.symm, lt_of_le_of_ne hs1 h1, sub_eq_zero.1 hs⟩

/-- The complement of `S(p, q | ∅)` is the interior of the Seifert manifold
`M(0, gcd(p, q); m/q', -l/p')`. -/
theorem exists_isSeifertManifold_homeomorph (p q m l : ℤ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p / (Int.gcd p q : ℤ) * m - l * (q / (Int.gcd p q : ℤ)) = 1) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsSeifertManifold 0 (Int.gcd p q)
          [(m : ℚ) / ((q / (Int.gcd p q : ℤ) : ℤ) : ℚ),
            -((l : ℚ) / ((p / (Int.gcd p q : ℤ) : ℤ) : ℚ))] X ∧
        Nonempty (↥(seifertLink p q ∅)ᶜ ≃ₜ ↥(TopManifold.boundary 3 X)ᶜ) := by
  set g := Int.gcd p q with hg_def
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left q hp
  have hp' : (g : ℤ) * (p / (g : ℤ)) = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq' : (g : ℤ) * (q / (g : ℤ)) = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  have hp0 : p / (g : ℤ) ≠ 0 := fun h0 => hp (by rw [← hp', h0, mul_zero])
  have hq0 : q / (g : ℤ) ≠ 0 := fun h0 => hq (by rw [← hq', h0, mul_zero])
  obtain ⟨s, hs0, hs1, hs⟩ :=
    exists_modulus (Int.natAbs_ne_zero.2 hp0) (Int.natAbs_ne_zero.2 hq0)
  let d : Data := ⟨g, p / (g : ℤ), q / (g : ℤ), m, l, s, hg, hp0, hq0, h, hs0, hs1, hs⟩
  have hlink : seifertLink p q ∅ = d.link := by
    show seifertLink p q ∅ = seifertLink ((g : ℤ) * (p / (g : ℤ))) ((g : ℤ) * (q / (g : ℤ))) ∅
    rw [hp', hq']
  refine ⟨d.exterior, inferInstance, d.isSeifertManifold, ?_⟩
  rw [hlink]
  exact ⟨d.complHomeomorph.trans d.interiorHomeomorph.symm⟩

end Knot.SeifertComplement
