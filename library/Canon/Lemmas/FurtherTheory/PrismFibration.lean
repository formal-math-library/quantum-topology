/-
The prism manifolds as solid tori with folded boundary, and their second Seifert fibration.
-/
import Canon.Lemmas.FurtherTheory.CrosscapFilling
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# The second fibration of the prism manifolds

The Seifert manifold over the sphere with the slopes `1/2`, `-1/2` and `r ≠ 0` is a solid torus
whose boundary is folded by the free involution `(y, t) ↦ (-y, t⁻¹)`, in suitable coordinates of the
boundary.  The involution keeps the partition into the circles `y = const`, which are the fibres of
a fibration of the solid torus around its core.  So the manifold is Seifert fibred over the disc
with opposite boundary points identified, a projective plane, and only the core may be exceptional.

## Main definitions and results

* `FurtherTheory.PrismFibration.IsFolding`: the folded solid torus.
* `FurtherTheory.PrismFibration.exists_isFolding`: it is the prism manifold.
* `FurtherTheory.PrismFibration.exists_seifertFibration`: the fibration.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold3 Metric Set Topology
open Manifold3.AnnulusOuterFilling (Ann)
open Jordan (dir)
open scoped Manifold

noncomputable section

namespace FurtherTheory.PrismFibration

/-- The point of norm `ρ` of the solid torus whose direction and longitude are the monomials with
exponents `(a, k)` and `(b, m)` in the directions `y` of the base and `t` of the fibre. -/
def point (a b k : ℤ) (m : ℕ) (ρ : ℝ) (y t : Circle) : ℂ × Circle :=
  (ρ * (y ^ a * t ^ k : Circle), y ^ b * t ^ m)

variable {a b k : ℤ} {m : ℕ}

/-- The norm of the first coordinate. -/
theorem norm_point {ρ : ℝ} (hρ : 0 ≤ ρ) (y t : Circle) : ‖(point a b k m ρ y t).1‖ = ρ := by
  rw [point, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

/-- The points depend continuously on their coordinates. -/
theorem continuous_point :
    Continuous fun p : ℝ × Circle × Circle => point a b k m p.1 p.2.1 p.2.2 := by
  have h1 : Continuous fun p : ℝ × Circle × Circle => p.2.1 := continuous_fst.comp continuous_snd
  have h2 : Continuous fun p : ℝ × Circle × Circle => p.2.2 := continuous_snd.comp continuous_snd
  exact .prodMk (.mul (Complex.continuous_ofReal.comp continuous_fst)
    (continuous_circleCoe.comp ((h1.zpow a).mul (h2.zpow k)))) ((h1.zpow b).mul (h2.pow m))

/-- The fibres are the curves along which only the last coordinate varies. -/
theorem tubeAct_point (ρ : ℝ) (y t θ : Circle) :
    tubeAct k m θ (point a b k m ρ y t) = point a b k m ρ y (θ * t) := by
  refine Prod.ext ?_ ?_
  · simp only [tubeAct, point, mul_zpow, Circle.coe_mul]
    ring
  · simp only [tubeAct, point, mul_pow]
    exact mul_left_comm _ _ _

/-- The projection to the space of fibres. -/
theorem tubeProj_point (hdet : a * m - k * b = 1) (ρ : ℝ) (y t : Circle) :
    tubeProj k m (point a b k m ρ y t) = ρ ^ m * y := by
  have h : (y ^ a * t ^ k) ^ m * (y ^ b * t ^ m) ^ (-k) = y := by
    rw [← zpow_natCast, ← zpow_natCast t m, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      show a * m + b * -k = 1 by linear_combination hdet, show k * (m : ℤ) + m * -k = 0 by ring,
      zpow_one, zpow_zero, mul_one]
  rw [tubeProj, point, mul_pow, mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, h]

/-- The monomials are coordinates of the torus. -/
theorem exists_eq_point (hdet : a * m - k * b = 1) (p : ℂ × Circle) (hp : p.1 ≠ 0) :
    ∃ y t, p = point a b k m ‖p.1‖ y t := by
  have h : ∀ x w : Circle, (x ^ (m : ℤ) * w ^ (-k)) ^ a * (x ^ (-b) * w ^ a) ^ k = x ∧
      (x ^ (m : ℤ) * w ^ (-k)) ^ b * (x ^ (-b) * w ^ a) ^ (m : ℤ) = w := fun x w => by
    constructor
    · rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← zpow_add, ← zpow_add, show (m : ℤ) * a + -b * k = 1 by linear_combination hdet,
        show -k * a + a * k = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← zpow_add, ← zpow_add, show -k * b + a * (m : ℤ) = 1 by linear_combination hdet,
        show (m : ℤ) * b + -b * m = 0 by ring, zpow_one, zpow_zero, one_mul]
  obtain ⟨h1, h2⟩ := h (Jordan.dir p.1) p.2
  refine ⟨Jordan.dir p.1 ^ (m : ℤ) * p.2 ^ (-k), Jordan.dir p.1 ^ (-b) * p.2 ^ a, Prod.ext ?_ ?_⟩
  · rw [point, h1, Jordan.norm_mul_dir hp]
  · rw [point, ← zpow_natCast _ m, h2]

/-- The coordinates of a point off the core are unique. -/
theorem point_inj (hdet : a * m - k * b = 1) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    {y y' t t' : Circle} :
    point a b k m ρ y t = point a b k m ρ' y' t' ↔ ρ = ρ' ∧ y = y' ∧ t = t' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩
  have h1 : ρ = ρ' := by
    rw [← norm_point (a := a) (b := b) (k := k) (m := m) hρ.le y t, h, norm_point hρ'.le]
  subst h1
  have h2 : y = y' := by
    have := congrArg (tubeProj k m) h
    rw [tubeProj_point hdet, tubeProj_point hdet] at this
    exact Circle.ext (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')) this)
  subst h2
  refine ⟨rfl, rfl, ?_⟩
  have h3 : y ^ a * t ^ k = y ^ a * t' ^ k :=
    Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (congrArg Prod.fst h))
  have h4 : y ^ b * t ^ m = y ^ b * t' ^ m := congrArg Prod.snd h
  have h5 := mul_left_cancel h3
  have h6 := mul_left_cancel h4
  have h7 : t / t' = 1 := eq_one_of_zpow_eq_one (p := k) (q := m)
    ⟨-b, a, by linear_combination hdet⟩ (by rw [div_zpow, h5, div_self'])
    (by rw [zpow_natCast, div_pow, h6, div_self'])
  exact div_eq_one.1 h7

/-- A tube whose fibres are those of a projection lies over the values of the projection. -/
theorem isTubeOver_of_rel {M B : Type*} [TopologicalSpace M] {Ψ : M → B} {φ : ℂ × Circle → M}
    (hφ : IsOpenEmbedding φ) (hk : IsCoprime k (m : ℤ)) (hm : m ≠ 0)
    (h : ∀ p x, Ψ (φ p) = Ψ x ↔ ∃ θ, x = φ (tubeAct k m θ p)) :
    IsTubeOver Ψ k m φ fun ζ => Ψ (φ (Function.surjInv (tubeProj_surjective (p := k) hm) ζ)) := by
  have hs := Function.surjInv_eq (tubeProj_surjective (p := k) hm)
  refine ⟨hφ, hk, hm, fun ζ ζ' he => ?_, fun p => ?_, fun x ζ he => ?_⟩
  · obtain ⟨θ, hθ⟩ := (h _ _).1 he
    rw [← hs ζ, ← hs ζ', hφ.injective hθ, tubeProj_tubeAct]
  · obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff hk hm).1 (hs (tubeProj k m p)).symm
    exact (h _ _).2 ⟨θ, congrArg φ hθ⟩
  · obtain ⟨θ, rfl⟩ := (h _ _).1 he.symm
    exact mem_range_self _

/-- The map `F` makes `X` the solid torus with its boundary folded by the involution that turns the
base by a half turn and inverts the fibre. -/
structure IsFolding {X : Type*} [TopologicalSpace X] (a b k : ℤ) (m : ℕ) (F : ℂ × Circle → X) :
    Prop where
  /-- The map is continuous. -/
  continuous : Continuous F
  /-- The solid torus covers the space. -/
  exists_eq : ∀ x, ∃ p : ℂ × Circle, ‖p.1‖ ≤ 1 ∧ F p = x
  /-- Only points of the boundary are identified. -/
  eq_iff : ∀ p q : ℂ × Circle, ‖p.1‖ ≤ 1 → ‖q.1‖ ≤ 1 →
    (F p = F q ↔ p = q ∨ ∃ y t, p = point a b k m 1 y t ∧ q = point a b k m 1 (-y) t⁻¹)

/-- The value of the projection to the base, the closed disc with opposite points of its boundary
identified. -/
def baseValue (k : ℤ) (m : ℕ) (p : ℂ × Circle) : ℂ × ℂ :=
  (tubeProj k m p ^ 2, (1 - ‖tubeProj k m p‖ ^ 2 : ℝ) * tubeProj k m p)

/-- Two points have the same value when their projections agree or are opposite points of the
boundary. -/
theorem baseValue_eq_iff {p q : ℂ × Circle} : baseValue k m p = baseValue k m q ↔
    tubeProj k m p = tubeProj k m q ∨
      ‖tubeProj k m p‖ = 1 ∧ tubeProj k m q = -tubeProj k m p := by
  rw [baseValue, baseValue, Prod.mk.injEq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact Or.inl h
    · rw [h, norm_neg] at h'
      by_cases h0 : tubeProj k m q = 0
      · exact Or.inl (by rw [h, h0, neg_zero])
      · have h1 : ((1 - ‖tubeProj k m q‖ ^ 2 : ℝ) : ℂ) * tubeProj k m q = 0 := by
          linear_combination -h' / 2
        have h2 := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h0)
        refine Or.inr ⟨?_, by rw [h, neg_neg]⟩
        rw [h, norm_neg, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
        linarith
  · rintro (h | ⟨h, h'⟩)
    · rw [h]
      exact ⟨Or.inl rfl, rfl⟩
    · rw [h', norm_neg, h]
      exact ⟨Or.inr (neg_neg _).symm, by simp⟩

namespace IsFolding

variable {X : Type*} [TopologicalSpace X] {F : ℂ × Circle → X} (hF : IsFolding a b k m F)
include hF

/-- The projection to the base. -/
def proj (x : X) : ℂ × ℂ := baseValue k m (hF.exists_eq x).choose

/-- The projection of a point of the solid torus. -/
theorem proj_apply (hdet : a * m - k * b = 1) {p : ℂ × Circle} (hp : ‖p.1‖ ≤ 1) :
    hF.proj (F p) = baseValue k m p := by
  obtain ⟨h1, h2⟩ := (hF.exists_eq (F p)).choose_spec
  rw [proj]
  set q := (hF.exists_eq (F p)).choose
  rcases (hF.eq_iff q p h1 hp).1 h2 with h | ⟨y, t, hq, hp'⟩
  · rw [h]
  · rw [baseValue_eq_iff, hq, hp', tubeProj_point hdet, tubeProj_point hdet]
    exact Or.inr (by simp [Circle.norm_coe])

/-- **The tube around the core.** -/
theorem isTubeOver_core [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (hdet : a * m - k * b = 1)
    (hm : m ≠ 0) : ∃ j, IsTubeOver hF.proj k m (fun p => F (discMap 0 1 p.1, p.2)) j := by
  have hn : ∀ z, ‖discMap 0 1 z‖ < 1 := fun z => by
    simpa using discMap_mem_ball 0 one_pos z
  have hc := isOpenEmbedding_discMap 0 one_pos
  have hk : IsCoprime k (m : ℤ) := ⟨-b, a, by linear_combination hdet⟩
  refine ⟨_, isTubeOver_of_rel (φ := fun p => F (discMap 0 1 p.1, p.2))
    (isOpenEmbedding_of_injective (hF.continuous.comp
      ((hc.continuous.comp continuous_fst).prodMk continuous_snd)) fun p q h => ?_) hk hm
    fun p x => ?_⟩
  · rcases (hF.eq_iff _ _ (hn _).le (hn _).le).1 h with h | ⟨y, t, h, -⟩
    · exact Prod.ext (hc.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    · refine absurd (congrArg (fun p : ℂ × Circle => ‖p.1‖) h) ?_
      rw [norm_point zero_le_one]
      exact (hn _).ne
  · have hact : ∀ θ, tubeAct k m θ (discMap 0 1 p.1, p.2) =
        (discMap 0 1 (tubeAct k m θ p).1, (tubeAct k m θ p).2) := fun θ =>
      Prod.ext (discMap_mul (mul_zero _) _).symm rfl
    obtain ⟨q, hq, rfl⟩ := hF.exists_eq x
    rw [hF.proj_apply hdet (p := (discMap 0 1 p.1, p.2)) (hn _).le, hF.proj_apply hdet hq,
      baseValue_eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · obtain ⟨θ, rfl⟩ := (tubeProj_eq_iff hk hm).1 h
        exact ⟨θ, congrArg F (hact θ)⟩
      · rw [norm_tubeProj] at h
        exact absurd h (pow_lt_one₀ (norm_nonneg _) (hn _) hm).ne
    · rintro ⟨θ, h⟩
      rw [← hact] at h
      rcases (hF.eq_iff _ _ hq (by
        rw [tubeAct, norm_mul, Circle.norm_coe, one_mul]
        exact (hn _).le)).1 h with h | ⟨y, t, h1, h2⟩
      · rw [h, tubeProj_tubeAct]
        exact Or.inl rfl
      · refine absurd (congrArg (fun p : ℂ × Circle => ‖p.1‖) h2) ?_
        rw [norm_point zero_le_one, tubeAct, norm_mul, Circle.norm_coe, one_mul]
        exact (hn _).ne

/-- The point of the space at the height `x` over the folded boundary, on the fibre `y` of the
boundary and at the place `t` of this fibre. -/
def bandPoint (a b k : ℤ) (m : ℕ) (F : ℂ × Circle → X) (x : ℝ) (y t : Circle) : X :=
  if 0 ≤ x then F (point a b k m (1 + |x|)⁻¹ y t) else F (point a b k m (1 + |x|)⁻¹ (-y) t⁻¹)

omit hF in
/-- The distance of a point off the core from the core. -/
theorem norm_inv_le_one (x : ℝ) : (1 + |x|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)

/-- Points of opposite heights. -/
theorem bandPoint_neg (x : ℝ) (y t : Circle) :
    bandPoint a b k m F (-x) (-y) t⁻¹ = bandPoint a b k m F x y t := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [bandPoint, if_pos (by linarith), bandPoint, if_neg (by linarith), abs_neg]
  · rw [bandPoint, if_pos (by simp), bandPoint, if_pos le_rfl]
    simp only [neg_zero, abs_zero, add_zero, inv_one]
    exact ((hF.eq_iff _ _ (norm_point zero_le_one _ _).le (norm_point zero_le_one _ _).le).2
      (Or.inr ⟨y, t, rfl, rfl⟩)).symm
  · rw [bandPoint, if_neg (by linarith), bandPoint, if_pos h.le, abs_neg, neg_neg, inv_inv]

/-- The coordinates of a point off the core are unique up to the folding. -/
theorem bandPoint_eq_iff (hdet : a * m - k * b = 1) {x x' : ℝ} {y y' t t' : Circle} :
    bandPoint a b k m F x y t = bandPoint a b k m F x' y' t' ↔
      (x' = x ∧ y' = y ∧ t' = t) ∨ (x' = -x ∧ y' = -y ∧ t' = t⁻¹) := by
  have hpos : ∀ x : ℝ, 0 < (1 + |x|)⁻¹ := fun x => by positivity
  -- both points over the same side
  have key : ∀ {x x' : ℝ} {y y' t t' : Circle}, 0 ≤ x → 0 ≤ x' →
      (bandPoint a b k m F x y t = bandPoint a b k m F x' y' t' ↔
        (x' = x ∧ y' = y ∧ t' = t) ∨ (x' = -x ∧ y' = -y ∧ t' = t⁻¹)) := by
    intro x x' y y' t t' hx hx'
    rw [bandPoint, if_pos hx, bandPoint, if_pos hx', hF.eq_iff _ _
      (by rw [norm_point (hpos _).le]; exact norm_inv_le_one _)
      (by rw [norm_point (hpos _).le]; exact norm_inv_le_one _), point_inj hdet (hpos _) (hpos _)]
    refine or_congr ?_ ?_
    · rw [inv_inj, add_right_inj, abs_of_nonneg hx, abs_of_nonneg hx']
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩
    · simp only [point_inj hdet (hpos _) one_pos, inv_eq_one, add_eq_left, abs_eq_zero]
      constructor
      · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        exact ⟨neg_zero.symm, rfl, rfl⟩
      · rintro ⟨h1, rfl, rfl⟩
        exact ⟨y, t, ⟨by linarith, rfl, rfl⟩, by linarith, rfl, rfl⟩
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 x' with hx' | hx'
  · exact key hx hx'
  · rw [← hF.bandPoint_neg x', key hx (by linarith), or_comm]
    simp [neg_eq_iff_eq_neg, inv_eq_iff_eq_inv]
  · rw [← hF.bandPoint_neg x, key (by linarith) hx', or_comm, neg_neg, neg_neg, inv_inv]
  · rw [← hF.bandPoint_neg x', ← hF.bandPoint_neg x, key (by linarith) (by linarith)]
    simp [neg_eq_iff_eq_neg, inv_eq_iff_eq_inv]

/-- The points off the core depend continuously on their coordinates. -/
theorem continuous_bandPoint : Continuous fun p : ℝ × Circle × Circle =>
    bandPoint a b k m F p.1 p.2.1 p.2.2 := by
  have h0 : Continuous fun p : ℝ × Circle × Circle => (1 + |p.1|)⁻¹ :=
    .inv₀ (continuous_const.add continuous_fst.abs) fun p => by positivity
  have h : Continuous fun p : ℝ × Circle × Circle => point a b k m (1 + |p.1|)⁻¹ p.2.1 p.2.2 :=
    continuous_point.comp (h0.prodMk continuous_snd)
  refine Continuous.if_le (hF.continuous.comp h) (hF.continuous.comp (h.comp
    (continuous_fst.prodMk ((continuous_neg.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd).inv)))) continuous_const continuous_fst ?_
  rintro ⟨x, y, t⟩ hx
  obtain rfl : 0 = x := hx
  have := hF.bandPoint_neg 0 y t
  rw [bandPoint, if_pos (by simp), bandPoint, if_pos le_rfl, neg_zero] at this
  exact this.symm

/-- The points with the same projection as a point off the core. -/
theorem proj_bandPoint_eq_iff (hdet : a * m - k * b = 1) (hm : m ≠ 0) {x : ℝ} {y t : Circle}
    {z : X} : hF.proj (bandPoint a b k m F x y t) = hF.proj z ↔
      ∃ t', z = bandPoint a b k m F x y t' := by
  have hk : IsCoprime k (m : ℤ) := ⟨-b, a, by linear_combination hdet⟩
  have key : ∀ {x : ℝ} {y t : Circle}, 0 ≤ x → (hF.proj (bandPoint a b k m F x y t) = hF.proj z ↔
      ∃ t', z = bandPoint a b k m F x y t') := by
    intro x y t hx
    have hpos : 0 < (1 + |x|)⁻¹ := by positivity
    have hle : ∀ y t, ‖(point a b k m (1 + |x|)⁻¹ y t).1‖ ≤ 1 := fun y t => by
      rw [norm_point hpos.le]
      exact norm_inv_le_one x
    obtain ⟨q, hq, rfl⟩ := hF.exists_eq z
    simp only [bandPoint, if_pos hx]
    rw [hF.proj_apply hdet (hle y t), hF.proj_apply hdet hq, baseValue_eq_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff hk hm).1 h
        exact ⟨θ * t, by rw [hθ, tubeAct_point]⟩
      · rw [norm_tubeProj, norm_point hpos.le, pow_eq_one_iff_of_nonneg hpos.le hm] at h1
        rw [h1] at h2 ⊢
        have h3 : tubeProj k m (point a b k m 1 (-y) 1) = tubeProj k m q := by
          rw [h2, tubeProj_point hdet, tubeProj_point hdet]
          simp
        obtain ⟨θ, hθ⟩ := (tubeProj_eq_iff hk hm).1 h3
        rw [tubeAct_point] at hθ
        refine ⟨(θ * 1)⁻¹, ?_⟩
        rw [hθ]
        exact ((hF.eq_iff _ _ (norm_point zero_le_one _ _).le (norm_point zero_le_one _ _).le).2
          (Or.inr ⟨_, _, rfl, by rw [inv_inv]⟩)).symm
    · rintro ⟨t', h⟩
      rcases (hF.eq_iff _ _ hq (hle y t')).1 h with rfl | ⟨y₁, t₁, rfl, h2⟩
      · exact Or.inl (by rw [tubeProj_point hdet, tubeProj_point hdet])
      · rw [point_inj hdet hpos one_pos] at h2
        obtain ⟨h3, rfl, rfl⟩ := h2
        rw [h3, tubeProj_point hdet, tubeProj_point hdet]
        exact Or.inr (by simp [Circle.norm_coe])
  rcases le_total 0 x with hx | hx
  · exact key hx
  · rw [← hF.bandPoint_neg, key (by linarith)]
    exact ⟨fun ⟨t', h⟩ => ⟨t'⁻¹, by rw [h, ← hF.bandPoint_neg x, inv_inv]⟩,
      fun ⟨t', h⟩ => ⟨t'⁻¹, by rw [h, ← hF.bandPoint_neg x]⟩⟩

/-- The points of the half circle around `c`. -/
def halfCircle (c : Circle) (s : ℝ) : Circle := c * Circle.exp (Real.arctan s)

omit hF in
/-- The half circle does not meet its opposite. -/
theorem halfCircle_ne_neg (c : Circle) (s s' : ℝ) : halfCircle c s' ≠ -halfCircle c s := by
  intro h
  rw [halfCircle, halfCircle, ← mul_neg, mul_right_inj] at h
  have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.neg_re] at h1
  linarith [Real.cos_arctan_pos s, Real.cos_arctan_pos s']

omit hF in
/-- The points of the half circle are different. -/
theorem halfCircle_injective (c : Circle) : Function.Injective (halfCircle c) := by
  intro s s' h
  have h1 := congrArg (fun z : Circle => Complex.arg z) (mul_left_cancel h)
  have h2 : ∀ s, Complex.arg (Circle.exp (Real.arctan s)) = Real.arctan s := fun s =>
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two s, Real.pi_pos])
  simp only [h2] at h1
  exact Real.arctan_injective h1

/-- **The tubes off the core.** -/
theorem isTubeOver_band [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (hdet : a * m - k * b = 1)
    (hm : m ≠ 0) (x : ℝ) (c : Circle) : ∃ j, IsTubeOver hF.proj 0 1 (fun p : ℂ × Circle =>
      bandPoint a b k m F (x + p.1.re) (halfCircle c p.1.im) p.2) j := by
  refine ⟨_, isTubeOver_of_rel (φ := fun p : ℂ × Circle =>
      bandPoint a b k m F (x + p.1.re) (halfCircle c p.1.im) p.2)
    (isOpenEmbedding_of_injective (hF.continuous_bandPoint.comp ((continuous_const.add
      (Complex.continuous_re.comp continuous_fst)).prodMk ((continuous_const.mul
        (Circle.exp.continuous.comp (Real.continuous_arctan.comp
          (Complex.continuous_im.comp continuous_fst)))).prodMk continuous_snd))) fun p q h => ?_)
    (by simpa using isCoprime_one_right) one_ne_zero fun p z => ?_⟩
  · rcases (hF.bandPoint_eq_iff hdet).1 h with ⟨h1, h2, h3⟩ | ⟨-, h2, -⟩
    · exact Prod.ext (Complex.ext (add_left_cancel h1).symm (halfCircle_injective c h2).symm)
        h3.symm
    · exact absurd h2 (halfCircle_ne_neg c _ _)
  · rw [hF.proj_bandPoint_eq_iff hdet hm]
    constructor
    · rintro ⟨t', rfl⟩
      exact ⟨t' / p.2, by simp [tubeAct]⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨θ * p.2, by simp [tubeAct]⟩

/-- The points off the core are those of the tubes off the core. -/
theorem exists_bandPoint_eq (hdet : a * m - k * b = 1) (z : X) :
    (∃ w, z = F (0, w)) ∨ ∃ x y t, z = bandPoint a b k m F x y t := by
  obtain ⟨⟨u, w⟩, hq, rfl⟩ := hF.exists_eq z
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl ⟨w, rfl⟩
  · obtain ⟨y, t, h⟩ := exists_eq_point (a := a) (b := b) (k := k) (m := m) hdet (u, w) hu
    have h1 : 1 ≤ ‖u‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 hu)).2 hq
    refine Or.inr ⟨‖u‖⁻¹ - 1, y, t, ?_⟩
    rw [bandPoint, if_pos (by linarith), abs_of_nonneg (by linarith), add_sub_cancel, inv_inv, ← h]

/-- **The fibration of a folded solid torus.**  Only the core may be exceptional. -/
theorem exists_seifertFibration [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (hdet : a * m - k * b = 1) (hm : m ≠ 0) (hX : IsOrientableManifold X) :
    ∃ S : SeifertFibration X, S.regularPartᶜ.Subsingleton := by
  obtain ⟨j, hj⟩ := hF.isTubeOver_core hdet hm
  have hcore : ∀ w, hF.proj (F (0, w)) = j 0 := fun w => by
    have := hj.apply_eq (0, w)
    rwa [(tubeProj_eq_zero_iff hm).2 rfl, discMap_zero] at this
  have hband : ∀ x y t, bandPoint a b k m F x y t = bandPoint a b k m F (x + (0 : ℂ).re)
      (halfCircle y (0 : ℂ).im) t := fun x y t => by simp [halfCircle]
  let S := SeifertFibration.ofLocalModels hX (Setoid.ker hF.proj) fun z => by
    rcases hF.exists_bandPoint_eq hdet z with ⟨w, rfl⟩ | ⟨x, y, t, rfl⟩
    · exact hj.exists_nhds (hcore w)
    · obtain ⟨j', hj'⟩ := hF.isTubeOver_band hdet hm x y
      refine hj'.exists_nhds ?_
      have := hj'.apply_eq (0, t)
      rwa [(tubeProj_eq_zero_iff one_ne_zero).2 rfl, ← hband] at this
  have hS : S.fibres = Setoid.ker hF.proj := rfl
  refine ⟨S, fun b hb b' hb' => ?_⟩
  have hreg : ∀ b ∈ S.regularPartᶜ, ∃ w, S.fibreMk (F (0, w)) = b := by
    intro b hb
    obtain ⟨z, rfl⟩ := S.fibreMk_surjective b
    rcases hF.exists_bandPoint_eq hdet z with ⟨w, rfl⟩ | ⟨x, y, t, rfl⟩
    · exact ⟨w, rfl⟩
    · obtain ⟨j', hj'⟩ := hF.isTubeOver_band hdet hm x y
      have := (hj'.isTube hS).mem_regularPart (0, t)
      rw [← hband] at this
      exact absurd this hb
  obtain ⟨w, rfl⟩ := hreg b hb
  obtain ⟨w', rfl⟩ := hreg b' hb'
  exact Quotient.sound ((hcore w).trans (hcore w').symm)

end IsFolding

/-- The sign of a power of `-1` with exponent `1` or `-1`. -/
theorem neg_zpow_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (y : Circle) : (-y) ^ ε = -y ^ ε := by
  rcases hε with rfl | rfl
  · rw [zpow_one, zpow_one]
  · rw [zpow_neg_one, zpow_neg_one, inv_neg]

/-- **The solid torus in a prism manifold.** The Seifert manifold over the sphere with the slopes
`1/2`, `-1/2` and `r ≠ 0` is a solid torus with folded boundary. -/
theorem exists_isFolding {r : ℚ} (hr : r ≠ 0) {M : Type*} [TopologicalSpace M]
    (h : IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] M) :
    ∃ (a b k : ℤ) (m : ℕ) (F : ℂ × Circle → M), a * m - k * b = 1 ∧ m ≠ 0 ∧
      IsFolding a b k m F := by
  obtain ⟨ε, hε, hm⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε * r.num = r.num.natAbs := by
    rcases lt_or_gt_of_ne (Rat.num_ne_zero.2 hr) with h | h
    · exact ⟨-1, Or.inr rfl, by rw [Int.natCast_natAbs, abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [Int.natCast_natAbs, abs_of_pos h]; ring⟩
  obtain ⟨a', k, hak⟩ : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 r.reduced
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  let a := a' * ε
  let b : ℤ := -r.den
  set m := r.num.natAbs with hmdef
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have hdet : a * m - k * b = 1 := by
    rw [← hm]
    linear_combination hak + a' * r.num * hεε
  have hle : ∀ p : Circle × Circle, (point a b k m 1 p.1 p.2).1 ∈ closedBall (0 : ℂ) 1 := fun p =>
    mem_closedBall_zero_iff.2 (norm_point zero_le_one _ _).le
  have hJ : Continuous fun p : Circle × Circle => point a b k m 1 p.1 p.2 :=
    continuous_point.comp (continuous_const.prodMk continuous_id)
  obtain ⟨X, _, _, f, hf, hk⟩ := CrosscapFilling.exists_selfGluing
    (V := closedBall (0 : ℂ) 1 × Circle) (J := fun p : Circle × Circle =>
      (⟨(point a b k m 1 p.1 p.2).1, hle p⟩, (point a b k m 1 p.1 p.2).2))
    ((hJ.fst.subtype_mk _).prodMk hJ.snd)
    (fun p q h => by
      obtain ⟨-, h1, h2⟩ := (point_inj hdet one_pos one_pos).1
        (Prod.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h)
          (congrArg Prod.snd h :))
      exact Prod.ext h1 h2) (σ := fun p => (-p.1, p.2⁻¹)) (by fun_prop) fun p => by simp
  let F : ℂ × Circle → X := fun p =>
    f (⟨AlexanderTrick.radial p.1, AlexanderTrick.radial_mem p.1⟩, p.2)
  have hFf : ∀ p : ℂ × Circle, ∀ hp : ‖p.1‖ ≤ 1,
      F p = f (⟨p.1, mem_closedBall_zero_iff.2 hp⟩, p.2) :=
    fun p hp => congrArg f (Prod.ext (Subtype.ext (AlexanderTrick.radial_of_norm_le hp)) rfl)
  have hF : IsFolding a b k m F := by
    refine ⟨hf.continuous.comp (((AlexanderTrick.continuous_radial.comp
      continuous_fst).subtype_mk _).prodMk continuous_snd), fun x => ?_, fun p q hp hq => ?_⟩
    · obtain ⟨y, rfl⟩ := hf.surjective x
      have hy := mem_closedBall_zero_iff.1 y.1.2
      exact ⟨(y.1, y.2), hy, hFf _ hy⟩
    · rw [hFf p hp, hFf q hq, hk]
      refine or_congr ?_ ⟨?_, ?_⟩
      · simp [Prod.ext_iff]
      · rintro ⟨c, h1, h2⟩
        simp only [Prod.ext_iff, Subtype.ext_iff] at h1 h2
        exact ⟨c.1, c.2, Prod.ext h1.1 h1.2, Prod.ext h2.1 h2.2⟩
      · rintro ⟨y, t, rfl, rfl⟩
        exact ⟨(y, t), rfl, rfl⟩
  have hX : IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] X := by
    have hdist : ∀ x : Ann, 1 / 2 ≤ (15 - 4 * ‖(x : ℂ)‖) / 14 ∧ (15 - 4 * ‖(x : ℂ)‖) / 14 ≤ 1 :=
      fun x => by
        have := PantsFilling.mem_ann.1 x.2
        constructor <;> linarith
    have hpos : ∀ x : Ann, 0 < (15 - 4 * ‖(x : ℂ)‖) / 14 := fun x =>
      one_half_pos.trans_le (hdist x).1
    have hGle : ∀ x : Ann × Circle,
        ‖(point a b k m ((15 - 4 * ‖(x.1 : ℂ)‖) / 14) (dir x.1 ^ ε) x.2).1‖ ≤ 1 := fun x => by
      rw [norm_point (hpos x.1).le]
      exact (hdist x.1).2
    have hgle : ∀ x : closedBall (0 : ℂ) 1 × Circle, ‖((1 / 2 : ℂ) * x.1, x.2).1‖ ≤ 1 / 2 :=
      fun x => by
        have := mem_closedBall_zero_iff.1 x.1.2
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        linarith
    have hdir : ∀ x y : Ann, dir (y : ℂ) = dir x → ‖(y : ℂ)‖ = ‖(x : ℂ)‖ → (y : ℂ) = x :=
      fun x y h1 h2 => by
        rw [← Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero y),
          ← Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero x), h1, h2]
    let G : Ann × Circle → X := fun x =>
      F (point a b k m ((15 - 4 * ‖(x.1 : ℂ)‖) / 14) (dir x.1 ^ ε) x.2)
    let g : closedBall (0 : ℂ) 1 × Circle → X := fun x => F ((1 / 2 : ℂ) * x.1, x.2)
    have hεy : ∀ y : Circle, (y ^ ε) ^ ε = y := fun y => by rw [← zpow_mul, hεε, zpow_one]
    -- the points of the outer and of the inner part
    have hGr : ∀ p : ℂ × Circle, 1 / 2 ≤ ‖p.1‖ → ‖p.1‖ ≤ 1 →
        ∃ x : Ann × Circle, ‖(x.1 : ℂ)‖ = (15 - 14 * ‖p.1‖) / 4 ∧ G x = F p := by
      intro p h1 h2
      obtain ⟨y, t, h⟩ := exists_eq_point (a := a) (b := b) (k := k) (m := m) hdet p
        (norm_pos_iff.1 (one_half_pos.trans_le h1))
      have hn : ‖((((15 - 14 * ‖p.1‖) / 4 : ℝ) : ℂ) * (y ^ ε : Circle))‖ =
          (15 - 14 * ‖p.1‖) / 4 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      refine ⟨(⟨(((15 - 14 * ‖p.1‖) / 4 : ℝ) : ℂ) * (y ^ ε : Circle),
        PantsFilling.mem_ann.2 (by rw [hn]; constructor <;> linarith)⟩, t), hn, ?_⟩
      simp only [G]
      rw [hn, Jordan.dir_ofReal_mul (by linarith), hεy]
      conv_rhs => rw [h]
      congr 2
      ring
    have hgr : ∀ p : ℂ × Circle, ‖p.1‖ ≤ 1 / 2 →
        ∃ x : closedBall (0 : ℂ) 1 × Circle, ‖(x.1 : ℂ)‖ = 2 * ‖p.1‖ ∧ g x = F p := fun p h => by
      have hn : ‖2 * p.1‖ = 2 * ‖p.1‖ := by rw [norm_mul, Complex.norm_ofNat]
      refine ⟨(⟨2 * p.1, mem_closedBall_zero_iff.2 (by rw [hn]; linarith)⟩, p.2), hn, ?_⟩
      exact congrArg F (Prod.ext (by simp) rfl)
    have hFg : ∀ (p : ℂ × Circle) (x : closedBall (0 : ℂ) 1 × Circle), ‖p.1‖ ≤ 1 →
        (F p = g x ↔ p = ((1 / 2 : ℂ) * x.1, x.2)) := fun p x hp => by
      refine (hF.eq_iff _ _ hp ((hgle x).trans one_half_lt_one.le)).trans (or_iff_left ?_)
      rintro ⟨y, t, -, h⟩
      have h1 := hgle x
      rw [h, norm_point zero_le_one] at h1
      linarith
    refine CrosscapFilling.isSeifertManifold_sphere (G := G) (g := g) ?_ (fun x y => ?_) ?_ ?_ ?_ ?_
      fun u x h1 h2 => ?_
    · refine hF.continuous.comp (continuous_point.comp (.prodMk ?_ (.prodMk (.zpow ?_ ε)
        continuous_snd)))
      · fun_prop
      · exact Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x =>
          AnnulusOuterFilling.ne_zero x.1
    · simp only [G]
      rw [hF.eq_iff _ _ (hGle x) (hGle y), point_inj hdet (hpos _) (hpos _)]
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 := congrArg (fun y => y ^ ε) h2
        simp only [hεy] at h4
        exact Prod.ext (Subtype.ext (hdir _ _ h4 (by linarith))) h3
      · rintro rfl
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨y', t, h1, h2⟩
        rw [point_inj hdet (hpos _) one_pos] at h1 h2
        obtain ⟨h3, rfl, rfl⟩ := h1
        obtain ⟨h4, h5, h6⟩ := h2
        refine ⟨by linarith, ?_, h6⟩
        rw [← neg_zpow_sign hε] at h5
        have h7 := congrArg (fun y => y ^ ε) h5
        simp only [hεy] at h7
        rw [← Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero y.1), h7,
          show ‖(y.1 : ℂ)‖ = ‖(x.1 : ℂ)‖ by linarith, Circle.coe_neg, mul_neg,
          Jordan.norm_mul_dir (AnnulusOuterFilling.ne_zero x.1)]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨dir x.1 ^ ε, x.2, ?_, ?_⟩
        · rw [h1]
          norm_num
        · rw [h2, h3, norm_neg, h1, TwistedProduct.dir_neg (AnnulusOuterFilling.ne_zero x.1),
            neg_zpow_sign hε]
          norm_num
    · refine Continuous.isClosedEmbedding (hF.continuous.comp (by fun_prop)) fun x y h => ?_
      have h1 := (hFg _ y ((hgle x).trans one_half_lt_one.le)).1 h
      exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Prod.fst h1)))
        (congrArg Prod.snd h1 :)
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨p, hp, rfl⟩ := hF.exists_eq z
      rcases le_total (1 / 2) ‖p.1‖ with h1 | h1
      · obtain ⟨x, -, hx⟩ := hGr p h1 hp
        exact Or.inl ⟨x, hx⟩
      · obtain ⟨x, -, hx⟩ := hgr p h1
        exact Or.inr ⟨x, hx⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, rfl⟩, w, hw⟩
        refine ⟨x, ?_, rfl⟩
        have h1 := hgle w
        rw [← (hFg _ w (hGle x)).1 hw.symm, norm_point (hpos _).le] at h1
        have := (PantsFilling.mem_ann.1 x.1.2).1
        rw [mem_ofPred_eq]
        linarith
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, -, hw⟩ := hgr (point a b k m ((15 - 4 * ‖(x.1 : ℂ)‖) / 14) (dir x.1 ^ ε) x.2) (by
          rw [norm_point (hpos _).le, show ‖(x.1 : ℂ)‖ = 2 from hx]
          norm_num)
        exact ⟨⟨x, rfl⟩, w, hw⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        have h1 : ‖((1 / 2 : ℂ) * w.1, w.2).1‖ = 1 / 2 := by
          rw [norm_mul, show ‖(w.1 : ℂ)‖ = 1 from hw]
          norm_num
        obtain ⟨x, hx, h2⟩ := hGr _ h1.ge (h1.trans_le one_half_lt_one.le)
        refine ⟨x, ?_, h2⟩
        rw [mem_ofPred_eq, hx, h1]
        norm_num
      · rintro _ ⟨x, hx, rfl⟩
        have h1 : ‖(point a b k m ((15 - 4 * ‖(x.1 : ℂ)‖) / 14) (dir x.1 ^ ε) x.2).1‖ = 1 / 2 := by
          rw [norm_point (hpos _).le, show ‖(x.1 : ℂ)‖ = 2 from hx]
          norm_num
        obtain ⟨w, hw, h2⟩ := hgr _ h1.le
        refine ⟨w, ?_, h2⟩
        rw [mem_ofPred_eq, hw, h1]
        norm_num
    · have h3 : ‖(x.1 : ℂ)‖ = 2 := by
        rw [h1, norm_mul, Circle.norm_coe, Complex.norm_ofNat, mul_one]
      have h4 : dir x.1 = u ^ r.num := by
        rw [h1, ← Complex.ofReal_ofNat, Jordan.dir_ofReal_mul two_pos]
      simp only [G, g]
      rw [h3, h4, h2, ← zpow_mul, mul_comm r.num, hm, point, ← zpow_natCast u r.den, ← zpow_mul,
        ← zpow_mul, ← zpow_mul, ← zpow_natCast (u ^ (r.den : ℤ)), ← zpow_mul, ← zpow_add,
        ← zpow_add, show (m : ℤ) * a + r.den * k = 1 by linear_combination hdet,
        show (m : ℤ) * b + r.den * m = 0 by ring, zpow_one, zpow_zero]
      norm_num [solidTorusMeridian]
  obtain ⟨e⟩ := (CrosscapFilling.iff_nonempty_homeomorph hX).1 h
  refine ⟨a, b, k, m, e ∘ F, hdet, hm0, e.continuous.comp hF.continuous, fun x => ?_,
    fun p q hp hq => e.injective.eq_iff.trans (hF.eq_iff p q hp hq)⟩
  obtain ⟨p, hp, h⟩ := hF.exists_eq (e.symm x)
  exact ⟨p, hp, by rw [Function.comp_apply, h, e.apply_symm_apply]⟩

/-- **The second fibration of a prism manifold.** The Seifert manifold over the sphere with the
slopes `1/2`, `-1/2` and `r ≠ 0` has a fibration with at most one exceptional fibre. -/
theorem exists_seifertFibration {r : ℚ} (hr : r ≠ 0) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : IsOrientableManifold M)
    (h : IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] M) :
    ∃ S : SeifertFibration M, S.regularPartᶜ.Subsingleton := by
  obtain ⟨a, b, k, m, F, hdet, hm, hF⟩ := exists_isFolding hr h
  exact hF.exists_seifertFibration hdet hm hM

end FurtherTheory.PrismFibration
