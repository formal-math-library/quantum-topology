/-
The genus one Heegaard diagram of the lens space `L(p, q)` with `p` squares.
-/
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.HeegaardFloer.LensSquares
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Manifold3.LensSpace
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The standard diagram of `L(p, q)`

The Clifford torus of the unit sphere of `ℂ²` is invariant under the rotation by
`(exp (2πi/p), exp (2πiq/p))`. Measured in units of `2π/p`, two pairs of angles give one point of
its image in `L(p, q)` exactly when they differ by integers `(k, l)` with `l ≡ q k` modulo `p`.
The images of the meridians of the two solid tori are the lines with integral second and first
angle; for `q` a unit modulo `p` they cross at the `p` points `(k, 0)` and cut the torus into the
`p` unit squares `(k, k + 1) × (0, 1)`, and the upper circle runs from `(k, 0)` to `(k + α, 0)`
with `α q ≡ -1`.

## Main result

* `HeegaardFloer.LensTorus.isHeegaardDiagram`: the images of the two solid tori and of their
  meridians form a Heegaard diagram.
-/

open Set Complex Topology
open scoped Real

noncomputable section

namespace HeegaardFloer

namespace LensTorus

open Manifold3

variable {p : ℕ} [NeZero p] {q : ℤ}

/-- The point `(u, v) / √2` of the Clifford torus of the unit sphere of `ℂ²`. -/
def sphereTorusPoint (u v : Circle) : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk ((u : ℂ) / (√2 : ℝ)) ((v : ℂ) / (√2 : ℝ)) (by
    rw [norm_div, norm_div, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
    norm_num)

/-- The point of the Clifford torus depends continuously on the two circle coordinates. -/
theorem continuous_sphereTorusPoint :
    Continuous fun w : Circle × Circle => sphereTorusPoint w.1 w.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact (continuous_subtype_val.comp continuous_fst).div_const _
  · exact (continuous_subtype_val.comp continuous_snd).div_const _

omit [NeZero p] in
/-- The fibres of the projection onto `L(p, q)`. -/
theorem mk_eq_iff (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q x = LensSpace.mk p q y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  Quotient.eq

omit [NeZero p] in
/-- The projection onto `L(p, q)` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'

/-- The lens space `L(p, q)` is Hausdorff. -/
theorem t2Space_lensSpace : T2Space (LensSpace p q) :=
  ComplexSphere.t2Space_of_cyclic isQuotientMap_mk (Circle.exp_two_pi_div_pow_self p)
    (NeZero.pos p) (mk_eq_iff (p := p) (q := q))

/-- The point of the image of the Clifford torus with the angles `z.re`, `z.im` in units of
`2π/p`. -/
def point (p : ℕ) (q : ℤ) (z : ℂ) : LensSpace p q :=
  LensSpace.mk p q (sphereTorusPoint (Circle.exp (z.re * (2 * π / p)))
    (Circle.exp (z.im * (2 * π / p))))

omit [NeZero p] in
/-- The point depends continuously on the angles. -/
theorem continuous_point : Continuous (point p q) :=
  isQuotientMap_mk.continuous.comp (continuous_sphereTorusPoint.comp
    ((Circle.exp.continuous.comp (continuous_re.mul continuous_const)).prodMk
      (Circle.exp.continuous.comp (continuous_im.mul continuous_const))))

/-- Two pairs of angles give one point exactly when they differ by integers that agree modulo
`p`. -/
theorem point_eq_iff {z z' : ℂ} : point p q z' = point p q z ↔
    ∃ k l : ℤ, (p : ℤ) ∣ l - q * k ∧ z'.re = z.re + k ∧ z'.im = z.im + l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hpi := Real.pi_pos
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hstep : ∀ (j : ℤ) (x x' : ℝ),
      ((Circle.exp (x' * (2 * π / p)) : Circle) : ℂ) / (√2 : ℝ) =
          ((Circle.exp (2 * π / p) ^ j : Circle) : ℂ) *
            (((Circle.exp (x * (2 * π / p)) : Circle) : ℂ) / (√2 : ℝ)) ↔
        ∃ m : ℤ, x' = x + j + m * p := by
    intro j x x'
    rw [← mul_div_assoc ((Circle.exp (2 * π / p) ^ j : Circle) : ℂ), div_left_inj' h2,
      ← Circle.coe_mul, ← Circle.exp_zsmul,
      ← Circle.exp_add, Circle.coe_inj, Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    rw [zsmul_eq_mul]
    constructor
    · intro h
      field_simp at h
      nlinarith [h]
    · rintro rfl
      field_simp
      ring
  rw [point, point, eq_comm, mk_eq_iff]
  constructor
  · rintro ⟨j, hx, hy⟩
    obtain ⟨m, hm⟩ := (hstep j z.re z'.re).1 hx
    obtain ⟨n, hn⟩ := (hstep (q * j) z.im z'.im).1 hy
    exact ⟨j + m * p, q * j + n * p, ⟨n - q * m, by ring⟩, by push_cast; linarith,
      by push_cast at hn ⊢; linarith⟩
  · rintro ⟨k, l, ⟨n, hn⟩, hk, hl⟩
    refine ⟨k, (hstep k z.re z'.re).2 ⟨0, by push_cast; linarith⟩,
      (hstep (q * k) z.im z'.im).2 ⟨n, ?_⟩⟩
    have hn' : (l : ℝ) = q * k + p * n := by exact_mod_cast eq_add_of_sub_eq' hn
    rw [hl, hn']
    push_cast
    ring

omit [NeZero p] in
/-- Integral steps of the second angle: for `q` coprime to `p` each agrees with a step of the
first one. -/
theorem exists_dvd_sub_mul (hq : IsCoprime (p : ℤ) q) (l : ℤ) : ∃ k : ℤ, (p : ℤ) ∣ l - q * k := by
  obtain ⟨a, b, hab⟩ := hq
  exact ⟨b * l, a * l, by linear_combination -l * hab⟩

/-- The image of the solid torus `|z| ≤ |w|` in `L(p, q)`. -/
def lowerPiece (p : ℕ) (q : ℤ) : Set (LensSpace p q) :=
  LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
    ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}

/-- The image of the solid torus `|w| ≤ |z|` in `L(p, q)`. -/
def upperPiece (p : ℕ) (q : ℤ) : Set (LensSpace p q) :=
  LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
    ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}

omit [NeZero p] in
/-- Membership in the image of `|z| ≤ |w|` is read on any representative. -/
theorem mk_mem_lowerPiece_iff (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q x ∈ lowerPiece p q ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨h0, h1⟩ := ComplexSphere.norm_eq_of_cyclic (mk_eq_iff (p := p) (q := q)) hyx
    rw [h0, h1]
    exact hy
  · exact fun h => ⟨x, h, rfl⟩

omit [NeZero p] in
/-- Membership in the image of `|w| ≤ |z|` is read on any representative. -/
theorem mk_mem_upperPiece_iff (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q x ∈ upperPiece p q ↔
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ :=
  ComplexSphere.mem_image_setOf_norm_le_iff (mk_eq_iff (p := p) (q := q)) x

/-- The two pieces form a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting [T2Space (LensSpace p q)] (hq : IsCoprime (p : ℤ) q) :
    IsHeegaardSplitting 1 (lowerPiece p q) (upperPiece p q) := by
  rw [lowerPiece, upperPiece]
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p (NeZero.ne p)
  obtain ⟨f, hf⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_frontier
    (isQuotientMap_mk (p := p) (q := q)) hζ (NeZero.ne p) hq mk_eq_iff
  obtain ⟨e₂, he₂⟩ := ComplexSphere.exists_homeomorph_solidTorus_swap_frontier
    (isQuotientMap_mk (p := p) (q := q)) hζ (NeZero.ne p) hq mk_eq_iff
  exact ⟨ComplexSphere.image_union_image_eq_univ isQuotientMap_mk.surjective,
    ⟨e₁.trans f.symm, fun P => (he₁ P).trans (.symm (.trans (hf _)
      (by dsimp only [Homeomorph.trans_apply]; rw [f.apply_symm_apply])))⟩,
    ⟨e₂.trans f.symm, fun P => (he₂ P).trans (.symm (.trans (hf _)
      (by dsimp only [Homeomorph.trans_apply]; rw [f.apply_symm_apply])))⟩⟩

omit [NeZero p] in
/-- A point of the Clifford torus goes to the common part of the two pieces. -/
theorem mk_sphereTorusPoint_mem (u v : Circle) :
    LensSpace.mk p q (sphereTorusPoint u v) ∈ lowerPiece p q ∩ upperPiece p q := by
  constructor
  · rw [mk_mem_lowerPiece_iff]
    simp [sphereTorusPoint, ComplexSphere.mk_zero, ComplexSphere.mk_one, Circle.norm_coe]
  · rw [mk_mem_upperPiece_iff]
    simp [sphereTorusPoint, ComplexSphere.mk_zero, ComplexSphere.mk_one, Circle.norm_coe]

omit [NeZero p] in
/-- The points of the angle coordinates lie on the torus. -/
theorem point_mem (z : ℂ) : point p q z ∈ lowerPiece p q ∩ upperPiece p q :=
  mk_sphereTorusPoint_mem _ _

/-- A point of the circle is the exponential of an angle in units of `2π/p` of absolute value at
most `p`. -/
theorem exists_angle (u : Circle) :
    ∃ x ∈ Icc (-(p : ℝ)) p, Circle.exp (x * (2 * π / p)) = u := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have hpi := Real.pi_pos
  have h1 := neg_pi_lt_arg (u : ℂ)
  have h2 := arg_le_pi (u : ℂ)
  refine ⟨arg (u : ℂ) * (p / (2 * π)), ⟨?_, ?_⟩, ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · rw [mul_assoc, div_mul_div_cancel₀ (by positivity), div_self hp.ne', mul_one, Circle.exp_arg]

/-- Every point of the torus has angles in `[-p, p]`. -/
theorem exists_point_eq {y : LensSpace p q} (hy : y ∈ lowerPiece p q ∩ upperPiece p q) :
    ∃ z ∈ Icc (-(p : ℝ)) p ×ℂ Icc (-(p : ℝ)) p, point p q z = y := by
  obtain ⟨x, rfl⟩ := isQuotientMap_mk.surjective y
  have h := le_antisymm ((mk_mem_lowerPiece_iff x).1 hy.1) ((mk_mem_upperPiece_iff x).1 hy.2)
  have hs := ComplexSphere.norm_sq_add x
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hn : ∀ i : Fin 2, ‖((√2 : ℝ) : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) i‖ = 1 := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.le]
    refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one] <;> rw [h] at * <;> linarith
  obtain ⟨a, ha, hau⟩ := exists_angle (p := p) ⟨_, mem_sphere_zero_iff_norm.2 (hn 0)⟩
  obtain ⟨b, hb, hbv⟩ := exists_angle (p := p) ⟨_, mem_sphere_zero_iff_norm.2 (hn 1)⟩
  refine ⟨⟨a, b⟩, ⟨ha, hb⟩, ?_⟩
  change LensSpace.mk p q (sphereTorusPoint (Circle.exp (a * (2 * π / p)))
    (Circle.exp (b * (2 * π / p)))) = _
  rw [hau, hbv]
  congr 1
  apply ComplexSphere.ext
  · simp [sphereTorusPoint, ComplexSphere.mk_zero, h2.ne']
  · simp [sphereTorusPoint, ComplexSphere.mk_one, h2.ne']

/-- The angle coordinates are an open map onto the torus. -/
theorem isOpenMap_point [T2Space (LensSpace p q)] :
    IsOpenMap fun z : ℂ =>
      (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q)) := by
  have hfc : Continuous fun z : ℂ =>
      (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q)) :=
    continuous_point.subtype_mk _
  have hK : IsCompact (Icc (-(p : ℝ)) p ×ℂ Icc (-(p : ℝ)) p) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have : CompactSpace ↥(Icc (-(p : ℝ)) p ×ℂ Icc (-(p : ℝ)) p) := isCompact_iff_compactSpace.1 hK
  have hq : IsQuotientMap ((fun z : ℂ =>
      (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q))) ∘
        (Subtype.val : ↥(Icc (-(p : ℝ)) p ×ℂ Icc (-(p : ℝ)) p) → ℂ)) :=
    (hfc.comp continuous_subtype_val).isClosedMap.isQuotientMap
      (hfc.comp continuous_subtype_val) fun y => by
        obtain ⟨z, hz, h⟩ := exists_point_eq y.2
        exact ⟨⟨z, hz⟩, Subtype.ext h⟩
  have hq' := IsQuotientMap.of_comp continuous_subtype_val hfc hq
  intro U hU
  rw [← hq'.isOpen_preimage]
  have h1 : (fun z : ℂ => (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q))) ⁻¹'
      ((fun z : ℂ => (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q))) '' U) =
      ⋃ (k : ℤ) (l : ℤ) (_ : (p : ℤ) ∣ l - q * k), (fun z : ℂ => z + (⟨k, l⟩ : ℂ)) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z', hz', h⟩
      obtain ⟨k, l, hkl, hk, hl⟩ := point_eq_iff.1 (Subtype.ext_iff.1 h)
      refine ⟨k, l, hkl, ?_⟩
      have h2 : z + (⟨k, l⟩ : ℂ) = z' := Complex.ext hk.symm hl.symm
      rwa [h2]
    · rintro ⟨k, l, hkl, h⟩
      exact ⟨_, h, Subtype.ext (point_eq_iff.2 ⟨k, l, hkl, rfl, rfl⟩)⟩
  rw [h1]
  exact isOpen_iUnion fun k => isOpen_iUnion fun l => isOpen_iUnion fun _ =>
    hU.preimage (continuous_id.add continuous_const)

/-- An integer of absolute value less than one is zero. -/
theorem int_eq_zero_of_lt {x : ℝ} {k : ℤ} (h : x = k) (h1 : -1 < x) (h2 : x < 1) : k = 0 := by
  subst h
  have h3 : -1 < k := by exact_mod_cast h1
  have h4 : k < 1 := by exact_mod_cast h2
  omega

/-- Angles are determined by the point within a window of width less than one. -/
theorem eq_of_point_eq {z z' : ℂ} (h : point p q z' = point p q z) (h1 : |z'.re - z.re| < 1)
    (h2 : |z'.im - z.im| < 1) : z' = z := by
  obtain ⟨k, l, -, hk, hl⟩ := point_eq_iff.1 h
  rw [abs_lt] at h1 h2
  have e1 := int_eq_zero_of_lt (x := (z'.re - z.re)) (k := k) (by linarith) h1.1 h1.2
  have e2 := int_eq_zero_of_lt (x := (z'.im - z.im)) (k := l) (by linarith) h2.1 h2.2
  subst e1 e2
  exact Complex.ext (by simpa using hk) (by simpa using hl)

/-- An injective piece of the angle plane embeds into the torus as an open subset. -/
theorem isOpenEmbedding_point [T2Space (LensSpace p q)] {Q : Set ℂ} (hQ : IsOpen Q)
    (hinj : InjOn (point p q) Q) :
    IsOpenEmbedding fun z : Q =>
      (⟨point p q z, point_mem z⟩ : ↥(lowerPiece p q ∩ upperPiece p q)) :=
  .of_continuous_injective_isOpenMap
    ((continuous_point.comp continuous_subtype_val).subtype_mk _)
    (fun z w h => Subtype.ext (hinj z.2 w.2 (congrArg Subtype.val h)))
    (isOpenMap_point.comp hQ.isOpenMap_subtype_val)

/-! ### The two circles -/

/-- The meridian `u ↦ (u, 1) / √2` of the piece `|z| ≤ |w|`, in `L(p, q)`. -/
def lower (p : ℕ) (q : ℤ) (_ : Fin 1) (u : Circle) : LensSpace p q :=
  LensSpace.mk p q (sphereTorusPoint u 1)

/-- The meridian `u ↦ (1, u) / √2` of the piece `|w| ≤ |z|`, in `L(p, q)`. -/
def upper (p : ℕ) (q : ℤ) (_ : Fin 1) (u : Circle) : LensSpace p q :=
  LensSpace.mk p q (sphereTorusPoint 1 u)

/-- The lower circle in angle coordinates: the second angle is an integer. -/
theorem point_mem_range_lower (hq : IsCoprime (p : ℤ) q) {z : ℂ} :
    point p q z ∈ range (Function.uncurry (lower p q)) ↔ ∃ l : ℤ, z.im = l := by
  have hr : range (Function.uncurry (lower p q)) = range fun x : ℝ => point p q x := by
    ext y
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      obtain ⟨a, -, ha⟩ := exists_angle (p := p) u
      exact ⟨a, by simp [point, lower, ha]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(0, Circle.exp (x * (2 * π / p))), by simp [point, lower]⟩
  rw [hr]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, l, -, -, hl⟩ := point_eq_iff.1 hx
    rw [ofReal_im] at hl
    exact ⟨-l, by push_cast; linarith⟩
  · rintro ⟨l, hl⟩
    obtain ⟨k, hk⟩ := exists_dvd_sub_mul hq (-l)
    refine ⟨z.re + k, point_eq_iff.2 ⟨k, -l, hk, ?_, ?_⟩⟩
    · rw [ofReal_re]
    · rw [ofReal_im, hl]
      push_cast
      ring

/-- The upper circle in angle coordinates: the first angle is an integer. -/
theorem point_mem_range_upper {z : ℂ} :
    point p q z ∈ range (Function.uncurry (upper p q)) ↔ ∃ k : ℤ, z.re = k := by
  have hr : range (Function.uncurry (upper p q)) = range fun y : ℝ => point p q (y * I) := by
    ext y
    constructor
    · rintro ⟨⟨i, u⟩, rfl⟩
      obtain ⟨a, -, ha⟩ := exists_angle (p := p) u
      exact ⟨a, by simp [point, upper, ha]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(0, Circle.exp (x * (2 * π / p))), by simp [point, upper]⟩
  rw [hr]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, l, -, hk, -⟩ := point_eq_iff.1 hx
    rw [re_ofReal_mul, I_re, mul_zero] at hk
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨z.im + (q * -k : ℤ), point_eq_iff.2 ⟨-k, q * -k, by simp, ?_, ?_⟩⟩
    · rw [re_ofReal_mul, I_re, mul_zero, hk]
      push_cast
      ring
    · rw [im_ofReal_mul, I_im, mul_one]

/-- The meridian discs of the two pieces. -/
def discPoint (z : Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk ((z : ℂ) / (√2 : ℝ)) ((√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) (by
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by nlinarith [norm_nonneg (z : ℂ)])]
    ring)

/-- A point of the meridian disc satisfies `|z| ≤ |w|`, with equality exactly on the boundary. -/
theorem norm_discPoint (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(discPoint z : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(discPoint z : EuclideanSpace ℂ (Fin 2)) 1‖ ∧
      (‖(discPoint z : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
          ‖(discPoint z : EuclideanSpace ℂ (Fin 2)) 0‖ ↔ ‖(z : ℂ)‖ = 1) := by
  have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hs := ComplexSphere.norm_sq_add (discPoint z)
  have h0 : ‖(discPoint z : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 = ‖(z : ℂ)‖ ^ 2 / 2 := by
    rw [discPoint, ComplexSphere.mk_zero, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt zero_le_two]
  refine ⟨?_, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    nlinarith [norm_nonneg (z : ℂ)]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor
    · intro h
      nlinarith [norm_nonneg (z : ℂ)]
    · intro h
      rw [h] at h0
      nlinarith

/-- The meridian disc is continuous, bounded by the meridian, and meets no orbit twice. -/
theorem continuous_discPoint : Continuous discPoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_subtype_val.div_const _
  · exact continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))

omit [NeZero p] in
/-- Two points of the meridian disc in one orbit are equal. -/
theorem discPoint_eq_of_mk_eq (hq : IsCoprime (p : ℤ) q) {z z' : Metric.closedBall (0 : ℂ) 1}
    (h : LensSpace.mk p q (discPoint z) = LensSpace.mk p q (discPoint z') ∨
      LensSpace.mk p q (ComplexSphere.swap (discPoint z)) =
        LensSpace.mk p q (ComplexSphere.swap (discPoint z'))) : z = z' := by
  rw [mk_eq_iff, mk_eq_iff] at h
  have hpow : Circle.exp (2 * π / p) ^ (p : ℤ) = 1 := by
    rw [zpow_natCast]; exact Circle.exp_two_pi_div_pow_self p
  obtain ⟨a, b, hab, hk0, hk1⟩ : ∃ a b : Circle, (b = 1 → a = 1) ∧
      (discPoint z' : EuclideanSpace ℂ (Fin 2)) 0 =
          a * (discPoint z : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (discPoint z' : EuclideanSpace ℂ (Fin 2)) 1 =
          b * (discPoint z : EuclideanSpace ℂ (Fin 2)) 1 := by
    rcases h with ⟨k, e0, e1⟩ | ⟨k, e0, e1⟩
    · refine ⟨_, _, fun hb => ?_, e0, e1⟩
      obtain ⟨u, v, huv⟩ := hq
      rw [show k = p * (u * k) + q * k * v by linear_combination -k * huv, zpow_add,
        zpow_mul, hpow, one_zpow, one_mul, zpow_mul, hb, one_zpow]
    · simp only [ComplexSphere.swap_zero, ComplexSphere.swap_one] at e0 e1
      refine ⟨_, _, fun hb => ?_, e1, e0⟩
      rw [mul_comm q k, zpow_mul, hb, one_zpow]
  simp only [discPoint, ComplexSphere.mk_zero, ComplexSphere.mk_one] at hk0 hk1
  have hpos : ∀ z : Metric.closedBall (0 : ℂ) 1, 0 < √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z =>
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg (z : ℂ), mem_closedBall_zero_iff.1 z.2])
  have hn := congrArg norm hk1
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le] at hn
  rw [hn] at hk1
  have hone : (a : ℂ) = 1 := by
    rw [hab (Circle.ext ((mul_eq_right₀ (ofReal_ne_zero.2 (hpos z).ne')).1 hk1.symm)),
      Circle.coe_one]
  rw [hone, one_mul, div_left_inj' (ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne')] at hk0
  exact Subtype.ext hk0.symm

/-- On the unit circle the meridian disc is the meridian. -/
theorem discPoint_eq (z : Metric.closedBall (0 : ℂ) 1) (u : Circle) (h : (z : ℂ) = u) :
    discPoint z = sphereTorusPoint u 1 ∧
      ComplexSphere.swap (discPoint z) = sphereTorusPoint 1 u := by
  have h1 : (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ) = 1 / √2 := by
    rw [h, Circle.norm_coe, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  have e : discPoint z = sphereTorusPoint u 1 := by
    apply ComplexSphere.ext
    · simp [discPoint, sphereTorusPoint, ComplexSphere.mk_zero, h]
    · simp [discPoint, sphereTorusPoint, ComplexSphere.mk_one, h1]
  refine ⟨e, ?_⟩
  rw [e]
  apply ComplexSphere.ext <;> simp [sphereTorusPoint, ComplexSphere.mk_zero, ComplexSphere.mk_one]

/-- The images of the two solid tori with the images of their meridians form a Heegaard diagram
of genus one. -/
theorem isHeegaardDiagram [T2Space (LensSpace p q)] (hq : IsCoprime (p : ℤ) q) :
    IsHeegaardDiagram 1 (lowerPiece p q) (upperPiece p q) (lower p q) (upper p q) := by
  have hrl : ∀ i, range (lower p q i) = range (Function.uncurry (lower p q)) := fun i => by
    ext y
    exact ⟨fun ⟨u, h⟩ => ⟨(i, u), h⟩, fun ⟨⟨j, u⟩, h⟩ => ⟨u, h⟩⟩
  have hru : ∀ i, range (upper p q i) = range (Function.uncurry (upper p q)) := fun i => by
    ext y
    exact ⟨fun ⟨u, h⟩ => ⟨(i, u), h⟩, fun ⟨⟨j, u⟩, h⟩ => ⟨u, h⟩⟩
  let s : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hl : ∀ i u, lower p q i u = LensSpace.mk p q (discPoint (s u)) := fun i u => by
    rw [(discPoint_eq (s u) u rfl).1]; rfl
  have hu : ∀ i u, upper p q i u = LensSpace.mk p q (ComplexSphere.swap (discPoint (s u))) :=
    fun i u => by rw [(discPoint_eq (s u) u rfl).2]; rfl
  have hs : Function.Injective s := fun u v h => Circle.ext
    (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) h)
  have hc := isQuotientMap_mk (p := p) (q := q) |>.continuous
  have hd1 : IsEmbedding fun z => LensSpace.mk p q (discPoint z) :=
    ((hc.comp continuous_discPoint).isClosedEmbedding
      fun z z' h => discPoint_eq_of_mk_eq hq (Or.inl h)).isEmbedding
  have hd2 : IsEmbedding fun z => LensSpace.mk p q (ComplexSphere.swap (discPoint z)) :=
    ((hc.comp (ComplexSphere.swap.continuous.comp continuous_discPoint)).isClosedEmbedding
      fun z z' h => discPoint_eq_of_mk_eq hq (Or.inr h)).isEmbedding
  have hse : IsEmbedding s := (s.continuous.isClosedEmbedding hs).isEmbedding
  refine ⟨isHeegaardSplitting hq, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
    fun i => ⟨_, hd1, ?_, fun z => ?_, fun z u h => ?_⟩,
    fun i => ⟨_, hd2, ?_, fun z => ?_, fun z u h => ?_⟩, ?_, ?_⟩
  · rw [funext (hl i)]; exact hd1.comp hse
  · rw [funext (hu i)]; exact hd2.comp hse
  · rintro _ ⟨u, rfl⟩; exact mk_sphereTorusPoint_mem _ _
  · rintro _ ⟨u, rfl⟩; exact mk_sphereTorusPoint_mem _ _
  · rintro _ ⟨z, rfl⟩; exact (mk_mem_lowerPiece_iff _).2 (norm_discPoint z).1
  · rw [mk_mem_upperPiece_iff]; exact (norm_discPoint z).2
  · rw [(discPoint_eq z u h).1]; rfl
  · rintro _ ⟨z, rfl⟩
    refine (mk_mem_upperPiece_iff _).2 ?_
    simpa using (norm_discPoint z).1
  · rw [mk_mem_lowerPiece_iff]; simpa using (norm_discPoint z).2
  · rw [(discPoint_eq z u h).2]; rfl
  · have h : (lowerPiece p q ∩ upperPiece p q) \ ⋃ i, range (lower p q i) =
        point p q '' (univ ×ℂ Ioo 0 1) := by
      rw [show (⋃ i, range (lower p q i)) = range (Function.uncurry (lower p q)) by
        simp [hrl, iUnion_const]]
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        obtain ⟨z, -, rfl⟩ := exists_point_eq hy
        rw [point_mem_range_lower hq] at hy'
        obtain ⟨k, hk⟩ := exists_dvd_sub_mul hq (-⌊z.im⌋)
        refine ⟨⟨z.re + k, Int.fract z.im⟩, ⟨mem_univ _, ?_, Int.fract_lt_one _⟩,
          point_eq_iff.2 ⟨k, -⌊z.im⌋, hk, rfl, ?_⟩⟩
        · refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => hy' ⟨⌊z.im⌋, ?_⟩
          linarith [Int.self_sub_floor z.im]
        · push_cast; linarith [Int.self_sub_floor z.im]
      · rintro ⟨z, ⟨-, h1, h2⟩, rfl⟩
        refine ⟨point_mem z, fun h => ?_⟩
        obtain ⟨l, hl⟩ := (point_mem_range_lower hq).1 h
        have := int_eq_zero_of_lt hl (by linarith) h2
        subst this
        simp [hl] at h1
    rw [h]
    refine IsConnected.image (s := (univ : Set ℝ) ×ℂ Ioo 0 1)
      ⟨⟨⟨0, 1 / 2⟩, mem_univ _, by norm_num, by norm_num⟩, ?_⟩ _
      continuous_point.continuousOn
    have hS : (univ : Set ℝ) ×ℂ Ioo 0 1 = {z : ℂ | 0 < z.im} ∩ {z | z.im < 1} := by
      ext z; simp [mem_reProdIm]
    rw [hS]
    exact ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt 1)).isPreconnected
  · have h : (lowerPiece p q ∩ upperPiece p q) \ ⋃ i, range (upper p q i) =
        point p q '' (Ioo 0 1 ×ℂ univ) := by
      rw [show (⋃ i, range (upper p q i)) = range (Function.uncurry (upper p q)) by
        simp [hru, iUnion_const]]
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        obtain ⟨z, -, rfl⟩ := exists_point_eq hy
        rw [point_mem_range_upper] at hy'
        refine ⟨⟨Int.fract z.re, z.im - q * ⌊z.re⌋⟩, ⟨⟨?_, Int.fract_lt_one _⟩, mem_univ _⟩,
          point_eq_iff.2 ⟨-⌊z.re⌋, q * -⌊z.re⌋, by simp, ?_, by push_cast; ring⟩⟩
        · refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => hy' ⟨⌊z.re⌋, ?_⟩
          linarith [Int.self_sub_floor z.re]
        · push_cast; linarith [Int.self_sub_floor z.re]
      · rintro ⟨z, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        refine ⟨point_mem z, fun h => ?_⟩
        obtain ⟨l, hl⟩ := point_mem_range_upper.1 h
        have := int_eq_zero_of_lt hl (by linarith) h2
        subst this
        simp [hl] at h1
    rw [h]
    refine IsConnected.image (s := Ioo 0 1 ×ℂ (univ : Set ℝ))
      ⟨⟨⟨1 / 2, 0⟩, ⟨by norm_num, by norm_num⟩, mem_univ _⟩, ?_⟩ _
      continuous_point.continuousOn
    have hS : Ioo 0 1 ×ℂ (univ : Set ℝ) = {z : ℂ | 0 < z.re} ∩ {z | z.re < 1} := by
      ext z; simp [mem_reProdIm]
    rw [hS]
    exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected

end LensTorus

end HeegaardFloer

end
