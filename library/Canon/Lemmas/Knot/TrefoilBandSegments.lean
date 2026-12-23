/-
The exterior of the trefoil inside the Clifford torus as an interval bundle over a Möbius band.
-/
import Canon.Lemmas.Knot.TorusLinkBand
import Canon.Lemmas.Knot.TrefoilCliffordCollar
import Canon.Lemmas.Knot.TrefoilInnerTorus
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Manifold3.TubularBoundary

/-!
# An interval bundle in the exterior of the trefoil

The trefoil `T(2, 3)` bounds the band `Knot.torusLinkBand 3` with three half twists, which lies in
the solid torus `|z₁| ≤ |z₂|` of the 3-sphere.  This file shows that the part of the solid torus in
the exterior of the trefoil is an interval bundle over the band, and that the end points of the
fibres make up the *cabling annulus*, the part of the Clifford torus `|z₁| = |z₂|` in the exterior.

In the double cover `Knot.TrefoilBand.fold` of the solid torus by `D² × S¹`, the exterior consists
of the vertical chords `re w = c`, `|c| ≤ cut`, of the discs `D² × {u}`.  These chords are the
fibres.  Their middles are the points of the band, and their end points are those of the annulus.
As the cover takes the same value at `(w, u)` and `(-w, -u)`, each fibre is covered by two chords,
in opposite directions.

## Main definitions and results

* `Knot.TrefoilBand.sweep`: the fibres.
* `Knot.TrefoilBand.sweep_eq_iff`: every fibre is covered twice.
* `Knot.TrefoilBand.isTubularBoundary_torusLinkBand`: the cabling annulus is the boundary of a
  tubular neighbourhood of the band.
-/

open Set Metric Real Topology unitInterval

noncomputable section

namespace Knot.TrefoilBand

open TorusKnotTube

/-- The real part of the vertical chord of the disc at the position `a` across the band. -/
def abscissa (a : I) : ℝ := cut * (2 * a - 1)

/-- The chords end at the lines `|re w| = cut`. -/
theorem abs_abscissa_le (a : I) : |abscissa a| ≤ cut := by
  unfold abscissa
  rw [abs_mul, abs_of_pos cut_pos]
  refine mul_le_of_le_one_right cut_pos.le (abs_le.2 ⟨?_, ?_⟩)
  · linarith [a.2.1]
  · linarith [a.2.2]

/-- The chords have positive length. -/
theorem abscissa_sq_lt (a : I) : 0 < 1 - abscissa a ^ 2 := by
  have h := (abs_abscissa_le a).trans_lt cut_lt_one
  have := (sq_lt_one_iff_abs_lt_one _).2 h
  linarith

/-- The point at the height `sin θ` on the vertical chord at the position `a`; the end points of the
chord are at `θ = ±π/2` and its middle is at `θ = 0`. -/
def discPoint (a : I) (θ : ℝ) : Disc :=
  ⟨⟨abscissa a, sin θ * √(1 - abscissa a ^ 2)⟩, by
    have h := abscissa_sq_lt a
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    have h1 := Real.sq_sqrt h.le
    have h2 := Real.sin_sq_le_one θ
    nlinarith⟩

/-- The real part of a point of a chord. -/
@[simp] theorem discPoint_re (a : I) (θ : ℝ) : (discPoint a θ : ℂ).re = abscissa a := rfl

/-- The imaginary part of a point of a chord. -/
@[simp] theorem discPoint_im (a : I) (θ : ℝ) :
    (discPoint a θ : ℂ).im = sin θ * √(1 - abscissa a ^ 2) := rfl

/-- The squared norm of a point of a chord. -/
theorem sq_norm_discPoint (a : I) (θ : ℝ) :
    ‖(discPoint a θ : ℂ)‖ ^ 2 = 1 - cos θ ^ 2 * (1 - abscissa a ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, discPoint_re, discPoint_im]
  have h1 := Real.sq_sqrt (abscissa_sq_lt a).le
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : sin θ * √(1 - abscissa a ^ 2) * (sin θ * √(1 - abscissa a ^ 2)) =
    sin θ ^ 2 * √(1 - abscissa a ^ 2) ^ 2 := by ring
  rw [h3, h1]
  linear_combination (1 - abscissa a ^ 2) * h2

/-- The points of the chords depend continuously on the chord and the height. -/
theorem continuous_discPoint : Continuous fun p : I × ℝ => discPoint p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : I × ℝ => abscissa p.1 := by unfold abscissa; fun_prop
  have h2 : Continuous fun p : I × ℝ => sin p.2 * √(1 - abscissa p.1 ^ 2) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h.prodMk h2)

/-- The greatest common divisor of `2` and `3` is `1`. -/
theorem gcd_two_three : Int.gcd 2 3 = 1 := by decide

/-- The exterior of the zero-framed tube of the trefoil. -/
abbrev Exterior : Type := ↥(tube 2 3 gcd_two_three (-(2 * 3))).exterior

/-- The part of the Clifford torus in the exterior of the trefoil. -/
abbrev annulus : Set Exterior := Subtype.val ⁻¹' cliffordTorus

/-- The segment of the exterior of the trefoil given by a chord: `sweep ((u, a), θ)` is the point at
the height `sin θ` on the chord at the position `a` of the disc `D² × {u}`. -/
def sweep (p : (Circle × I) × ℝ) : Exterior :=
  ⟨fold (discPoint p.1.2 p.2, p.1.1),
    (fold_mem_exterior_iff gcd_two_three _ _ _).2 (abs_abscissa_le p.1.2)⟩

/-- The segments depend continuously on their parameters. -/
theorem continuous_sweep : Continuous sweep := by
  unfold sweep
  refine Continuous.subtype_mk (continuous_fold.comp ?_) _
  exact (continuous_discPoint.comp (by fun_prop : Continuous fun p : (Circle × I) × ℝ =>
    (p.1.2, p.2))).prodMk (by fun_prop)

/-- The same segment run through in the opposite direction: `D² × S¹` covers the solid torus twice,
and the other chord over the same segment is found at `(-u, 1 - a)`. -/
def flip (y : Circle × I) : Circle × I := (-y.1, σ y.2)

/-- Turning the segments round is continuous. -/
theorem continuous_flip : Continuous flip := by unfold flip; fun_prop

/-- Turning the segments round has no fixed point. -/
theorem flip_ne (y : Circle × I) : flip y ≠ y := fun hy => by
  have h1 : -(y.1 : ℂ) = y.1 := congrArg (fun z : Circle × I => (z.1 : ℂ)) hy
  exact Circle.coe_ne_zero y.1 (CharZero.neg_eq_self_iff.1 h1)

/-- Turning a segment round twice gives it back. -/
theorem flip_flip (y : Circle × I) : flip (flip y) = y := by simp [flip]

/-- The opposite position has the opposite real part. -/
theorem abscissa_symm (a : I) : abscissa (σ a) = -abscissa a := by
  unfold abscissa
  rw [unitInterval.coe_symm_eq]
  ring

/-- Different positions have different chords. -/
theorem abscissa_injective : Function.Injective abscissa := fun a b hab => by
  unfold abscissa at hab
  have := mul_left_cancel₀ cut_pos.ne' hab
  exact Subtype.ext (by linarith)

/-- **The segments are disjoint**, and each of them occurs twice, once in each direction. -/
theorem sweep_eq_iff {y y' : Circle × I} {θ θ' : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2))
    (hθ' : θ' ∈ Icc (-(π / 2)) (π / 2)) :
    sweep (y, θ) = sweep (y', θ') ↔ (y' = y ∧ θ' = θ) ∨ (y' = flip y ∧ θ' = -θ) := by
  have key : ∀ {a b : I} {θ θ' : ℝ}, θ ∈ Icc (-(π / 2)) (π / 2) → θ' ∈ Icc (-(π / 2)) (π / 2) →
      discPoint a θ = discPoint b θ' → a = b ∧ θ = θ' := by
    intro a b θ θ' hθ hθ' hab
    have h1 : a = b := abscissa_injective (congrArg (fun w : Disc => (w : ℂ).re) hab)
    subst h1
    refine ⟨rfl, Real.injOn_sin hθ hθ' ?_⟩
    have h2 : sin θ * √(1 - abscissa a ^ 2) = sin θ' * √(1 - abscissa a ^ 2) :=
      congrArg (fun w : Disc => (w : ℂ).im) hab
    exact mul_right_cancel₀ (Real.sqrt_pos.2 (abscissa_sq_lt a)).ne' h2
  have hneg : ∀ (a : I) (θ : ℝ), -discPoint a θ = discPoint (σ a) (-θ) := fun a θ => by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · show -abscissa a = abscissa (σ a)
      rw [abscissa_symm]
    · show -(sin θ * √(1 - abscissa a ^ 2)) = sin (-θ) * √(1 - abscissa (σ a) ^ 2)
      rw [abscissa_symm, Real.sin_neg, neg_sq, neg_mul]
  have hθn : -θ ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  obtain ⟨u, a⟩ := y
  obtain ⟨u', a'⟩ := y'
  rw [Subtype.ext_iff]
  show fold (discPoint a θ, u) = fold (discPoint a' θ', u') ↔ _
  rw [fold_eq_iff, hneg]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := key hθ' hθ h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := key hθ' hθn h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨rfl, rfl⟩

/-- The map from `D² × S¹` has its values in the solid torus `|z₁| ≤ |z₂|`. -/
theorem fold_sq_add_sq_le (p : Disc × Circle) : (fold p).1 0 ^ 2 + (fold p).1 1 ^ 2 ≤ 1 / 2 := by
  rw [fold_sq_add_sq]
  have h1 := stretch_mul_le_one ⟨norm_nonneg (p.1 : ℂ), norm_le_one p.1⟩
  have h2 := pow_le_one₀ (mul_nonneg (stretch_pos ‖(p.1 : ℂ)‖).le (norm_nonneg _)) h1 (n := 2)
  linarith

/-- The boundary of `D² × S¹` goes to the Clifford torus, and nothing else does. -/
theorem fold_sq_add_sq_eq_iff (p : Disc × Circle) :
    (fold p).1 0 ^ 2 + (fold p).1 1 ^ 2 = 1 / 2 ↔ ‖(p.1 : ℂ)‖ = 1 := by
  rw [fold_sq_add_sq]
  have h0 := mul_nonneg (stretch_pos ‖(p.1 : ℂ)‖).le (norm_nonneg (p.1 : ℂ))
  constructor
  · intro h1
    have h2 : stretch ‖(p.1 : ℂ)‖ * ‖(p.1 : ℂ)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg h0 two_ne_zero).1 (by linarith)
    refine strictMonoOn_profile.injOn ⟨norm_nonneg _, norm_le_one p.1⟩ ⟨zero_le_one, le_rfl⟩ ?_
    show stretch ‖(p.1 : ℂ)‖ * ‖(p.1 : ℂ)‖ = stretch 1 * 1
    rw [h2, stretch_one, mul_one]
  · intro h1
    rw [h1, stretch_one]
    norm_num

/-- The segments meet the Clifford torus in their end points. -/
theorem sweep_sq_eq_iff (y : Circle × I) (θ : ℝ) :
    (sweep (y, θ)).1.1 0 ^ 2 + (sweep (y, θ)).1.1 1 ^ 2 = 1 / 2 ↔ cos θ = 0 := by
  have h1 := sq_norm_discPoint y.2 θ
  have h2 := abscissa_sq_lt y.2
  refine (fold_sq_add_sq_eq_iff _).trans ⟨fun h3 => ?_, fun h3 => ?_⟩
  · have h3' : ‖(discPoint y.2 θ : ℂ)‖ = 1 := h3
    rw [h3', one_pow] at h1
    have h4 : cos θ ^ 2 * (1 - abscissa y.2 ^ 2) = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_right h2.ne')
  · rw [h3, zero_pow two_ne_zero, zero_mul, sub_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- **The segments fill the solid torus** `|z₁| ≤ |z₂|`, up to the tube of the trefoil. -/
theorem exists_sweep_eq {x : Exterior} (hx : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≤ 1 / 2) :
    ∃ y : Circle × I, ∃ θ ∈ Icc (-(π / 2)) (π / 2), sweep (y, θ) = x := by
  obtain ⟨⟨w, u⟩, hw⟩ := exists_fold_eq hx
  have hre : |(w : ℂ).re| ≤ cut :=
    (fold_mem_exterior_iff gcd_two_three _ w u).1 (by rw [hw]; exact x.2)
  have hre' := abs_le.1 hre
  have hc := cut_pos
  have ha : ((w : ℂ).re / cut + 1) / 2 ∈ I := by
    have h1 : (w : ℂ).re / cut ≤ 1 := (div_le_one hc).2 hre'.2
    have h2 : -1 ≤ (w : ℂ).re / cut := by rw [le_div_iff₀ hc]; linarith
    constructor <;> linarith
  have hab : abscissa ⟨_, ha⟩ = (w : ℂ).re := by
    unfold abscissa
    field_simp
    ring
  have hpos := abscissa_sq_lt ⟨_, ha⟩
  have hsq := Real.sqrt_pos.2 hpos
  have him : |(w : ℂ).im / √(1 - abscissa ⟨_, ha⟩ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq, div_le_one hsq]
    refine Real.abs_le_sqrt ?_
    have h1 := pow_le_one₀ (norm_nonneg (w : ℂ)) (norm_le_one w) (n := 2)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    rw [hab]
    linarith
  have him' := abs_le.1 him
  refine ⟨(u, ⟨_, ha⟩), arcsin ((w : ℂ).im / √(1 - abscissa ⟨_, ha⟩ ^ 2)),
    Real.arcsin_mem_Icc _, Subtype.ext ?_⟩
  rw [← hw]
  refine congrArg fold (Prod.ext (Subtype.ext (Complex.ext hab ?_)) rfl)
  show sin (arcsin _) * √(1 - abscissa ⟨_, ha⟩ ^ 2) = (w : ℂ).im
  rw [Real.sin_arcsin him'.1 him'.2, div_mul_cancel₀ _ hsq.ne']

open scoped ComplexOrder in
/-- The band of the trefoil is the image of the horizontal diameters of the discs. -/
theorem fold_mem_torusLinkBand_iff (w : Disc) (u : Circle) :
    fold (w, u) ∈ torusLinkBand 3 ↔ (w : ℂ).im = 0 := by
  set z₁ : ℂ := ⟨(fold (w, u)).1 0, (fold (w, u)).1 1⟩ with hz₁
  set z₂ : ℂ := ⟨(fold (w, u)).1 2, (fold (w, u)).1 3⟩ with hz₂
  obtain ⟨ρ, hρ, hz₂'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ z₂ = ρ * (u : ℂ) ^ 2 :=
    ⟨_, Complex.cliffordRadius_pos _, Complex.ext rfl rfl⟩
  have hs := stretch_pos ‖(w : ℂ)‖
  have hz₁' : z₁ = ((stretch ‖(w : ℂ)‖ / √2 : ℝ) : ℂ) * w * (u : ℂ) ^ 3 := by
    have h1 : z₁ = (stretch ‖(w : ℂ)‖ : ℂ) * w * (u : ℂ) ^ 3 / ((√2 : ℝ) : ℂ) :=
      Complex.ext rfl rfl
    rw [h1]
    push_cast
    ring
  have hσ : 0 < stretch ‖(w : ℂ)‖ / √2 := by positivity
  set s := stretch ‖(w : ℂ)‖ / √2
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hle : (fold (w, u)).1 0 ^ 2 + (fold (w, u)).1 1 ^ 2 ≤
      (fold (w, u)).1 2 ^ 2 + (fold (w, u)).1 3 ^ 2 := by
    have h1 := sum_sq_apply_sphere (fold (w, u))
    have h2 := fold_sq_add_sq_le (w, u)
    linarith
  rw [← Complex.sq_nonneg_iff, RCLike.nonneg_iff_exists_ofReal]
  change _ ↔ ∃ r ≥ (0 : ℝ), (r : ℂ) = (w : ℂ) ^ 2
  refine ⟨fun hb => ?_, fun hb => ⟨hle, ?_⟩⟩
  · obtain ⟨-, r, hr, hz⟩ := hb
    rw [← hz₁, ← hz₂, hz₁', hz₂'] at hz
    refine ⟨r * ρ ^ 3 / s ^ 2, by positivity, ?_⟩
    push_cast
    rw [div_eq_iff (pow_ne_zero 2 hs0)]
    refine mul_right_cancel₀ (pow_ne_zero 6 hu) ?_
    linear_combination -hz
  · obtain ⟨r, hr, hz⟩ := hb
    refine ⟨s ^ 2 * r / ρ ^ 3, by positivity, ?_⟩
    rw [← hz₁, ← hz₂, hz₁', hz₂']
    push_cast
    field_simp
    exact hz.symm

/-- The segments meet the band of the trefoil in their middles. -/
theorem sweep_mem_torusLinkBand_iff (y : Circle × I) (θ : ℝ) :
    (sweep (y, θ)).1 ∈ torusLinkBand 3 ↔ sin θ = 0 := by
  refine (fold_mem_torusLinkBand_iff _ _).trans ?_
  show sin θ * √(1 - abscissa y.2 ^ 2) = 0 ↔ _
  rw [mul_eq_zero, or_iff_left (Real.sqrt_pos.2 (abscissa_sq_lt y.2)).ne']

/-- The points of the band are the middles of the segments. -/
theorem exists_eq_of_mem_torusLinkBand {x : Exterior} (hx : x.1 ∈ torusLinkBand 3) :
    ∃ y : Circle × I, sweep (y, 0) = x := by
  have h1 : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≤ 1 / 2 := by
    have h2 : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≤ x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := hx.1
    linarith [sum_sq_apply_sphere x.1]
  obtain ⟨y, θ, hθ, rfl⟩ := exists_sweep_eq h1
  have h0 : θ = 0 := Real.injOn_sin hθ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    (((sweep_mem_torusLinkBand_iff y θ).1 hx).trans Real.sin_zero.symm)
  exact ⟨y, by rw [h0]⟩

/-- The points of the annulus in coordinates. -/
theorem mem_annulus_iff {x : Exterior} : x ∈ annulus ↔ x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 1 / 2 := by
  have h1 := sum_sq_apply_sphere x.1
  constructor
  · intro hx
    have h2 : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := hx
    linarith
  · intro hx
    show x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2
    linarith

/-- The upper end of a segment. -/
theorem half_pi_mem : π / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], le_rfl⟩

/-- The upper ends of the segments give a homeomorphism from `S¹ × [0, 1]` to the annulus. -/
theorem exists_annulusHomeomorph :
    ∃ δ : Circle × I ≃ₜ annulus, ∀ y, (δ y : Exterior) = sweep (y, π / 2) := by
  let f : Circle × I → annulus := fun y =>
    ⟨sweep (y, π / 2), mem_annulus_iff.2 ((sweep_sq_eq_iff y _).2 Real.cos_pi_div_two)⟩
  have hf : Continuous f := (continuous_sweep.comp (by fun_prop)).subtype_mk _
  have hbij : Function.Bijective f := by
    constructor
    · intro y y' hyy'
      rcases (sweep_eq_iff half_pi_mem half_pi_mem).1 (congrArg Subtype.val hyy') with h1 | h1
      · exact h1.1.symm
      · linarith [pi_pos, h1.2]
    · rintro ⟨x, hx⟩
      rw [mem_annulus_iff] at hx
      obtain ⟨y, θ, hθ, rfl⟩ := exists_sweep_eq hx.le
      rw [sweep_sq_eq_iff] at hx
      have h1 : θ = π / 2 ∨ θ = -(π / 2) := by
        rcases lt_or_eq_of_le hθ.2 with h2 | h2
        · rcases lt_or_eq_of_le hθ.1 with h3 | h3
          · exact absurd hx (Real.cos_pos_of_mem_Ioo ⟨h3, h2⟩).ne'
          · exact Or.inr h3.symm
        · exact Or.inl h2
      rcases h1 with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨flip y, Subtype.ext ((sweep_eq_iff half_pi_mem hθ).2
          (Or.inr ⟨(flip_flip y).symm, rfl⟩))⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun y => rfl⟩

/-- The squared modulus of the first coordinate is continuous. -/
theorem continuous_modSq : Continuous fun x : Exterior => x.1.1 0 ^ 2 + x.1.1 1 ^ 2 := by
  have hc : ∀ i : Fin 4, Continuous fun x : Exterior => x.1.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact ((hc 0).pow 2).add ((hc 1).pow 2)

/-- The annulus has a collar on the outer side, where `|z₁| > |z₂|`. -/
theorem exists_outerCollar :
    ∃ g : annulus × I → Exterior, Continuous g ∧ Function.Injective g ∧
      (∀ x, g (x, 0) = x) ∧
      (∀ x (s : I), s ≠ 0 → 1 / 2 < (g (x, s)).1.1 0 ^ 2 + (g (x, s)).1.1 1 ^ 2) ∧
      ∃ c : ℝ, 1 / 2 < c ∧ ∀ x : Exterior,
        1 / 2 < x.1.1 0 ^ 2 + x.1.1 1 ^ 2 → x.1.1 0 ^ 2 + x.1.1 1 ^ 2 < c → x ∈ range g := by
  obtain ⟨c, hc, hval, hrange⟩ := exists_cliffordCollar gcd_two_three
  change (range fun y : Circle × I => c (y, 0)) = annulus at hrange
  have hc0 : Function.Injective fun y : Circle × I => c (y, 0) := fun y y' hyy' =>
    (Prod.mk.inj (hc.injective hyy')).1
  let f : Circle × I → annulus := fun y => ⟨c (y, 0), hrange ▸ mem_range_self y⟩
  have hf : Continuous f := (hc.continuous.comp (by fun_prop)).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun y y' hyy' => hc0 (congrArg Subtype.val hyy'), ?_⟩
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩
  let γ : Circle × I ≃ₜ annulus := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  have hγ : ∀ y, ((γ y).1.1 : EuclideanSpace ℝ (Fin 4)) = collarFun (y, 0) := by
    rintro ⟨z, u⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [collarFun_exp, collarCoord_zero]
    exact hval t u
  have hI : ∀ s : I, |(s : ℝ)| ≤ 1 := fun s => by
    rw [abs_of_nonneg s.2.1]
    exact s.2.2
  have hr : eps 2 3 / √2 ∈ Ioo 0 (π / 13) := ⟨eps_div_sqrt_two_pos, eps_div_sqrt_two_lt⟩
  have hπ := pi_pos
  refine ⟨fun p => ⟨⟨collarFun (γ.symm p.1, p.2), collarFun_mem_sphere _⟩,
    collarFun_mem_exterior gcd_two_three _ (hI p.2)⟩, ?_, ?_, ?_, ?_,
    1 / 2 + sin (eps 2 3 / √2) / 2, ?_, ?_⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_collarFun.comp ?_) _) _
    exact (γ.symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · intro p p' hpp'
    have h1 := collarFun_injOn (y := (γ.symm p.1, (p.2 : ℝ))) (y' := (γ.symm p'.1, (p'.2 : ℝ)))
      (hI p.2) (hI p'.2) (congrArg (fun x : Exterior => x.1.1) hpp')
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext (γ.symm.injective h2) (Subtype.ext h3)
  · intro x
    refine Subtype.ext (Subtype.ext ?_)
    show collarFun (γ.symm x, (0 : ℝ)) = x.1.1.1
    rw [← hγ, γ.apply_symm_apply]
  · intro x s hs
    have h1 := collarFun_sq_add_sq (γ.symm x, (s : ℝ))
    have h2 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h3 => hs (Subtype.ext h3.symm)
    have h3 : 0 < sin (2 * collarShift (s : ℝ)) := by
      have h4 := (abs_le.1 (abs_collarShift_le (hI s))).2
      refine Real.sin_pos_of_pos_of_lt_pi ?_ (by linarith [hr.2])
      unfold collarShift
      have := hr.1
      positivity
    show 1 / 2 < collarFun (γ.symm x, (s : ℝ)) 0 ^ 2 + collarFun (γ.symm x, (s : ℝ)) 1 ^ 2
    rw [h1]
    linarith
  · have := Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
    linarith
  · intro x hx hx'
    obtain ⟨⟨y, s⟩, hs, hyx⟩ := (exists_collarFun_eq_iff gcd_two_three _ x.2).2 (by
      rw [abs_of_pos (by linarith)]
      linarith)
    have h1 := collarFun_sq_add_sq (y, s)
    rw [hyx] at h1
    have hs' := abs_le.1 hs.le
    have h0 : 0 ≤ s := by
      by_contra hneg
      rw [not_le] at hneg
      have h2 : sin (2 * collarShift s) ≤ 0 := by
        have h4 := (abs_le.1 (abs_collarShift_le hs.le)).1
        refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ (by linarith [hr.2])
        unfold collarShift
        nlinarith [hr.1]
      simp only at h1
      linarith
    refine ⟨(γ y, ⟨s, h0, hs'.2⟩), Subtype.ext (Subtype.ext ?_)⟩
    show collarFun (γ.symm (γ y), s) = x.1.1
    rw [γ.symm_apply_apply, hyx]

/-- **The cabling annulus is the boundary of a tubular neighbourhood of the band of the trefoil.**
The neighbourhood is the part of the solid torus `|z₁| ≤ |z₂|` in the exterior; it is a bundle over
the band, with the segments as fibres. -/
theorem isTubularBoundary_torusLinkBand :
    Manifold3.IsTubularBoundary (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior)
      (Subtype.val ⁻¹' cliffordTorus) := by
  obtain ⟨δ, hδ⟩ := exists_annulusHomeomorph
  obtain ⟨g, hg, hgi, hg0, hgq, c, hc, hgc⟩ := exists_outerCollar
  have : CompactSpace annulus := δ.compactSpace
  have hπ := pi_pos
  let H : annulus × I → Exterior := fun p => sweep (δ.symm p.1, π / 2 * (p.2 : ℝ))
  have hH : Continuous H := continuous_sweep.comp
    ((δ.symm.continuous.comp continuous_fst).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hlev : ∀ s : I, π / 2 * (s : ℝ) ∈ Icc (-(π / 2)) (π / 2) := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hH1 : ∀ x, H (x, 1) = x := fun x => by
    show sweep (δ.symm x, π / 2 * (1 : ℝ)) = x
    rw [mul_one, ← hδ, δ.apply_symm_apply]
  -- the segments fill the inner side of the annulus
  have hrange : range H = {x | x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≤ 1 / 2} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact fold_sq_add_sq_le _
    · intro hx
      obtain ⟨y, θ, hθ, rfl⟩ := exists_sweep_eq hx
      rcases le_total 0 θ with h0 | h0
      · refine ⟨(δ y, ⟨θ / (π / 2), div_nonneg h0 (by positivity),
          (div_le_one (by positivity)).2 hθ.2⟩), ?_⟩
        show sweep (δ.symm (δ y), π / 2 * (θ / (π / 2))) = _
        rw [δ.symm_apply_apply, mul_div_cancel₀ _ (by positivity)]
      · refine ⟨(δ (flip y), ⟨-θ / (π / 2), div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).2 (by linarith [hθ.1])⟩), ?_⟩
        show sweep (δ.symm (δ (flip y)), π / 2 * (-θ / (π / 2))) = _
        rw [δ.symm_apply_apply, mul_div_cancel₀ _ (by positivity)]
        exact (sweep_eq_iff ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ hθ).2
          (Or.inr ⟨(flip_flip y).symm, (neg_neg θ).symm⟩)
  refine ⟨fun x => δ (flip (δ.symm x)), H, by have := continuous_flip; fun_prop, fun x hx => ?_,
    hH, hH.isClosedMap, hH1, fun x y s t => ?_, ?_, ?_, g, hg, hg.isClosedMap, hgi, hg0, ?_, ?_⟩
  · exact flip_ne _ ((δ.symm_apply_eq.2 hx.symm).symm)
  · -- the segments meet in pairs at their feet
    refine (sweep_eq_iff (hlev s) (hlev t)).trans ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Subtype.ext (mul_left_cancel₀ (half_pos hπ).ne' h2).symm,
          Or.inl (δ.symm.injective h1.symm)⟩
      · have hs : (s : ℝ) = 0 := by nlinarith [s.2.1, t.2.1]
        have ht : (t : ℝ) = 0 := by nlinarith [s.2.1, t.2.1]
        exact ⟨Subtype.ext (hs.trans ht.symm), Or.inr ⟨Subtype.ext hs, δ.symm_apply_eq.1 h1⟩⟩
    · rintro ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨δ.symm_apply_apply _, by simp⟩
  · -- the feet are the points of the band
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (sweep_mem_torusLinkBand_iff _ _).2 (by simp)
    · intro hx
      obtain ⟨y, rfl⟩ := exists_eq_of_mem_torusLinkBand hx
      refine ⟨δ y, ?_⟩
      show sweep (δ.symm (δ y), π / 2 * (0 : ℝ)) = _
      rw [δ.symm_apply_apply, mul_zero]
  · -- the frontier of the neighbourhood
    rw [hH.isClosedMap.isClosed_range.frontier_eq]
    ext x
    rw [mem_annulus_iff, hrange]
    constructor
    · rintro ⟨h1, h2⟩
      refine le_antisymm h1 (not_lt.1 fun h3 => h2 ?_)
      exact interior_maximal (fun y hy => le_of_lt hy)
        (isOpen_lt continuous_modSq continuous_const) h3
    · intro h1
      refine ⟨h1.le, fun h2 => ?_⟩
      have h3 : ∀ᶠ s : I in 𝓝 0, g (⟨x, mem_annulus_iff.2 h1⟩, s) ∈
          interior {x : Exterior | x.1.1 0 ^ 2 + x.1.1 1 ^ 2 ≤ 1 / 2} := by
        have h4 : Continuous fun s : I => g (⟨x, mem_annulus_iff.2 h1⟩, s) := by fun_prop
        refine h4.continuousAt.eventually_mem (isOpen_interior.mem_nhds ?_)
        rw [hg0]
        exact h2
      obtain ⟨s, hs0, hs⟩ := ((mem_closure_iff_frequently.1
        Manifold3.zero_mem_closure_compl_unitInterval).and_eventually h3).exists
      exact absurd (interior_subset hs) (not_le.2 (hgq _ s hs0))
  · -- the two sides meet in the annulus
    ext x
    rw [hrange]
    constructor
    · rintro ⟨⟨⟨y, s⟩, rfl⟩, h1⟩
      have hs : s = 0 := by
        by_contra hs
        exact absurd h1 (not_le.2 (hgq y s hs))
      rw [hs, hg0]
      exact y.2
    · intro hx
      exact ⟨⟨(⟨x, hx⟩, 0), hg0 _⟩, (mem_annulus_iff.1 hx).le⟩
  · -- the two sides make up a neighbourhood of the annulus
    intro x hx
    rw [mem_annulus_iff] at hx
    refine interior_maximal (t := {x : Exterior | x.1.1 0 ^ 2 + x.1.1 1 ^ 2 < c}) (fun y hy => ?_)
      (isOpen_lt continuous_modSq continuous_const) (hx.trans_lt hc)
    rcases le_or_gt (y.1.1 0 ^ 2 + y.1.1 1 ^ 2) (1 / 2) with h1 | h1
    · exact Or.inr (hrange.ge h1)
    · exact Or.inl (hgc y h1 hy)

/-- The map that sweeps out the solid torus by the segments is open inside the solid torus. -/
theorem isOpen_image_sweep {V : Set ((Circle × I) × ℝ)} (hV : IsOpen V)
    (hVs : ∀ p ∈ V, p.2 ∈ Ioo (-(π / 2)) (π / 2)) : IsOpen (sweep '' V) := by
  let turn : (Circle × I) × ℝ → (Circle × I) × ℝ := fun p => (flip p.1, -p.2)
  have hturn : Continuous turn := (continuous_flip.comp continuous_fst).prodMk
    (continuous_neg.comp continuous_snd)
  have hC : IsClosed (sweep '' ((univ ×ˢ Icc (-(π / 2)) (π / 2)) \ (V ∪ turn ⁻¹' V))) :=
    ((IsCompact.diff (isCompact_univ.prod isCompact_Icc)
      (hV.union (hV.preimage hturn))).image continuous_sweep).isClosed
  have hsweep : ∀ p : (Circle × I) × ℝ, p.2 ∈ Icc (-(π / 2)) (π / 2) → sweep (turn p) = sweep p :=
    fun p hp => ((sweep_eq_iff (θ' := -p.2) hp ⟨by linarith [hp.2], by linarith [hp.1]⟩).2
      (Or.inr ⟨rfl, rfl⟩)).symm
  have hEq : sweep '' V = {x : Exterior | x.1.1 0 ^ 2 + x.1.1 1 ^ 2 < 1 / 2} \
      sweep '' ((univ ×ˢ Icc (-(π / 2)) (π / 2)) \ (V ∪ turn ⁻¹' V)) := by
    ext x
    constructor
    · rintro ⟨⟨y, θ⟩, hp, rfl⟩
      have hθ := hVs _ hp
      refine ⟨lt_of_le_of_ne (fold_sq_add_sq_le _) fun h1 => ?_, ?_⟩
      · exact (Real.cos_pos_of_mem_Ioo hθ).ne' ((sweep_sq_eq_iff y θ).1 h1)
      · rintro ⟨⟨y', θ'⟩, ⟨⟨-, hθ'⟩, hn⟩, h1⟩
        rcases (sweep_eq_iff hθ' (Ioo_subset_Icc_self hθ)).1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn (Or.inl hp)
        · exact hn (Or.inr hp)
    · rintro ⟨h1, h2⟩
      obtain ⟨y, θ, hθ, rfl⟩ := exists_sweep_eq (le_of_lt h1)
      by_contra hn
      refine h2 ⟨(y, θ), ⟨⟨mem_univ _, hθ⟩, ?_⟩, rfl⟩
      rintro (h3 | h3)
      · exact hn ⟨_, h3, rfl⟩
      · exact hn ⟨_, h3, hsweep (y, θ) hθ⟩
  rw [hEq]
  exact (isOpen_lt continuous_modSq continuous_const).sdiff hC

end Knot.TrefoilBand
