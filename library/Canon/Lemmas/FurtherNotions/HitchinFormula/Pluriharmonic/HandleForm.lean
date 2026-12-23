/-
The two-form of a handle at commuting unit quaternions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.WordForm
import Mathlib.Analysis.Quaternion

/-!
# The two-form of a handle at commuting values

The two-form of the relator of a surface group on a family of homomorphisms to the quaternions is
the sum of those of the handles where the values at the commutators are `1`.  For one handle with
values in the complex numbers it is computed here for the variations that occur when the two values
are conjugated by the square root of their product.

## Main results

* `FurtherNotions.HitchinFormula.wordForm_append`: two words one after the other.
* `FurtherNotions.HitchinFormula.wordForm_handle`: one handle.
-/

open FurtherTheory.Faithful Quaternion
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.HitchinFormula

section Append

variable {𝔸 P S : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
  {ρ : P → FreeGroup S →* 𝔸} {p : P} (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p)

include hτ hρ in
/-- The two-form of two words one after the other, when the value at the first is `1`. -/
theorem wordForm_append {L : List (S × Bool)} (h1 : ρ p (FreeGroup.mk L) = 1)
    (L' : List (S × Bool)) (v w : P) : wordForm τ ρ (L ++ L') p v w =
      wordForm τ ρ L p v w + wordForm τ ρ L' p v w +
        (τ (variation ρ p v (FreeGroup.mk L) * variation ρ p w (FreeGroup.mk L')) -
          τ (variation ρ p w (FreeGroup.mk L) * variation ρ p v (FreeGroup.mk L'))) := by
  have h2 : ρ p (FreeGroup.mk L)⁻¹ = 1 := by
    simpa [h1] using map_mul_map_inv (ρ p) (FreeGroup.mk L)
  have h3 : ∀ v x, variation ρ p v (FreeGroup.mk L * x) =
      variation ρ p v (FreeGroup.mk L) + variation ρ p v x := fun v x => by
    rw [variation_mul v (hρ _) (hρ _), h1, h2, one_mul, mul_one]
  induction L' using List.reverseRecOn with
  | nil =>
    have h : ∀ v, variation ρ p v 1 = 0 := fun v => by simp [variation]
    simp [wordForm, ← FreeGroup.one_eq_mk, h]
  | append_singleton L' y ih =>
    rw [← List.append_assoc, wordForm_concat, ih, wordForm_concat, ← FreeGroup.mul_mk,
      ← FreeGroup.mul_mk]
    simp only [mul_assoc, h3, mul_add, add_mul, map_add]
    linarith [hτ (variation ρ p v (FreeGroup.mk L)) (variation ρ p w (FreeGroup.mk L)),
      hτ (variation ρ p v (FreeGroup.mk L')) (variation ρ p w (FreeGroup.mk L)),
      hτ (variation ρ p w (FreeGroup.mk L')) (variation ρ p v (FreeGroup.mk L))]

end Append

section Quaternion

/-- The imaginary quaternion with the coordinates `t`, `re z` and `im z`. -/
def imQuat (t : ℝ) (z : ℂ) : ℍ[ℝ] := ⟨0, t, z.re, z.im⟩

variable {t t' : ℝ} {z z' a b : ℂ}

/-- The real part of an imaginary quaternion is zero. -/
@[simp] theorem re_imQuat : (imQuat t z).re = 0 := rfl

/-- The first imaginary coordinate of `imQuat t z` is `t`. -/
@[simp] theorem imI_imQuat : (imQuat t z).imI = t := rfl

/-- The second imaginary coordinate of `imQuat t z` is the real part of `z`. -/
@[simp] theorem imJ_imQuat : (imQuat t z).imJ = z.re := rfl

/-- The third imaginary coordinate of `imQuat t z` is the imaginary part of `z`. -/
@[simp] theorem imK_imQuat : (imQuat t z).imK = z.im := rfl

/-- Imaginary quaternions are added coordinate by coordinate. -/
theorem imQuat_add : imQuat t z + imQuat t' z' = imQuat (t + t') (z + z') := by
  ext <;> simp

/-- Imaginary quaternions are subtracted coordinate by coordinate. -/
theorem imQuat_sub : imQuat t z - imQuat t' z' = imQuat (t - t') (z - z') := by
  ext <;> simp

/-- The real part of a product of imaginary quaternions is minus their scalar product. -/
theorem re_imQuat_mul : (imQuat t z * imQuat t' z').re = -(t * t' + (z * conj z').re) := by
  simp
  ring

/-- The adjoint action of a unit complex number. -/
theorem coe_mul_imQuat_mul (ha : ‖a‖ = 1) :
    (a : ℍ[ℝ]) * imQuat t z * (conj a : ℂ) = imQuat t (a ^ 2 * z) := by
  have h : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  ext <;> simp [pow_two]
  · ring
  · linear_combination t * h
  · ring
  · ring

/-- A unit complex number times its conjugate. -/
theorem mul_conj_of_norm (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  simp

/-- The identity behind the two-form of a handle. -/
theorem handle_identity {r u : ℂ} (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (h0 : r.re ≠ 0)
    {h k g h' k' g' : ℝ} (hg : 2 * g * r.re = (r * u).re * k + (r * conj u).re * h)
    (hg' : 2 * g' * r.re = (r * u).re * k' + (r * conj u).re * h') {x x' y y' : ℂ}
    (hx : x = u * (conj r * h + g * (r * u - conj (r * u))))
    (hx' : x' = u * (conj r * h' + g' * (r * u - conj (r * u))))
    (hy : y = conj u * (conj r * k + g * (r * conj u - conj (r * conj u))))
    (hy' : y' = conj u * (conj r * k' + g' * (r * conj u - conj (r * conj u)))) :
    ((x * conj (x' + (r * u) ^ 2 * y')).re - (x' * conj (x + (r * u) ^ 2 * y)).re) +
      (((x + (r * u) ^ 2 * y) * conj (x' + (r * u) ^ 2 * y' - (r * conj u) ^ 2 * x')).re -
        ((x' + (r * u) ^ 2 * y') * conj (x + (r * u) ^ 2 * y - (r * conj u) ^ 2 * x)).re) +
      (((x + (r * u) ^ 2 * y - (r * conj u) ^ 2 * x) *
          conj (x' + (r * u) ^ 2 * y' - (r * conj u) ^ 2 * x' - y')).re -
        ((x' + (r * u) ^ 2 * y' - (r * conj u) ^ 2 * x') *
          conj (x + (r * u) ^ 2 * y - (r * conj u) ^ 2 * x - y)).re) =
      2 * (h * k' - k * h') := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have er := (Complex.inv_eq_conj hr).symm
  have eu := (Complex.inv_eq_conj hu).symm
  have hre : ∀ z : ℂ, (z.re : ℂ) = (z + conj z) / 2 := Complex.re_eq_add_conj
  have h1 : r + r⁻¹ ≠ 0 := fun h => h0 (by
    have h2 := hre r
    rw [er, h, zero_div] at h2
    exact_mod_cast h2)
  have solve : ∀ {g h k : ℝ}, 2 * g * r.re = (r * u).re * k + (r * conj u).re * h →
      (g : ℂ) = ((r * u + r⁻¹ * u⁻¹) * k + (r * u⁻¹ + r⁻¹ * u) * h) / (2 * (r + r⁻¹)) := by
    intro g h k hg
    have h2 := congrArg ((↑) : ℝ → ℂ) hg
    push_cast at h2
    rw [hre, hre, hre] at h2
    simp only [map_mul, map_inv₀, er, eu, inv_inv] at h2
    rw [eq_div_iff (mul_ne_zero two_ne_zero h1)]
    linear_combination 2 * h2
  have e := solve hg
  have e' := solve hg'
  refine Complex.ofReal_injective ?_
  push_cast
  simp only [hre, map_mul, map_add, map_sub, map_pow, Complex.conj_conj, hx, hx', hy, hy',
    Complex.conj_ofReal]
  simp only [er, eu]
  rw [e, e']
  have h2 : r ^ 2 + 1 ≠ 0 := fun h => h1 (by
    field_simp
    simpa using h)
  field_simp
  ring

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : ℍ[ℝ] →L[ℝ] ℝ}
  {ρ : P → FreeGroup S →* ℍ[ℝ]} {p : P} {i j : S}

/-- The two-form of a handle with values in the complex numbers. -/
theorem wordForm_handle_of_variation (hτ : ∀ q, τ q = 2 * q.re)
    (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hi : ρ p (FreeGroup.of i) = a) (hj : ρ p (FreeGroup.of j) = b) {v v' : P} {t t' s s' : ℝ}
    {x x' y y' : ℂ} (hx : variation ρ p v (FreeGroup.of i) = imQuat t x)
    (hx' : variation ρ p v' (FreeGroup.of i) = imQuat t' x')
    (hy : variation ρ p v (FreeGroup.of j) = imQuat s y)
    (hy' : variation ρ p v' (FreeGroup.of j) = imQuat s' y') :
    wordForm τ ρ [(i, true), (j, true), (i, false), (j, false)] p v v' =
      -4 * (t * s' - s * t') -
        2 * (((x * conj (x' + a ^ 2 * y')).re - (x' * conj (x + a ^ 2 * y)).re) +
          (((x + a ^ 2 * y) * conj (x' + a ^ 2 * y' - b ^ 2 * x')).re -
            ((x' + a ^ 2 * y') * conj (x + a ^ 2 * y - b ^ 2 * x)).re) +
          (((x + a ^ 2 * y - b ^ 2 * x) * conj (x' + a ^ 2 * y' - b ^ 2 * x' - y')).re -
            ((x' + a ^ 2 * y' - b ^ 2 * x') * conj (x + a ^ 2 * y - b ^ 2 * x - y)).re)) := by
  have hinv : ∀ {g : FreeGroup S} {c : ℂ}, ‖c‖ = 1 → ρ p g = c → ρ p g⁻¹ = (conj c : ℂ) := by
    intro g c hc hg
    have h1 : ((conj c : ℂ) : ℍ[ℝ]) * c = 1 := by
      rw [← Quaternion.coeComplex_mul, mul_comm, mul_conj_of_norm hc, Quaternion.coeComplex_one]
    have h2 := map_mul_map_inv (ρ p) g
    rw [hg] at h2
    calc ρ p g⁻¹ = (conj c : ℂ) * c * ρ p g⁻¹ := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, h2, mul_one]
  -- one more inverse letter
  have hstep : ∀ {g g' : FreeGroup S} {c c' : ℂ} {v : P} {t : ℝ} {x : ℂ}, ‖c‖ = 1 → ‖c'‖ = 1 →
      ρ p g = c → ρ p g' = c' → variation ρ p v g' = imQuat t x →
      variation ρ p v (g * g'⁻¹) = variation ρ p v g - imQuat t ((c * conj c') ^ 2 * x) := by
    intro g g' c c' v t x hc hc' hg hg' hx
    have h1 := coe_mul_imQuat_mul (t := t) (z := x) ((Complex.norm_conj c').trans hc')
    have h2 := coe_mul_imQuat_mul (t := t) (z := conj c' ^ 2 * x) hc
    rw [Complex.conj_conj] at h1
    rw [variation_mul v (hρ _) (hρ _), variation_inv v (hρ _) (hρ _), hx, hinv hc hg, hinv hc' hg',
      hg, hg', h1, mul_neg, neg_mul, h2, ← sub_eq_add_neg, mul_pow, mul_assoc]
  have hij : ρ p (FreeGroup.of i * FreeGroup.of j) = ((a * b : ℂ) : ℍ[ℝ]) := by
    rw [map_mul, hi, hj, Quaternion.coeComplex_mul]
  have hiji : ρ p (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹) = b := by
    rw [map_mul, hij, hinv ha hi, ← Quaternion.coeComplex_mul, mul_right_comm, mul_conj_of_norm ha,
      one_mul]
  have step : ∀ {v : P} {t s : ℝ} {x y : ℂ}, variation ρ p v (FreeGroup.of i) = imQuat t x →
      variation ρ p v (FreeGroup.of j) = imQuat s y →
      variation ρ p v (FreeGroup.of i * FreeGroup.of j) = imQuat (t + s) (x + a ^ 2 * y) ∧
      variation ρ p v (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹) =
        imQuat s (x + a ^ 2 * y - b ^ 2 * x) ∧
      variation ρ p v (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) =
        imQuat 0 (x + a ^ 2 * y - b ^ 2 * x - y) := by
    intro v t s x y hx hy
    have h2 : variation ρ p v (FreeGroup.of i * FreeGroup.of j) =
        imQuat (t + s) (x + a ^ 2 * y) := by
      rw [variation_mul v (hρ _) (hρ _), hx, hy, hi, hinv ha hi, coe_mul_imQuat_mul ha, imQuat_add]
    have h3 : variation ρ p v (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹) =
        imQuat s (x + a ^ 2 * y - b ^ 2 * x) := by
      rw [hstep (by rw [norm_mul, ha, hb, one_mul]) ha hij hi hx, h2, imQuat_sub,
        add_sub_cancel_left, mul_right_comm a, mul_conj_of_norm ha, one_mul]
    refine ⟨h2, h3, ?_⟩
    rw [hstep hb hb hiji hj hy, h3, imQuat_sub, sub_self, mul_conj_of_norm hb, one_pow, one_mul]
  obtain ⟨h2, h3, h4⟩ := step hx hy
  obtain ⟨h2', h3', h4'⟩ := step hx' hy'
  have h0 : ∀ v, variation ρ p v 1 = 0 := fun v => by simp [variation]
  have e1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
  have e2 : FreeGroup.mk [(i, true), (j, true)] = FreeGroup.of i * FreeGroup.of j := rfl
  have e3 : FreeGroup.mk [(i, true), (j, true), (i, false)] =
      FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ := rfl
  have e4 : FreeGroup.mk [(i, true), (j, true), (i, false), (j, false)] =
      FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ := rfl
  simp only [wordForm, List.length_cons, List.length_nil, Finset.sum_range_succ, List.take,
    Finset.range_zero, Finset.sum_empty, ← FreeGroup.one_eq_mk, h0, zero_mul, e1, e2, e3, e4,
    hx, hx', h2, h2', h3, h3', h4, h4', hτ, re_imQuat_mul]
  ring

/-- **The two-form of a handle** with values in the complex numbers `± A` and `± B`, when the
variations come from those of two quaternions near `A` and `B` by conjugation with the square root
`r` of their product. -/
theorem wordForm_handle (hτ : ∀ q, τ q = 2 * q.re)
    (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hi : ρ p (FreeGroup.of i) = a) (hj : ρ p (FreeGroup.of j) = b) {r A B : ℂ} (hr : ‖r‖ = 1)
    (h0 : r.re ≠ 0) (hA : ‖A‖ = 1) (hAB : A * B = r ^ 2) (haA : a ^ 2 = A ^ 2)
    (hbB : b ^ 2 = B ^ 2) {t s h k g : P → ℝ}
    (hg : ∀ v, 2 * g v * r.re = A.re * k v + B.re * h v)
    (hx : ∀ v, variation ρ p v (FreeGroup.of i) =
      imQuat (t v) (A * conj r * (conj r * h v + g v * (A - conj A))))
    (hy : ∀ v, variation ρ p v (FreeGroup.of j) =
      imQuat (s v) (B * conj r * (conj r * k v + g v * (B - conj B)))) (v w : P) :
    wordForm τ ρ [(i, true), (j, true), (i, false), (j, false)] p v w =
      -4 * (t v * s w - s v * t w + (h v * k w - k v * h w)) := by
  have hrr := mul_conj_of_norm hr
  obtain ⟨u, rfl⟩ : ∃ u, A = r * u := ⟨conj r * A, by rw [← mul_assoc, hrr, one_mul]⟩
  have hu : ‖u‖ = 1 := by simpa [hr] using hA
  have huu := mul_conj_of_norm hu
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  obtain rfl : B = r * conj u := mul_left_cancel₀ hr0 (by
    linear_combination conj u * hAB - r * B * huu)
  have e1 : r * u * conj r = u := by linear_combination u * hrr
  have e2 : r * conj u * conj r = conj u := by linear_combination conj u * hrr
  simp only [e1, e2] at hx hy
  rw [wordForm_handle_of_variation hτ hρ ha hb hi hj (hx v) (hx w) (hy v) (hy w), haA, hbB,
    handle_identity hr hu h0 (hg v) (hg w) rfl rfl rfl rfl]
  ring

end Quaternion

end FurtherNotions.HitchinFormula
