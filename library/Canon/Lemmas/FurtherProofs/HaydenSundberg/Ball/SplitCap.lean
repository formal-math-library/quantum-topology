/-
Caps of links of two components, and discs made of a strip and a cap.
-/
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Split caps and strip surfaces

A cap of a link of two components is *split* if a homeomorphism of the ball carries it to two cones
over pieces of the sphere in two opposite halves of the ball, as it carries two unknotted and
unlinked discs to two flat ones.  A strip that meets a knot of the sphere in two opposite sides
gives, with a cap of the link into which it turns the knot, a surface bounded by the knot.

## Main definitions

* `IsSplitCap T`: the subset `T` of the ball is a split cap.
* `IsStripSurgery J s L`: the strip `s` turns the set `J` into the set `L`.
* `stripSurface J s T`: the surface made of the collar of `J`, the strip `s` and the cap `T`.
* `flatRim a`: the rim of a flat disc.

## Main results

* `isSplitCap_flat`: two parallel flat discs are a split cap.
-/

open Metric Set

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The point of the last axis of `ℝ⁴` at the height `a`. -/
def poleAxis (a : ℝ) : E4 := !₂[0, 0, 0, a]

/-- The subset `T` of the ball is a **split cap**: a homeomorphism of the ball carries it to the
union of two cones, one in the lower and one in the upper half of the ball, over closed connected
subsets of the two halves of the sphere, with apices in the middle of the two half axes. -/
def IsSplitCap (T : Set E4) : Prop :=
  T ⊆ closedBall 0 1 ∧
    ∃ (f : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1) (M M' : Set E4),
      (IsClosed M ∧ IsConnected M ∧ ∀ x ∈ M, ‖x‖ = 1 ∧ x 3 < 0) ∧
      (IsClosed M' ∧ IsConnected M' ∧ ∀ x ∈ M', ‖x‖ = 1 ∧ 0 < x 3) ∧
      (fun x => (f x : E4)) '' (Subtype.val ⁻¹' T) =
        convexJoin ℝ {poleAxis (-1 / 2)} M ∪ convexJoin ℝ {poleAxis (1 / 2)} M'

/-- The set `s` is a strip that turns the set `J` into the set `L`: it is an embedded square which
meets `J` in its sides `p.1 = ± 1`, and `L` is what is left of `J` together with the other two
sides. -/
def IsStripSurgery (J s L : Set E4) : Prop :=
  ∃ b : ℝ × ℝ → E4, ContinuousOn b (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
    InjOn b (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 = s ∧
    (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p ∈ J ↔ |p.1| = 1) ∧
    L = J \ s ∪ b '' Icc (-1) 1 ×ˢ {-1, 1}

/-- The **strip surface** of the subsets `J` and `s` of the sphere and `T` of the ball: the radial
collar of `J` from the radius `1` to the radius `1 / 2`, the strip `s` at that radius, and inside
the cap `T` of half its size. -/
def stripSurface (J s T : Set E4) : Set E4 :=
  {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖x‖⁻¹ • x ∈ J} ∪ (fun x => (1 / 2 : ℝ) • x) '' (s ∪ T)

/-- The square of the norm in coordinates. -/
private theorem norm_sq (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The rim of a flat disc at the height `a`. -/
def flatRim (a : ℝ) : Set E4 := {x | ‖x‖ = 1 ∧ x 3 = a ∧ x 2 = 0}

/-- Polar coordinates in a horizontal plane of the hyperplane `x 2 = 0`. -/
private theorem exists_polar {a : ℝ} {x : E4} (h3 : x 3 = a) (h2 : x 2 = 0) :
    ∃ r ≥ 0, ∃ θ : ℝ, x = !₂[r * Real.cos θ, r * Real.sin θ, 0, a] := by
  refine ⟨‖(⟨x 0, x 1⟩ : ℂ)‖, norm_nonneg _, (⟨x 0, x 1⟩ : ℂ).arg, ?_⟩
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  ext i
  fin_cases i <;> simp [h2, h3]

/-- The rim of a flat disc is a circle, and the disc is the cone over it. -/
theorem isConnected_flatRim {a : ℝ} (ha : a ^ 2 = 1 / 4) :
    IsClosed (flatRim a) ∧ IsConnected (flatRim a) ∧
      convexJoin ℝ {poleAxis a} (flatRim a) = {x | ‖x‖ ≤ 1 ∧ x 3 = a ∧ x 2 = 0} := by
  set k : ℝ := Real.sqrt (3 / 4)
  have hk2 : k ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 < k := Real.sqrt_pos.2 (by norm_num)
  let u : ℝ → ℝ → E4 := fun r θ => !₂[r * Real.cos θ, r * Real.sin θ, 0, a]
  have hun : ∀ r θ, ‖u r θ‖ ^ 2 = r ^ 2 + 1 / 4 := fun r θ => by
    rw [norm_sq, ← ha]
    have := Real.sin_sq_add_cos_sq θ
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination r ^ 2 * this
  have hM : flatRim a = range (u k) := by
    ext x
    constructor
    · rintro ⟨h1, h3, h2⟩
      obtain ⟨r, hr, θ, rfl⟩ := exists_polar h3 h2
      have := hun r θ
      rw [show u r θ = !₂[r * Real.cos θ, r * Real.sin θ, 0, a] from rfl, h1] at this
      exact ⟨θ, by rw [show r = k by nlinarith]⟩
    · rintro ⟨θ, rfl⟩
      have := hun k θ
      have h0 := norm_nonneg (u k θ)
      exact ⟨by nlinarith, by simp [u], by simp [u]⟩
  have hu : Continuous (u k) := by fun_prop
  have hcl : IsClosed (flatRim a) := by
    have h3 : Continuous fun x : E4 => x 3 := by fun_prop
    have h2 : Continuous fun x : E4 => x 2 := by fun_prop
    exact (isClosed_eq continuous_norm continuous_const).inter
      ((isClosed_eq h3 continuous_const).inter (isClosed_eq h2 continuous_const))
  refine ⟨hcl, hM ▸ isConnected_range hu, ?_⟩
  ext x
  rw [convexJoin_singleton_left, mem_iUnion₂]
  constructor
  · rintro ⟨y, ⟨h1, h3, h2⟩, s, t, hs, ht, hst, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have hp : ‖poleAxis a‖ ≤ 1 := by
        have h := norm_sq (poleAxis a)
        simp only [poleAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
        nlinarith [norm_nonneg (!₂[0, 0, 0, a] : E4)]
      calc ‖s • poleAxis a + t • y‖ ≤ s * ‖poleAxis a‖ + t * ‖y‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        _ ≤ 1 := by rw [h1]; nlinarith
    · have h : (s • poleAxis a + t • y) 3 = s * a + t * a := by simp [poleAxis, h3]
      rw [h, ← add_mul, hst, one_mul]
    · simp [poleAxis, h2]
  · rintro ⟨h1, h3, h2⟩
    obtain ⟨r, hr, θ, rfl⟩ := exists_polar h3 h2
    have hrk : r ≤ k := by
      have := hun r θ
      have h0 := norm_nonneg (u r θ)
      rw [show u r θ = !₂[r * Real.cos θ, r * Real.sin θ, 0, a] from rfl] at this h0
      nlinarith
    refine ⟨u k θ, hM ▸ mem_range_self θ, 1 - r / k, r / k, sub_nonneg.2 ((div_le_one hk0).2 hrk),
      by positivity, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [u, poleAxis]; field_simp
    · simp [u, poleAxis]; field_simp
    · simp [u, poleAxis]
    · simp [u, poleAxis]; ring

/-- Two parallel flat discs are a split cap. -/
theorem isSplitCap_flat : IsSplitCap {x | ‖x‖ ≤ 1 ∧ (x 3 = -1 / 2 ∨ x 3 = 1 / 2) ∧ x 2 = 0} := by
  obtain ⟨h1, h2, h3⟩ := isConnected_flatRim (a := -1 / 2) (by norm_num)
  obtain ⟨h1', h2', h3'⟩ := isConnected_flatRim (a := 1 / 2) (by norm_num)
  refine ⟨fun x hx => mem_closedBall_zero_iff.2 hx.1, Homeomorph.refl _, flatRim (-1 / 2), flatRim (1 / 2),
    ⟨h1, h2, fun x hx => ⟨hx.1, by rw [hx.2.1]; norm_num⟩⟩,
    ⟨h1', h2', fun x hx => ⟨hx.1, by rw [hx.2.1]; norm_num⟩⟩, ?_⟩
  rw [h3, h3']
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h | h, h0⟩, rfl⟩
    exacts [.inl ⟨hy, h, h0⟩, .inr ⟨hy, h, h0⟩]
  · rintro (⟨hx, h, h0⟩ | ⟨hx, h, h0⟩)
    exacts [⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, ⟨hx, .inl h, h0⟩, rfl⟩,
      ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, ⟨hx, .inr h, h0⟩, rfl⟩]

end FurtherProofs.HaydenSundberg
