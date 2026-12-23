/-
The signed passages of a closed plane curve through a ray.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Winding
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.SignedHits
import Canon.Lemmas.FurtherTheorems.BraidDetection.Passages
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Passages through a ray and turns about the origin

A closed plane curve off the origin that is transverse to a ray from the origin passes through it
as often counterclockwise less clockwise as it turns about the origin.

## Main results

* `FurtherTheorems.BraidDetection.sum_ray_passages`: the count.
-/

open Set Diagram FloerLinks.GrigsbyNi.Braiding
open scoped Real

noncomputable section

namespace FurtherTheorems.BraidDetection

/-- The angle of a closed curve changes by the same amount over every period. -/
theorem angle_add_two_pi {x y θ : ℝ → ℝ} (hθ : IsAngle x y θ)
    (hper : ∀ t, x (t + 2 * π) = x t ∧ y (t + 2 * π) = y t) {w : ℤ}
    (hw : θ (2 * π) - θ 0 = w * (2 * π)) (t : ℝ) : θ (t + 2 * π) = θ t + w * (2 * π) := by
  have hθ' : IsAngle x y fun t => θ (t + 2 * π) := by
    refine ⟨hθ.1.comp (continuous_id.add continuous_const), fun t => ?_⟩
    simpa only [(hper t).1, (hper t).2] using hθ.2 (t + 2 * π)
  have h := hθ.sub_eq hθ' 0 t
  simp only [zero_add] at h
  linarith

/-- A point of the plane with a given angle lies on a ray exactly if the angles differ by whole
turns. -/
theorem exists_rayPoint_iff {p : EuclideanSpace ℝ (Fin 2)} {φ : ℝ}
    (h : ∃ r > 0, p 0 = r * Real.cos φ ∧ p 1 = r * Real.sin φ) (α : ℝ) :
    (∃ r > 0, p = AnnularPD.rayPoint α r) ↔ ∃ j : ℤ, (φ - α) / (2 * π) = j := by
  have h2π := Real.two_pi_pos
  obtain ⟨ρ, hρ, h0, h1⟩ := h
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain rfl : ρ = r := by
      refine (pow_left_inj₀ hρ.le hr.le two_ne_zero).1 ?_
      linear_combination -(ρ * Real.cos φ + r * Real.cos α) * h0 -
        (ρ * Real.sin φ + r * Real.sin α) * h1 -
        ρ ^ 2 * Real.sin_sq_add_cos_sq φ + r ^ 2 * Real.sin_sq_add_cos_sq α
    have hang : (φ : Real.Angle) = (α : ℝ) :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ hρ.ne' h0).symm (mul_left_cancel₀ hρ.ne' h1).symm
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    exact ⟨j, by rw [hj]; field_simp⟩
  · rintro ⟨j, hj⟩
    rw [div_eq_iff h2π.ne'] at hj
    refine ⟨ρ, hρ, ?_⟩
    have hφ : φ = α + j * (2 * π) := by linarith
    ext c
    fin_cases c <;> simp [AnnularPD.rayPoint, h0, h1, hφ]

/-- **The signed passages of a closed plane curve through a ray count its turns.**  The meetings
of the curve with the ray are listed by the parameters `τ`, and all are transversal; `w` is the
number of turns of the curve about the origin. -/
theorem sum_ray_passages {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : Differentiable ℝ γ)
    (hper : Function.Periodic γ (2 * π)) {θ : ℝ → ℝ}
    (hθ : IsAngle (fun t => γ t 0) (fun t => γ t 1) θ) {w : ℤ}
    (hw : θ (2 * π) - θ 0 = w * (2 * π)) {α : ℝ} {ι : Type*} (M : Finset ι) (τ : ι → ℝ)
    (hray : ∀ m ∈ M, ∃ r > 0, γ (τ m) = AnnularPD.rayPoint α r)
    (hinj : ∀ m ∈ M, ∀ m' ∈ M, γ (τ m) = γ (τ m') → m = m')
    (hall : ∀ t, (∃ r > 0, γ t = AnnularPD.rayPoint α r) →
      ∃ m ∈ M, ∃ n : ℤ, t - τ m = n * (2 * π))
    (htrans : ∀ m ∈ M, planeDet (deriv γ (τ m)) (γ (τ m)) ≠ 0) :
    ∑ m ∈ M, (if 0 < planeDet (deriv γ (τ m)) (γ (τ m)) then (1 : ℤ) else -1) = -w := by
  classical
  have h2π := Real.two_pi_pos
  obtain ⟨a, haI, ha⟩ := (Ioo_infinite h2π).exists_notMem_finset
    (M.image fun m => toIcoMod h2π 0 (τ m))
  set g : ι → ℝ := fun m => toIcoMod h2π a (τ m) with hg
  have hgn : ∀ m, ∃ n : ℤ, g m = τ m + n * (2 * π) := fun m =>
    ⟨-toIcoDiv h2π a (τ m), by
      have h := toIcoMod_add_toIcoDiv_zsmul h2π a (τ m)
      rw [zsmul_eq_mul] at h
      push_cast
      simp only [hg]
      linarith⟩
  have hgγ : ∀ m, γ (g m) = γ (τ m) := fun m => by
    obtain ⟨n, hn⟩ := hgn m
    rw [hn]
    exact hper.int_mul n (τ m)
  have hder : ∀ m, deriv γ (g m) = deriv γ (τ m) := fun m => by
    obtain ⟨n, hn⟩ := hgn m
    rw [hn, ← deriv_comp_add_const γ (n * (2 * π)) (τ m)]
    exact congrArg (fun f => deriv f (τ m)) (funext fun s => hper.int_mul n s)
  have hinj' : Set.InjOn g M := fun m hm m' hm' h => hinj m hm m' hm' (by rw [← hgγ, h, hgγ])
  have hna : ∀ m ∈ M, g m ≠ a := by
    intro m hm hma
    refine ha (Finset.mem_image.2 ⟨m, hm, ?_⟩)
    obtain ⟨n, hn⟩ := hgn m
    rw [show τ m = a + (-n : ℤ) • (2 * π) by rw [zsmul_eq_mul]; push_cast; linarith,
      toIcoMod_add_zsmul, toIcoMod_eq_self]
    exact ⟨haI.1.le, by simpa using haI.2⟩
  -- the height over the ray and its derivative
  set f : ℝ → ℝ := fun t => Real.cos α * γ t 1 - Real.sin α * γ t 0 with hf
  set f' : ℝ → ℝ := fun t => Real.cos α * deriv γ t 1 - Real.sin α * deriv γ t 0 with hf'
  have hfd : ∀ t, HasDerivAt f (f' t) t := fun t =>
    have hd := fun c : Fin 2 =>
      (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
    ((hd 1).const_mul _).sub ((hd 0).const_mul _)
  have hfsin : ∀ t, ∃ r > 0, f t = r * Real.sin (θ t - α) := fun t => by
    obtain ⟨ρ, hρ, h0, h1⟩ := hθ.2 t
    exact ⟨ρ, hρ, by simp only [hf, h0, h1, Real.sin_sub]; ring⟩
  have hlevel : ∀ t, (∃ r > 0, γ t = AnnularPD.rayPoint α r) ↔ ∃ j : ℤ, (θ t - α) / (2 * π) = j :=
    fun t => exists_rayPoint_iff (hθ.2 t) α
  have hdet : ∀ m ∈ M, ∃ r > 0, planeDet (deriv γ (τ m)) (γ (τ m)) = -(r * f' (g m)) :=
    fun m hm => by
      obtain ⟨r, hr, hrm⟩ := hray m hm
      refine ⟨r, hr, ?_⟩
      simp only [hf', hder m, hrm, planeDet, AnnularPD.rayPoint, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  have hf'0 : ∀ m ∈ M, f' (g m) ≠ 0 := fun m hm h => by
    obtain ⟨r, -, hr⟩ := hdet m hm
    exact htrans m hm (by rw [hr, h, mul_zero, neg_zero])
  have hper' : ∀ t, γ (t + 2 * π) 0 = γ t 0 ∧ γ (t + 2 * π) 1 = γ t 1 := fun t => by
    rw [hper t]
    exact ⟨rfl, rfl⟩
  have key := sum_passages (θ := fun t => (θ t - α) / (2 * π)) (a := a) (b := a + 2 * π)
    (by linarith) ((hθ.1.sub continuous_const).div_const _).continuousOn (M.image g)
    (fun t => decide (0 < f' t)) ?_ ?_ ?_
  · have hend : (θ (a + 2 * π) - α) / (2 * π) = (θ a - α) / (2 * π) + w := by
      rw [angle_add_two_pi hθ hper' hw a]
      field_simp
      ring
    simp only [hend, Int.floor_add_intCast, add_sub_cancel_left] at key
    rw [Finset.sum_image hinj'] at key
    rw [← key, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨r, hr, hrm⟩ := hdet m hm
    rcases lt_or_gt_of_ne (hf'0 m hm) with h | h
    · rw [if_pos (by rw [hrm]; nlinarith), if_neg (by simpa using h.le)]
      rfl
    · rw [if_neg (by rw [hrm]; nlinarith), if_pos (by simpa using h)]
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨⟨lt_of_le_of_ne (left_le_toIcoMod _ _ _) (hna m hm).symm, toIcoMod_lt_right _ _ _⟩,
      (hlevel _).1 (by rw [hgγ]; exact hray m hm)⟩
  · intro t ht hj
    obtain ⟨m, hm, n, hn⟩ := hall t ((hlevel t).2 hj)
    refine Finset.mem_image.2 ⟨m, hm, ?_⟩
    have hgt : g m = toIcoMod h2π a t := by
      rw [show t = τ m + n • (2 * π) by rw [zsmul_eq_mul]; linarith, toIcoMod_add_zsmul]
    have htlt : t < a + 2 * π := ht.2.lt_of_ne fun h => by
      refine hna m hm ?_
      rw [hgt, h, toIcoMod_add_right, toIcoMod_eq_self]
      exact ⟨le_rfl, by linarith⟩
    rw [hgt, toIcoMod_eq_self]
    exact ⟨ht.1, htlt⟩
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj⟩ := (hlevel (g m)).1 (by rw [hgγ]; exact hray m hm)
    rw [div_eq_iff h2π.ne'] at hj
    have h := FloerLinks.GrigsbyNi.eventually_crossing (θ := fun u => θ u - α) (f := f)
      (decide (0 < f' (g m))) (hθ.1.sub continuous_const).continuousAt hj
      (Filter.Eventually.of_forall hfsin) (hfd (g m)) (by
        by_cases h0 : 0 < f' (g m)
        · simp [h0]
        · simp only [h0, decide_false, Bool.false_eq_true, if_false]
          exact (not_lt.1 h0).lt_of_ne (hf'0 m hm))
    filter_upwards [h] with u hu
    simpa only [div_lt_div_iff_of_pos_right h2π] using hu

end FurtherTheorems.BraidDetection

end
