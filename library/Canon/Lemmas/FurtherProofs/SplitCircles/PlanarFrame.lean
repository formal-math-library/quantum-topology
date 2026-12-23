/-
Parallel frames of flat connections on the plane, for split circles in a row.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Quaternion.AdPair
import Canon.Lemmas.FurtherProofs.SplitCircles.Discs
import Canon.Lemmas.FurtherProofs.SplitCircles.Maps

/-!
# Parallel frames on the plane

A flat connection on the plane repeats up to `j` after a turn of the first coordinate, and a map
from it to itself off discs in a row changes its sign.  Then the connection has a parallel frame in
which the map is `i`.

## Main results

* `FurtherProofs.SplitCircles.exists_conj_eq`: two quaternions which are conjugate to `i` and `j`.
* `FurtherProofs.SplitCircles.IsRow.exists_intertwines`: the parallel frame.
-/

open scoped ContDiff Quaternion
open Set SingularInstanton

namespace FurtherProofs.SplitCircles

/-- The curvature of a connection on the plane is determined by its value on the basis. -/
theorem curvature_eq_smul (α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]) (x v w : ℝ × ℝ) :
    curvature α x v w = (v.1 * w.2 - v.2 * w.1) • curvature α x (1, 0) (0, 1) := by
  have h (L : ℝ × ℝ →L[ℝ] ℍ[ℝ]) (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h' (L : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℍ[ℝ]) (v : ℝ × ℝ) :
      L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [curvature]
  rw [h (α x) v, h (α x) w, h' _ v, h' _ w]
  simp only [_root_.add_apply, _root_.smul_apply]
  rw [h (fderiv ℝ α x (1, 0)) w, h (fderiv ℝ α x (0, 1)) w, h (fderiv ℝ α x (1, 0)) v,
    h (fderiv ℝ α x (0, 1)) v]
  simp only [smul_add, smul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- Two anticommuting unit quaternions, one of them imaginary, are conjugate to `i` and `j`. -/
theorem exists_conj_eq {B T : ℍ[ℝ]} (hB : B.re = 0) (hB1 : ‖B‖ = 1) (hT : ‖T‖ = 1)
    (h : star T * B * T = -B) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ star q * B * q = ⟨0, 1, 0, 0⟩ ∧ star q * T * q = ⟨0, 0, 1, 0⟩ := by
  have sq {Q : ℍ[ℝ]} (h : Q.re = 0) (h1 : ‖Q‖ = 1) : Q * Q = -1 := by
    have := mul_star_of_norm_eq_one h1
    rwa [Quaternion.star_eq_neg.2 h, mul_neg, neg_eq_iff_eq_neg] at this
  have h1 : B * T = -(T * B) := by
    rw [← mul_neg, ← h, mul_assoc, ← mul_assoc T, mul_star_of_norm_eq_one hT, one_mul]
  have h2 : T.re = 0 := by
    have h3 : (B * (T * star B)).re = -T.re := by
      rw [← mul_assoc, h1, neg_mul, mul_assoc, mul_star_of_norm_eq_one hB1]
      simp
    rw [re_mul_comm, mul_assoc, star_mul_of_norm_eq_one hB1, mul_one] at h3
    linarith
  obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq (r := (B, T)) ⟨sq hB hB1, sq h2 hT, h1⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hc (c : ℍ[ℝ]) :
      star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (p : ℍ[ℝ]) = c := by
    have hp1 : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 :=
      star_mul_of_norm_eq_one (mem_sphere_zero_iff_norm.1 p.2)
    calc star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (p : ℍ[ℝ])
        = star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) * c * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) := by
          simp only [mul_assoc]
      _ = c := by rw [hp1, one_mul, mul_one]
  exact ⟨p, mem_sphere_zero_iff_norm.1 p.2, hc _, hc _⟩

variable {K : Set ℝ} {r R : ℝ} {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]}

/-- A map between connections off the discs which changes its sign after a turn is imaginary. -/
theorem IsRow.re_eq_zero (hK : IsRow K r R) {b : ℝ × ℝ → ℍ[ℝ]}
    (hb : Intertwines (closure (discs K r))ᶜ α α b) {j : ℍ[ℝ]} (hj : ‖j‖ = 1)
    (hbj : ∀ y z, b (y + 2 * Real.pi, z) = -(star j * b (y, z) * j))
    {x : ℝ × ℝ} (hx : x ∉ closure (discs K r)) : (b x).re = 0 := by
  have h (y : ℝ) : (y, r + 1) ∉ closure (discs K r) := hK.notMem_closure.2 fun c _ => by
    nlinarith [hK.pos, sq_nonneg (y - c)]
  have hc {x y : ℝ × ℝ} (hx : x ∉ closure (discs K r)) (hy : y ∉ closure (discs K r)) :=
    hb.re_eq isClosed_closure.isOpen_compl hK.isPreconnected_compl hx hy
  have h1 := hc (h (0 + 2 * Real.pi)) (h 0)
  rw [hbj, Quaternion.re_neg, re_mul_comm, ← mul_assoc, mul_star_of_norm_eq_one hj, one_mul] at h1
  rw [hc hx (h 0)]
  linarith

/-- A flat connection on the plane has a parallel frame in which a map off the discs which changes
its sign after a turn is `i`, while the frame repeats up to `j`. -/
theorem IsRow.exists_intertwines (hK : IsRow K r R) (hα : ContDiff ℝ ∞ α)
    (hre : ∀ x v, (α x v).re = 0) (hF : ∀ x, curvature α x (1, 0) (0, 1) = 0) {i j : ℍ[ℝ]}
    (hi : i = ⟨0, 1, 0, 0⟩) (hj : j = ⟨0, 0, 1, 0⟩)
    (hαj : ∀ y z a, α (y + 2 * Real.pi, z) a = star j * α (y, z) a * j) {b : ℝ × ℝ → ℍ[ℝ]}
    (hb : Intertwines (closure (discs K r))ᶜ α α b) (hb1 : ∀ x, ‖b x‖ = 1)
    (hbj : ∀ y z, b (y + 2 * Real.pi, z) = -(star j * b (y, z) * j)) :
    ∃ v : ℝ × ℝ → ℍ[ℝ], (∀ x, ‖v x‖ = 1) ∧ Intertwines univ α 0 v ∧
      (∀ y z, v (y + 2 * Real.pi, z) = star j * v (y, z) * j) ∧
      ∀ x ∉ closure (discs K r), star (v x) * b x * v x = i := by
  have hj1 : ‖j‖ = 1 := hj ▸ norm_imUnit 1
  have hjj : j * star j = 1 := mul_star_of_norm_eq_one hj1
  obtain ⟨v, hv1, hv⟩ := exists_intertwines_zero hα hre fun x a b => by
    rw [curvature_eq_smul, hF, smul_zero]
  have hvv (x) : v x * star (v x) = 1 := mul_star_of_norm_eq_one (hv1 x)
  have hv' := hv.star (fun x _ => hre x) fun _ _ _ => rfl
  -- the turn of the frame
  have hvj : Intertwines univ α 0 fun x => j * v (x + (2 * Real.pi, 0)) := fun x _ => by
    have h := hv (x + (2 * Real.pi, 0)) (mem_univ _)
    have hd := (differentiableAt_comp_add_right (2 * Real.pi, (0 : ℝ))).2 h.1
    refine ⟨hd.const_mul j, fun a => ?_⟩
    have hα' : α (x + (2 * Real.pi, 0)) a = star j * α x a * j := by
      rw [show x + (2 * Real.pi, 0) = (x.1 + 2 * Real.pi, x.2) by ext <;> simp, hαj]
    rw [fderiv_const_mul hd, fderiv_comp_add_right, _root_.smul_apply, h.2, hα']
    simp only [Pi.zero_apply, _root_.zero_apply, mul_zero, zero_sub, smul_eq_mul, mul_neg]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hjj, one_mul, mul_assoc]
  obtain ⟨T, hT⟩ : ∃ T, ∀ x, star (v x) * (j * v (x + (2 * Real.pi, 0))) = T :=
    ⟨_, fun x => (hv'.mul hvj).eq isOpen_univ isPreconnected_univ (mem_univ x) (mem_univ 0)⟩
  have hT1 : ‖T‖ = 1 := by simp [← hT 0, norm_mul, hv1, hj1]
  have hvT (y z : ℝ) : v (y + 2 * Real.pi, z) = star j * v (y, z) * T := by
    have h := hT (y, z)
    rw [show (y, z) + (2 * Real.pi, (0 : ℝ)) = (y + 2 * Real.pi, z) by ext <;> simp] at h
    rw [← h, ← mul_assoc, mul_assoc (star j), hvv, mul_one, ← mul_assoc,
      star_mul_of_norm_eq_one hj1, one_mul]
  -- the map in the frame
  have hp (y : ℝ) : (y, r + 1) ∈ (closure (discs K r))ᶜ := hK.notMem_closure.2 fun c _ => by
    nlinarith [hK.pos, sq_nonneg (y - c)]
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ (closure (discs K r))ᶜ, star (v x) * (b x * v x) = B :=
    ⟨_, fun x hx => ((hv'.mono (subset_univ _)).mul (hb.mul (hv.mono (subset_univ _)))).eq
      isClosed_closure.isOpen_compl hK.isPreconnected_compl hx (hp 0)⟩
  have hB0 : B.re = 0 := by
    rw [← hB _ (hp 0), re_mul_comm, mul_assoc, hvv, mul_one, hK.re_eq_zero hb hj1 hbj (hp 0)]
  have hB1 : ‖B‖ = 1 := by simp [← hB _ (hp 0), norm_mul, hv1, hb1]
  have hTB : star T * B * T = -B := by
    have h := hB _ (hp (0 + 2 * Real.pi))
    rw [hbj, hvT] at h
    have hB' := hB _ (hp 0)
    generalize b (0, r + 1) = b at h hB'
    generalize v (0, r + 1) = u at h hB'
    calc star T * B * T = star T * (star u * (j * star j * b * (j * star j * u))) * T := by
          rw [hjj, one_mul, one_mul, hB']
      _ = -(star (star j * u * T) * (-(star j * b * j) * (star j * u * T))) := by
          simp only [star_mul, star_star, mul_assoc, mul_neg, neg_mul, neg_neg]
      _ = -B := by rw [h]
  -- the normal form
  obtain ⟨q, hq1, hqB, hqT⟩ := exists_conj_eq hB0 hB1 hT1 hTB
  rw [← hi] at hqB
  rw [← hj] at hqT
  refine ⟨fun x => v x * q, fun x => by simp [norm_mul, hv1, hq1], fun x _ => ?_, fun y z => ?_,
    fun x hx => ?_⟩
  · have h := hv x (mem_univ x)
    refine ⟨h.1.mul_const q, fun a => ?_⟩
    rw [fderiv_mul_const' h.1]
    simp [h.2, mul_assoc]
  · have hTq : T * q = q * j := by
      rw [← hqT, ← mul_assoc, ← mul_assoc, mul_star_of_norm_eq_one hq1, one_mul]
    simp only [hvT, mul_assoc, hTq]
  · rw [← hqB, ← hB x hx]
    simp only [star_mul, mul_assoc]

end FurtherProofs.SplitCircles
