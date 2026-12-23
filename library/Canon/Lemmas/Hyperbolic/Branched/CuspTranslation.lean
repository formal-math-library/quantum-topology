/-
The meridian of a cusp acts on the horospherical plane by a translation.
-/
import Canon.Lemmas.Hyperbolic.Branched.CuspRays
import Canon.Lemmas.Geometry.PlaneCongruence
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Translations of the horospherical plane

Let two commuting isometries generate a group of rank two that moves every point by some positive
amount and leaves a horofunction invariant whose rays develop to vertical lines.  The group acts
freely and discretely on the horospherical plane, so no infinite set of its elements keeps a point
in a bounded set; this excludes rotations and glide reflections.

## Main results

* `Hyperbolic.Branched.IsVertical.exists_translation`.
-/

open Real Set Metric Filter HypConvex
open scoped Topology

noncomputable section

namespace Hyperbolic.Branched.IsVertical

variable {X : Type*} [MetricSpace X] {E : X → UpperHalfSpace} {b : X → ℝ} {m n : X ≃ᵢ X}
  {δ : ℝ} {ψ : X → ℂ}
variable (hV : IsVertical E b m δ ψ) (hcomm : Commute m n) (hn : ∀ x, b (n x) = b x)
  (hsep : ∀ x : X, ∃ ε > 0, ∀ i j : ℤ, (i, j) ≠ (0, 0) → ε ≤ dist x ((m ^ i * n ^ j) x))

/-- A function invariant under a bijection is invariant under the group it generates. -/
theorem apply_zpow_eq {f : X ≃ᵢ X} {b : X → ℝ} (hf : ∀ x, b (f x) = b x) (i : ℤ)
    (x : X) : b ((f ^ i) x) = b x := by
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, IsometryEquiv.mul_apply, ih, hf]
  | pred k ih =>
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih]
    have h := hf (f⁻¹ x)
    rw [IsometryEquiv.apply_inv_self] at h
    exact h.symm

include hV hcomm hn hsep

/-- The group moves the points of the horospherical plane by a positive amount. -/
theorem exists_pos_le_norm_sub (x : X) :
    ∃ ε > 0, ∀ i j : ℤ, (i, j) ≠ (0, 0) → ε ≤ ‖ψ ((m ^ i * n ^ j) x) - ψ x‖ := by
  obtain ⟨γ, h0, hγ⟩ := hV.horo.descend x
  obtain ⟨T, hT, hT0⟩ := ((eventually_deep hV.horo hV.map_mer hγ hV.pos).and
    (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨ε, hε, hsepT⟩ := hsep (γ T)
  refine ⟨min (δ / 4) ε / exp (b (γ T)), div_pos (lt_min (by linarith [hV.pos]) hε) (exp_pos _),
    fun i j hij => ?_⟩
  by_contra! hlt
  rw [lt_div_iff₀ (exp_pos _)] at hlt
  set f := m ^ i * n ^ j with hf
  have hfb : ∀ y, b (f y) = b y := fun y => by
    rw [hf, IsometryEquiv.mul_apply, apply_zpow_eq hV.map_mer, apply_zpow_eq hn]
  have hfm : ∀ y, f (m y) = m (f y) :=
    DFunLike.congr_fun (((Commute.refl m).zpow_left i).mul_left (hcomm.symm.zpow_left j)).eq
  have e0 : ψ (γ T) = ψ x := by rw [hV.const hγ hT0, h0]
  have e1 : ψ (f (γ T)) = ψ (f x) := by rw [hV.const (isDescRay_map hfb hγ) hT0, h0]
  have hdeep : ∀ {r : ℝ → X}, IsDescRay b r → r 0 = γ T → ∀ t : ℝ, 0 ≤ t →
      dist (r t) (m (r t)) < δ := fun {r} hr hr0 t ht => by
    have h1 := sinh_half_dist_le hV.horo hr (isDescRay_map hV.map_mer hr) (hV.map_mer _).symm ht
    rw [hr0] at h1
    have h2 : sinh (dist (r t) (m (r t)) / 2) ≤ sinh (dist (γ T) (m (γ T)) / 2) :=
      h1.trans (mul_le_of_le_one_left (sinh_nonneg_iff.2 (by positivity))
        (exp_le_one_iff.2 (by linarith)))
    linarith [sinh_le_sinh.1 h2]
  have h := hV.sinh_half_dist_eq_of_small (x := γ T) (y := f (γ T)) (hfb _).symm
    (by rw [e0, e1, norm_sub_rev]; linarith [min_le_left (δ / 4) ε])
    fun {r r'} hr hr' hr0 hr0' t ht _ => by
      refine ⟨hdeep hr hr0 t ht, ?_⟩
      rw [hV.horo.eq_of_descRay hr' (isDescRay_map hfb hr) (by rw [hr0', hr0]) ht, ← hfm,
        f.isometry.dist_eq]
      exact hdeep hr hr0 t ht
  rw [e0, e1, norm_sub_rev] at h
  have h2 := self_le_sinh_iff.2 (show 0 ≤ dist (γ T) (f (γ T)) / 2 by positivity)
  linarith [min_le_right (δ / 4) ε, hsepT i j hij]

/-- No infinite part of the group keeps a point of the plane in a bounded set. -/
theorem not_injective_of_bounded (x : X) {R : ℝ} {f : ℕ → ℤ × ℤ} (hf : Function.Injective f)
    (hR : ∀ k, ‖ψ ((m ^ (f k).1 * n ^ (f k).2) x)‖ ≤ R) : False := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_norm_sub hV hcomm hn hsep x
  obtain ⟨z, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (s := closedBall (0 : ℂ) R)
    isBounded_closedBall (x := fun k => ψ ((m ^ (f k).1 * n ^ (f k).2) x))
    fun k => mem_closedBall_zero_iff.2 (hR k)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  have h1 := hN N le_rfl (N + 1) N.le_succ
  simp only [Function.comp_apply, dist_eq_norm] at h1
  set p := f (φ N) with hp
  set q := f (φ (N + 1)) with hq
  have hne : (q.1 - p.1, q.2 - p.2) ≠ ((0 : ℤ), (0 : ℤ)) := fun h => by
    have e : q = p := Prod.ext (sub_eq_zero.1 (Prod.mk.inj h).1) (sub_eq_zero.1 (Prod.mk.inj h).2)
    exact absurd (hφ.injective (hf e)) (by omega)
  have e : m ^ q.1 * n ^ q.2 = m ^ p.1 * n ^ p.2 * (m ^ (q.1 - p.1) * n ^ (q.2 - p.2)) := by
    rw [mul_assoc, ← mul_assoc (n ^ p.2), (hcomm.symm.zpow_zpow p.2 (q.1 - p.1)).eq, mul_assoc,
      ← mul_assoc, ← zpow_add, ← zpow_add, add_sub_cancel, add_sub_cancel]
  have h2 := hV.norm_map_sub (f := m ^ p.1 * n ^ p.2)
    (fun y => by rw [IsometryEquiv.mul_apply, apply_zpow_eq hV.map_mer, apply_zpow_eq hn])
    x ((m ^ (q.1 - p.1) * n ^ (q.2 - p.2)) x)
  rw [← IsometryEquiv.mul_apply, ← e] at h2
  rw [h2, norm_sub_rev] at h1
  exact absurd (hle _ _ hne) h1.not_ge

/-- **The meridian is a translation** of the horospherical plane. -/
theorem exists_translation [Nonempty X] : ∃ β : ℂ, β ≠ 0 ∧ ∀ x, ψ (m x) = ψ x + β := by
  obtain ⟨α, β, hα, h⟩ := Complex.exists_congruence ψ (fun x => ψ (m x))
    fun x y => hV.norm_map_sub hV.map_mer x y
  obtain ⟨o⟩ := ‹Nonempty X›
  rcases h with h | h
  · rcases eq_or_ne α 1 with rfl | hα1
    · refine ⟨β, fun hβ => ?_, fun x => by rw [h, one_mul]⟩
      obtain ⟨ε, hε, hle⟩ := exists_pos_le_norm_sub hV hcomm hn hsep o
      have h2 := hle 1 0 (by simp)
      simp [h, hβ] at h2
      linarith
    · -- a rotation keeps its orbits on circles
      exfalso
      set c := β / (1 - α)
      have hc : α * c + β = c := by
        rw [mul_div_assoc', div_add' _ _ _ (sub_ne_zero.2 (Ne.symm hα1))]
        congr 1; ring
      have hk : ∀ k : ℕ, ‖ψ ((m ^ (k : ℤ)) o) - c‖ = ‖ψ o - c‖ := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, IsometryEquiv.mul_apply, h]
          conv_lhs => rw [← hc, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, one_mul]
          exact ih
      refine not_injective_of_bounded hV hcomm hn hsep o (R := ‖ψ o - c‖ + ‖c‖) (f := fun k => ((k : ℤ), 0))
        (fun a a' e => by simpa using e) fun k => ?_
      rw [zpow_zero, mul_one]
      linarith [norm_le_norm_sub_add (ψ ((m ^ (k : ℤ)) o)) c, hk k]
  · -- a glide reflection keeps a strip
    exfalso
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq α two_pos
    have hω1 : ‖ω‖ = 1 := by
      have e : ‖ω‖ ^ 2 = 1 := by rw [← norm_pow, hω, hα]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
    have hωc : ω * (starRingEnd ℂ) ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; simp
    set w : X → ℂ := fun x => (starRingEnd ℂ) ω * ψ x with hw
    set v := (starRingEnd ℂ) ω * β with hv
    have hwm : ∀ x, w (m x) = (starRingEnd ℂ) (w x) + v := fun x => by
      simp only [hw, hv, h, map_mul, Complex.conj_conj, mul_add, ← hω]
      linear_combination (ω * (starRingEnd ℂ) (ψ x)) * hωc
    have hnorm : ∀ x, ‖ψ x‖ = ‖w x‖ := fun x => by
      rw [hw, norm_mul, Complex.norm_conj, hω1, one_mul]
    -- all points of the orbit of `n` are as far from the axis
    have him : ∀ j : ℤ, |(w ((n ^ j) o)).im| ≤ |(w o).im| + |v.im| := fun j => by
      have e := hV.norm_map_sub (f := n ^ j) (apply_zpow_eq hn j) (m o) o
      rw [← IsometryEquiv.mul_apply (n ^ j), (hcomm.symm.zpow_left j).eq,
        IsometryEquiv.mul_apply] at e
      have e2 : ∀ y, ‖ψ (m y) - ψ y‖ ^ 2 = v.re ^ 2 + (v.im - 2 * (w y).im) ^ 2 := fun y => by
        have e3 : ‖ψ (m y) - ψ y‖ = ‖w (m y) - w y‖ := by
          rw [hw]; simp only [← mul_sub, norm_mul, Complex.norm_conj, hω1, one_mul]
        rw [e3, hwm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have e4 := e2 ((n ^ j) o)
      rw [e, e2 o] at e4
      have e5 : |v.im - 2 * (w ((n ^ j) o)).im| = |v.im - 2 * (w o).im| :=
        (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
      have t1 := abs_sub_abs_le_abs_sub (2 * (w ((n ^ j) o)).im) v.im
      rw [abs_sub_comm, e5, abs_mul, abs_two] at t1
      have t2 := abs_sub v.im (2 * (w o).im)
      rw [abs_mul, abs_two] at t2
      linarith
    have htwo : ∀ (k : ℤ) (x : X), w ((m ^ (2 * k)) x) = w x + (k : ℂ) * (2 * v.re : ℝ) := by
      have e : ∀ x, w (m (m x)) = w x + ((2 * v.re : ℝ) : ℂ) := fun x => by
        rw [hwm, hwm, map_add, Complex.conj_conj, add_assoc, add_comm ((starRingEnd ℂ) v) v,
          Complex.add_conj]
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro x
        rw [show 2 * ((k : ℤ) + 1) = 2 * k + 1 + 1 by ring, zpow_add_one, zpow_add_one,
          IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ih, e]
        push_cast; ring
      | pred k ih =>
        intro x
        have h2 := ih (m⁻¹ (m⁻¹ x))
        rw [show 2 * -(k : ℤ) = 2 * (-(k : ℤ) - 1) + 1 + 1 by ring, zpow_add_one, zpow_add_one,
          IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self,
          IsometryEquiv.apply_inv_self] at h2
        have h3 := e (m⁻¹ (m⁻¹ x))
        rw [IsometryEquiv.apply_inv_self, IsometryEquiv.apply_inv_self] at h3
        rw [h2]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h3 ⊢
        push_cast
        linear_combination -h3
    rcases eq_or_ne v.re 0 with hv0 | hv0
    · refine not_injective_of_bounded hV hcomm hn hsep o (R := ‖w o‖) (f := fun k => (2 * (k : ℤ), 0))
        (fun a a' e => by simpa using e) fun k => ?_
      simp [hnorm, htwo, hv0]
    · set τ := 2 * v.re
      have hτ : τ ≠ 0 := mul_ne_zero two_ne_zero hv0
      have hpick : ∀ j : ℕ, ∃ k : ℤ, |(w ((n ^ (j : ℤ)) o)).re + k * τ| ≤ |τ| := fun j => by
        set r := (w ((n ^ (j : ℤ)) o)).re
        refine ⟨-⌊r / τ⌋, ?_⟩
        have e : r + ((-⌊r / τ⌋ : ℤ) : ℝ) * τ = Int.fract (r / τ) * τ := by
          rw [Int.fract, sub_mul, div_mul_cancel₀ r hτ]; push_cast; ring
        rw [e, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg τ) (Int.fract_lt_one _).le
      choose K hK using hpick
      refine not_injective_of_bounded hV hcomm hn hsep o (R := |τ| + (|(w o).im| + |v.im|)) (f := fun j => (2 * K j, (j : ℤ)))
        (fun a a' e => by simpa using (Prod.mk.inj e).2) fun j => ?_
      rw [IsometryEquiv.mul_apply, hnorm, htwo]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · simpa [τ] using hK j
      · simpa using him j

end Hyperbolic.Branched.IsVertical
