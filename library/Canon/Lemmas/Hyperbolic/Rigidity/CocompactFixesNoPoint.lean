/-
A cocompact, properly discontinuous action on the upper half-space fixes no boundary point.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction

/-!
# Cocompact discrete groups of isometries do not fix `∞`

If all elements of such a group were similarities, one of them would contract, and conjugating
by its powers shows that all of them fix its fixed point `c` of `ℝⁿ`; then the cone
`rad c x / height x` is invariant, against cocompactness.

* `Hyperbolic.HalfSpaceModel.exists_boundaryMap_infty_ne`: some element moves `∞`.
-/

open Filter Topology Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A contracting similarity of `ℝⁿ` has a fixed point. -/
theorem exists_smul_add_eq_self {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) : ∃ c, s • L c + b = c := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.id - s • L.toLinearEquiv.toLinearMap
  have hT : ∀ v, T v = v - s • L v := fun v => rfl
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    rw [hT, sub_eq_zero] at hv
    have h := congrArg norm hv
    rw [norm_smul, L.norm_map, norm_of_nonneg hs.le] at h
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg v])
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj b
  exact ⟨c, by rw [← hc, hT]; abel⟩

/-- Heights stay away from every bound on an orbit that is coarsely dense. -/
theorem not_forall_height_eq {R h₀ : ℝ} {O : Set (HalfSpaceModel n)}
    (hco : ∀ p, ∃ q ∈ O, dist p q ≤ R) : ¬ ∀ q ∈ O, q.height = h₀ := fun hh => by
  obtain ⟨q₀, hq₀, -⟩ := hco (mk' 0 1 one_pos)
  have h0 : 0 < h₀ := hh q₀ hq₀ ▸ height_pos' q₀
  obtain ⟨q, hq, hd⟩ :=
    hco (mk' 0 (h₀ * exp (R + 1)) (mul_pos h0 (exp_pos _)))
  have h := height_mul_exp_neg_dist_le (mk' (0 : EuclideanSpace ℝ (Fin n)) (h₀ * exp (R + 1))
    (mul_pos h0 (exp_pos _))) q
  rw [height_mk', hh q hq, mul_assoc, ← exp_add] at h
  have h1 := le_of_mul_le_mul_left (h.trans_eq (mul_one h₀).symm) h0
  rw [exp_le_one_iff] at h1
  linarith

/-- The cone `rad c x / height x` is unbounded on a coarsely dense set. -/
theorem not_forall_rad_eq (hn : n ≠ 0) {R F : ℝ} (c : EuclideanSpace ℝ (Fin n))
    {O : Set (HalfSpaceModel n)} (hco : ∀ p, ∃ q ∈ O, dist p q ≤ R) :
    ¬ ∀ q ∈ O, rad c q = F * q.height := fun hF => by
  obtain ⟨q₀, hq₀, -⟩ := hco (mk' 0 1 one_pos)
  have h0 : 0 < F := pos_of_mul_pos_left (hF q₀ hq₀ ▸ rad_pos c q₀) (height_pos' q₀).le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  set a : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single 0 (exp R * (F + 2)) with ha
  obtain ⟨q, hq, hd⟩ := hco (mk' (c + a) 1 one_pos)
  set p : HalfSpaceModel (m + 1) := mk' (c + a) 1 one_pos with hp
  have hpq := norm_sub_le_height_mul_exp_dist p q
  have hexp : exp (dist p q) ≤ exp R := exp_le_exp.2 hd
  rw [hp, height_mk', one_mul, ← hp] at hpq
  have h2 : q.height ≤ exp R := by
    have h := height_mul_exp_neg_dist_le q p
    rw [hp, height_mk', ← hp, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul,
      dist_comm] at h
    exact h.trans hexp
  have h3 : ‖a‖ ≤ rad c q + exp R := by
    have h := norm_sub_le_norm_sub_add_norm_sub (horiz p) (horiz q) c
    have h' := norm_horiz_sub_le_rad c q
    have h'' : ‖horiz p - horiz q‖ ≤ ‖p.1 - q.1‖ := by
      nlinarith [norm_sub_sq_eq p q, norm_nonneg (horiz p - horiz q), norm_nonneg (p.1 - q.1),
        sq_nonneg (p.height - q.height)]
    rw [hp, horiz_mk', add_sub_cancel_left] at h
    rw [hp, horiz_mk'] at h''
    rw [← hp] at h''
    linarith
  rw [ha, PiLp.norm_single, norm_of_nonneg (by positivity), hF q hq] at h3
  nlinarith [exp_pos R]

/-- A similarity fixing `c` on the boundary multiplies the distances to `c` and the heights by
the same factor. -/
theorem rad_similarity_of_fixed {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {b c : EuclideanSpace ℝ (Fin n)} (hc : s • L c + b = c) (x : HalfSpaceModel n) :
    rad c (similarity s hs L b x) = s * rad c x := by
  refine (sq_eq_sq₀ (rad_pos _ _).le (mul_nonneg hs.le (rad_pos _ _).le)).1 ?_
  have h : horiz (similarity s hs L b x) - c = s • L (horiz x - c) := by
    rw [horiz_similarity, map_sub, smul_sub]
    nth_rewrite 1 [← hc]
    abel
  rw [rad_sq, h, height_similarity, norm_smul, L.norm_map, norm_of_nonneg hs.le, mul_pow s,
    mul_pow s, ← mul_add, ← rad_sq, mul_pow]

/-- A group acting cocompactly and properly discontinuously on the upper half-space has an
element that moves `∞`. -/
theorem exists_boundaryMap_infty_ne (hn : n ≠ 0) {G : Type*} [Group G]
    (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (p₀ : HalfSpaceModel n)
    (hco : ∃ R, ∀ p, ∃ g, dist p (r g p₀) ≤ R) (hfin : ∀ R, {g | dist (r g p₀) p₀ ≤ R}.Finite) :
    ∃ g, boundaryMap (r g) OnePoint.infty ≠ OnePoint.infty := by
  by_contra hall
  push Not at hall
  choose s hs L b hr using fun g => exists_eq_similarity_of_boundaryMap_infty (hall g)
  obtain ⟨R, hR⟩ := hco
  have hco' : ∀ p, ∃ q ∈ Set.range fun g => r g p₀, dist p q ≤ R := fun p => by
    obtain ⟨g, hg⟩ := hR p
    exact ⟨_, ⟨g, rfl⟩, hg⟩
  have hmul : ∀ g h x, r (g * h) x = r g (r h x) := fun g h x => by rw [map_mul]; rfl
  have hh : ∀ g x, (r g x).height = s g * x.height := fun g x => by
    rw [hr g, height_similarity]
  obtain ⟨γ, hγ⟩ : ∃ γ, s γ < 1 := by
    by_contra hne
    push Not at hne
    refine not_forall_height_eq hco' (h₀ := p₀.height) ?_
    rintro _ ⟨g, rfl⟩
    have h1 := hne g
    have h2 := hne g⁻¹
    have h3 := hh g⁻¹ (r g p₀)
    rw [← hmul, inv_mul_cancel, map_one,
      show (1 : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) p₀ = p₀
      from rfl, hh g] at h3
    have h4 : s g⁻¹ * s g = 1 := by
      refine mul_right_cancel₀ (height_pos' p₀).ne' ?_
      linarith
    beta_reduce
    rw [hh g, show s g = 1 by nlinarith, one_mul]
  obtain ⟨c, hc⟩ := exists_smul_add_eq_self (hs γ) hγ (L γ) (b γ)
  have hpow : ∀ (k : ℕ) x, ‖horiz (r (γ ^ k) x) - c‖ = s γ ^ k * ‖horiz x - c‖ ∧
      (r (γ ^ k) x).height = s γ ^ k * x.height := fun k x => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', hmul, hr γ, horiz_similarity, height_similarity, ih.2, pow_succ',
        mul_assoc, mul_assoc]
      refine ⟨?_, rfl⟩
      rw [← ih.1, show s γ • L γ (horiz (r (γ ^ k) x)) + b γ - c =
          s γ • L γ (horiz (r (γ ^ k) x) - c) by rw [map_sub, smul_sub]; nth_rewrite 1 [← hc]; abel,
        norm_smul, (L γ).norm_map, norm_of_nonneg (hs γ).le]
  have hfix : ∀ g, s g • L g c + b g = c := fun g => by
    set o : HalfSpaceModel n := mk' c 1 one_pos with ho
    set δ := ‖s g • L g c + b g - c‖ with hδ
    set w : ℕ → G := fun k => γ ^ k * g * (γ ^ k)⁻¹ with hw
    have hwo : ∀ k, ‖horiz (r (w k) o) - c‖ = s γ ^ k * δ ∧ (r (w k) o).height = s g := fun k => by
      set u := r (γ ^ k)⁻¹ o with hu
      have huo : r (γ ^ k) u = o := by rw [hu, ← hmul, mul_inv_cancel, map_one]; rfl
      obtain ⟨hu1, hu2⟩ := hpow k u
      rw [huo, ho, horiz_mk', sub_self, norm_zero, eq_comm, mul_eq_zero,
        or_iff_right (pow_pos (hs γ) k).ne', norm_eq_zero, sub_eq_zero] at hu1
      rw [huo, ho, height_mk'] at hu2
      simp only [hw, hmul, ← hu]
      obtain ⟨h1, h2⟩ := hpow k (r g u)
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · rw [hr g, horiz_similarity, hu1]
      · rw [hh g, mul_left_comm, ← hu2, mul_one]
    obtain ⟨D, hD⟩ : ∃ D, ∀ k, dist (r (w k) o) o ≤ D := by
      refine ⟨1 + (δ ^ 2 + (s g - 1) ^ 2) / (2 * s g), fun k => ?_⟩
      have h := cosh_dist_horiz (r (w k) o) o
      rw [(hwo k).2] at h
      simp only [ho, horiz_mk', height_mk', mul_one] at h
      rw [← ho, (hwo k).1] at h
      have h1 : dist (r (w k) o) o ≤ cosh (dist (r (w k) o) o) :=
        (self_le_sinh_iff.2 dist_nonneg).trans (sinh_lt_cosh _).le
      have h2 : (s γ ^ k * δ) ^ 2 ≤ δ ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (pow_nonneg (hs γ).le k) (pow_le_one₀ (hs γ).le hγ.le))
      refine h1.trans (h.trans_le ?_)
      have := hs g
      gcongr
    have hw' : ∀ k, dist (r (w k) p₀) p₀ ≤ dist p₀ o + D + dist o p₀ := fun k => by
      have h1 := dist_triangle4 (r (w k) p₀) (r (w k) o) o p₀
      rw [(r (w k)).isometry.dist_eq] at h1
      linarith [hD k]
    obtain ⟨j, -, k, -, hjk, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := w) (fun k _ => hw' k) (hfin _)
    have h := (hwo j).1
    rw [he, (hwo k).1] at h
    rcases mul_eq_mul_right_iff.1 h with h | h
    · exact absurd ((pow_right_injective₀ (hs γ) hγ.ne) h) hjk.symm
    · exact sub_eq_zero.1 (norm_eq_zero.1 h)
  refine not_forall_rad_eq hn c hco' (F := rad c p₀ / p₀.height) ?_
  rintro _ ⟨g, rfl⟩
  beta_reduce
  rw [hr g, rad_similarity_of_fixed (hs g) (L g) (hfix g), height_similarity]
  have := height_pos' p₀
  field_simp

end Hyperbolic.HalfSpaceModel

end
