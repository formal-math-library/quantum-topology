/-
Equivariant coarse maps between two cocompact discrete actions on the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic

/-!
# Equivariant coarse bilipschitz maps

If a group `G` acts on the upper half-space in two ways, both properly and coboundedly and the
first freely, then there is a map of the upper half-space to itself that carries the first action
to the second and is coarsely bilipschitz. The proof is that of Švarc and Milnor: a geodesic of
length `d` is cut into about `d` steps of length at most one, and points of the orbit near
consecutive cuts differ by one of finitely many elements of `G`.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_partition_dist`: two points are joined by `N` equal steps.
* `Hyperbolic.HalfSpaceModel.exists_dist_orbit_le`: one orbit map is coarsely Lipschitz in terms
  of another.
* `Hyperbolic.HalfSpaceModel.exists_equivariant_coarseBilipschitz`: the equivariant map.
-/

open Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- Two points of the upper half-space are joined by `N` steps of equal length whose total is
their distance. -/
theorem exists_partition_dist (x y : HalfSpaceModel n) {N : ℕ} (hN : 0 < N) :
    ∃ c : ℕ → HalfSpaceModel n, c 0 = x ∧ c N = y ∧
      ∀ i, dist (c i) (c (i + 1)) = dist x y / N := by
  obtain ⟨g, a, b, ha, hb, hgx, hgy⟩ := exists_isometryEquiv_axisPoint x y
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set t := log (b / a) / N with ht
  have hd : dist x y = |log (b / a)| := by rw [← g.dist_eq, hgx, hgy, dist_axisPoint]
  refine ⟨fun i => g.symm (axisPoint n (a * exp (i * t)) (by positivity)), ?_, ?_, fun i => ?_⟩
  · simp only [Nat.cast_zero, zero_mul, exp_zero, mul_one]
    rw [← hgx, IsometryEquiv.symm_apply_apply]
  · have : a * exp (N * t) = b := by
      rw [ht, mul_div_cancel₀ _ hN'.ne', exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne']
    simp only [this]
    rw [← hgy, IsometryEquiv.symm_apply_apply]
  · have h1 : a * exp (((i + 1 : ℕ) : ℝ) * t) / (a * exp ((i : ℝ) * t)) = exp t := by
      rw [mul_div_mul_left _ _ ha.ne', ← exp_sub, Nat.cast_succ]
      ring_nf
    rw [IsometryEquiv.dist_eq, dist_axisPoint, h1, log_exp, ht, abs_div,
      abs_of_pos hN', hd]

variable {G : Type*} [Group G]

theorem orbit_mul_apply (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (g h : G)
    (p : HalfSpaceModel n) :
    r (g * h) p = r g (r h p) := by
  rw [map_mul]
  rfl

/-- The distance of two points of an orbit depends only on their quotient in the group. -/
theorem dist_orbit_eq (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (g h : G)
    (p : HalfSpaceModel n) :
    dist (r g p) (r h p) = dist (r (h⁻¹ * g) p) p := by
  rw [← (r h).dist_eq (r (h⁻¹ * g) p), ← orbit_mul_apply, mul_inv_cancel_left]

/-- If the first action is cobounded and proper at `p0`, then the distance of two points of the
second orbit is bounded affinely by the distance of the two points of the first orbit. -/
theorem exists_dist_orbit_le (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p0 q0 : HalfSpaceModel n)
    (hco : ∃ R, ∀ p, ∃ g, dist p (r g p0) ≤ R)
    (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      ∀ g h, dist (r' g q0) (r' h q0) ≤ L * dist (r g p0) (r h p0) + C := by
  obtain ⟨R, hR⟩ := hco
  choose γ hγ using hR
  have hR0 : 0 ≤ R := dist_nonneg.trans (hγ p0)
  obtain ⟨S, hS⟩ := ((hfin (2 * R + 1)).image fun k => dist (r' k q0) q0).bddAbove
  have hstep : ∀ g h, dist (r g p0) (r h p0) ≤ 2 * R + 1 →
      dist (r' g q0) (r' h q0) ≤ S := fun g h hgh => by
    rw [dist_orbit_eq] at hgh
    rw [dist_orbit_eq]
    exact hS ⟨_, hgh, rfl⟩
  have hS0 : 0 ≤ S := dist_nonneg.trans (hstep 1 1 (by rw [dist_self]; linarith))
  refine ⟨S, 4 * S, hS0, by linarith, fun g h => ?_⟩
  set d := dist (r g p0) (r h p0) with hd
  set N := ⌈d⌉₊ + 1 with hNdef
  have hdN : d ≤ N := (Nat.le_ceil d).trans (by rw [hNdef]; push_cast; linarith)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
  obtain ⟨c, hc0, hcN, hc⟩ := exists_partition_dist (r g p0) (r h p0) (N := N) (Nat.succ_pos _)
  have hwalk : ∀ i, dist (r' (γ (c 0)) q0) (r' (γ (c i)) q0) ≤ i * S := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : dist (c i) (c (i + 1)) ≤ 1 := by
        rw [hc, ← hd]
        exact (div_le_one hN0).2 hdN
      have h2 := hstep (γ (c i)) (γ (c (i + 1))) (by
        have := dist_triangle4 (r (γ (c i)) p0) (c i) (c (i + 1)) (r (γ (c (i + 1))) p0)
        rw [dist_comm (r (γ (c i)) p0) (c i)] at this
        linarith [hγ (c i), hγ (c (i + 1))])
      push_cast
      linarith [dist_triangle (r' (γ (c 0)) q0) (r' (γ (c i)) q0) (r' (γ (c (i + 1))) q0)]
  have hs : dist (r' g q0) (r' (γ (c 0)) q0) ≤ S :=
    hstep _ _ (by rw [← hc0] at *; linarith [hγ (c 0)])
  have he : dist (r' (γ (c N)) q0) (r' h q0) ≤ S := by
    refine hstep _ _ ?_
    have := hγ (c N)
    rw [dist_comm, hcN] at this
    rw [hcN]
    linarith
  have hN2 : (N : ℝ) ≤ d + 2 := by
    rw [hNdef]
    push_cast
    linarith [Nat.ceil_lt_add_one (dist_nonneg (x := r g p0) (y := r h p0))]
  have := mul_le_mul_of_nonneg_right hN2 hS0
  linarith [hwalk N, dist_triangle4 (r' g q0) (r' (γ (c 0)) q0) (r' (γ (c N)) q0) (r' h q0)]

/-- Two proper cobounded actions of a group on the upper half-space, the first of them free,
are intertwined by a coarsely bilipschitz map. -/
theorem exists_equivariant_coarseBilipschitz
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p0 q0 : HalfSpaceModel n)
    (hfree : ∀ g p, r g p = p → g = 1) (hco : ∃ R, ∀ p, ∃ g, dist p (r g p0) ≤ R)
    (hfin : ∀ R, {g | dist (r g p0) p0 ≤ R}.Finite)
    (hco' : ∃ R, ∀ p, ∃ g, dist p (r' g q0) ≤ R)
    (hfin' : ∀ R, {g | dist (r' g q0) q0 ≤ R}.Finite) :
    ∃ L C : ℝ, ∃ F : HalfSpaceModel n → HalfSpaceModel n, 1 ≤ L ∧ 0 ≤ C ∧
      (∀ p q, dist (F p) (F q) ≤ L * dist p q + C) ∧
      (∀ p q, dist p q / L - C ≤ dist (F p) (F q)) ∧ ∀ g p, F (r g p) = r' g (F p) := by
  obtain ⟨L₁, C₁, hL₁, hC₁, h₁⟩ := exists_dist_orbit_le r r' p0 q0 hco hfin
  obtain ⟨L₂, C₂, hL₂, hC₂, h₂⟩ := exists_dist_orbit_le r' r q0 p0 hco' hfin'
  obtain ⟨R, hR⟩ := hco
  choose γ hγ using hR
  let S : Setoid (HalfSpaceModel n) :=
    ⟨fun p q => ∃ g, r g p = q, fun p => ⟨1, by rw [map_one]; rfl⟩,
      fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← orbit_mul_apply, inv_mul_cancel, map_one]; rfl⟩,
      fun {p q s} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [orbit_mul_apply, hg, hh]⟩⟩
  let rep : HalfSpaceModel n → HalfSpaceModel n := fun p => (Quotient.mk S p).out
  have hrep : ∀ p, ∃ g, r g (rep p) = p := fun p => Quotient.mk_out (s := S) p
  choose α hα using hrep
  have hrepg : ∀ g p, rep (r g p) = rep p := fun g p =>
    congrArg Quotient.out (Quotient.sound (show S (r g p) p from
      ⟨g⁻¹, by rw [← orbit_mul_apply, inv_mul_cancel, map_one]; rfl⟩))
  have hαg : ∀ g p, α (r g p) = g * α p := fun g p => by
    have h : r (α (r g p)) (rep p) = r (g * α p) (rep p) := by
      rw [orbit_mul_apply, hα, ← hrepg g p, hα]
    replace h : r ((g * α p)⁻¹ * α (r g p)) (rep p) = rep p := by
      rw [orbit_mul_apply, h, ← orbit_mul_apply, inv_mul_cancel, map_one]
      rfl
    exact (inv_mul_eq_one.1 (hfree _ _ h)).symm
  let φ : HalfSpaceModel n → G := fun p => α p * γ (rep p)
  have hφ : ∀ p, dist p (r (φ p) p0) ≤ R := fun p => by
    rw [orbit_mul_apply]
    conv_lhs => arg 1; rw [← hα p]
    rw [IsometryEquiv.dist_eq]
    exact hγ _
  have hφg : ∀ g p, φ (r g p) = g * φ p := fun g p => by
    simp only [φ, hαg, hrepg, mul_assoc]
  have hR0 : 0 ≤ R := dist_nonneg.trans (hφ p0)
  set L := max 1 (max L₁ L₂) with hL
  set C := max (L₁ * (2 * R) + C₁) (2 * R + C₂) with hC
  have hL1 : 1 ≤ L := le_max_left _ _
  have hC0 : 0 ≤ C := le_max_of_le_right (by linarith)
  refine ⟨L, C, fun p => r' (φ p) q0, hL1, hC0, fun p q => ?_, fun p q => ?_, fun g p => ?_⟩
  · have hA : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : dist (r (φ p) p0) (r (φ q) p0) ≤ dist p q + 2 * R := by
      linarith [dist_triangle4 (r (φ p) p0) p q (r (φ q) p0), hφ p, hφ q,
        dist_comm p (r (φ p) p0)]
    calc dist (r' (φ p) q0) (r' (φ q) q0)
        ≤ L₁ * dist (r (φ p) p0) (r (φ q) p0) + C₁ := h₁ _ _
      _ ≤ L₁ * (dist p q + 2 * R) + C₁ := by gcongr
      _ ≤ L * dist p q + C := by
        linarith [mul_le_mul_of_nonneg_right hA (dist_nonneg (x := p) (y := q)),
          le_max_left (L₁ * (2 * R) + C₁) (2 * R + C₂)]
  · have hA : L₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right hA
      (dist_nonneg (x := r' (φ p) q0) (y := r' (φ q) q0))
    have h4 : dist p q ≤ dist (r (φ p) p0) (r (φ q) p0) + 2 * R := by
      linarith [dist_triangle4 p (r (φ p) p0) (r (φ q) p0) q, hφ p, hφ q,
        dist_comm q (r (φ q) p0)]
    have h5 : dist p q ≤ L * dist (r' (φ p) q0) (r' (φ q) q0) + C := by
      linarith [h₂ (φ p) (φ q), le_max_right (L₁ * (2 * R) + C₁) (2 * R + C₂)]
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    have := le_mul_of_one_le_left hC0 hL1
    linarith
  · simp only [hφg, orbit_mul_apply]

end Hyperbolic.HalfSpaceModel
