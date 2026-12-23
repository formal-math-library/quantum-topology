/-
Convexity and frontiers of half-spaces, planes and horoballs of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# Regions of hyperbolic 3-space bounded by a plane or a horosphere

* `Hyperbolic.UpperHalfSpace.frontier_re_le` and `frontier_re_lt`: the frontier of the closed and
  of the open half-space `Re z ≤ c`, `Re z < c` is the plane `Re z = c`.
* `Hyperbolic.UpperHalfSpace.re_le_of_dist_add_eq`, `re_lt_of_dist_add_eq`,
  `re_eq_zero_of_dist_add_eq`, `one_le_t_of_dist_add_eq`: these half-spaces, the plane `Re z = 0`
  and the horoball `1 ≤ t` contain the geodesic segments of their points.
-/

open Set Filter Topology

namespace Hyperbolic

namespace UpperHalfSpace

/-- The coordinate `z` is continuous. -/
theorem continuous_fst_coord : Continuous fun p : UpperHalfSpace => p.z :=
  continuous_fst.comp continuous_subtype_val

/-- The height is continuous. -/
theorem continuous_snd_coord : Continuous fun p : UpperHalfSpace => p.t :=
  continuous_snd.comp continuous_subtype_val

/-- Near a point of the plane `Re z = c` there are points on either side of it. -/
theorem exists_re_lt_and_gt_mem {p : UpperHalfSpace} {c : ℝ} (hp : p.z.re = c)
    {U : Set UpperHalfSpace} (hU : IsOpen U) (hpU : p ∈ U) :
    (∃ q ∈ U, q.z.re < c) ∧ ∃ q ∈ U, c < q.z.re := by
  have hg : Continuous fun s : ℝ => (⟨(p.z + (s : ℂ), p.t), p.2⟩ : UpperHalfSpace) :=
    ((continuous_const.add Complex.continuous_ofReal).prodMk continuous_const).subtype_mk _
  have h0 : (⟨(p.z + ((0 : ℝ) : ℂ), p.t), p.2⟩ : UpperHalfSpace) ∈ U := by
    have e : (⟨(p.z + ((0 : ℝ) : ℂ), p.t), p.2⟩ : UpperHalfSpace) = p :=
      Subtype.ext (Prod.ext (by simp [z]) rfl)
    rwa [e]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hg) 0 h0
  have hmem : ∀ s : ℝ, |s| < ε → (⟨(p.z + (s : ℂ), p.t), p.2⟩ : UpperHalfSpace) ∈ U :=
    fun s hs => hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  refine ⟨⟨_, hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith), ?_⟩,
    ⟨_, hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith), ?_⟩⟩
  · change (p.z + ((-(ε / 2) : ℝ) : ℂ)).re < c
    rw [Complex.add_re, Complex.ofReal_re, hp]
    linarith
  · change c < (p.z + ((ε / 2 : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re, hp]
    linarith

/-- The frontier of the closed half-space `Re z ≤ c` is the plane `Re z = c`. -/
theorem frontier_re_le (c : ℝ) :
    frontier {p : UpperHalfSpace | p.z.re ≤ c} = {p | p.z.re = c} := by
  have hc : Continuous fun p : UpperHalfSpace => p.z.re :=
    Complex.continuous_re.comp continuous_fst_coord
  refine Subset.antisymm (frontier_le_subset_eq hc continuous_const) fun p hp => ?_
  rw [(isClosed_le hc continuous_const).frontier_eq]
  refine ⟨le_of_eq (α := ℝ) hp, fun hint => ?_⟩
  obtain ⟨-, q, hq, hlt⟩ := exists_re_lt_and_gt_mem hp isOpen_interior hint
  have hq' := interior_subset hq
  exact absurd hq' (not_le.2 hlt)

/-- The frontier of the open half-space `Re z < c` is the plane `Re z = c`. -/
theorem frontier_re_lt (c : ℝ) :
    frontier {p : UpperHalfSpace | p.z.re < c} = {p | p.z.re = c} := by
  have hc : Continuous fun p : UpperHalfSpace => p.z.re :=
    Complex.continuous_re.comp continuous_fst_coord
  refine Subset.antisymm (frontier_lt_subset_eq hc continuous_const) fun p hp => ?_
  refine ⟨mem_closure_iff.2 fun U hU hpU => ?_, fun hint => ?_⟩
  · obtain ⟨⟨q, hq, hlt⟩, -⟩ := exists_re_lt_and_gt_mem hp hU hpU
    exact ⟨q, hq, hlt⟩
  · have hp' := interior_subset hint
    exact (lt_irrefl c) (hp ▸ hp')

/-- The plane `Re z = c` has no interior point. -/
theorem interior_re_eq (c : ℝ) : interior {p : UpperHalfSpace | p.z.re = c} = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨-, q, hq, hlt⟩ :=
    exists_re_lt_and_gt_mem (c := c) (interior_subset (s := {q : UpperHalfSpace | q.z.re = c}) hp)
      isOpen_interior hp
  have hq' := interior_subset hq
  exact hlt.ne' hq' 

/-- A point `x` beyond the plane `Re z = c` is strictly farther from a point `p` on the other side
or on the plane than its projection to the plane. -/
theorem dist_proj_lt {p x : UpperHalfSpace} {c : ℝ} (hp : p.z.re ≤ c) (hx : c < x.z.re) :
    dist p ⟨(x.z - ((x.z.re - c : ℝ) : ℂ), x.t), x.2⟩ < dist p x := by
  change hyperbolicDist _ _ < hyperbolicDist _ _
  simp only [hyperbolicDist]
  have h : Complex.normSq (p.z - (x.z - ((x.z.re - c : ℝ) : ℂ))) < Complex.normSq (p.z - x.z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  have hden : 0 < 2 * √(p.t * x.t) :=
    mul_pos two_pos (Real.sqrt_pos.2 (mul_pos p.2 x.2))
  refine mul_lt_mul_of_pos_left (Real.arsinh_lt_arsinh.2 ?_) two_pos
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt ?_ ?_) hden
  · exact add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  · change Complex.normSq (p.z - (x.z - ((x.z.re - c : ℝ) : ℂ))) + (p.t - x.t) ^ 2 < _
    linarith

/-- The closed half-space `Re z ≤ c` contains the geodesic segment of two of its points. -/
theorem re_le_of_dist_add_eq {p q x : UpperHalfSpace} {c : ℝ} (hp : p.z.re ≤ c)
    (hq : q.z.re ≤ c) (h : dist p x + dist x q = dist p q) : x.z.re ≤ c := by
  by_contra hx
  rw [not_le] at hx
  have h₁ := dist_proj_lt hp hx
  have h₂ := dist_proj_lt hq hx
  have h₃ := dist_triangle p ⟨(x.z - ((x.z.re - c : ℝ) : ℂ), x.t), x.2⟩ q
  have h₄ := dist_comm (α := UpperHalfSpace) ⟨(x.z - ((x.z.re - c : ℝ) : ℂ), x.t), x.2⟩ q
  have h₅ := dist_comm x q
  linarith

/-- The open half-space `Re z < c` contains the geodesic segment of two of its points. -/
theorem re_lt_of_dist_add_eq {p q x : UpperHalfSpace} {c : ℝ} (hp : p.z.re < c)
    (hq : q.z.re < c) (h : dist p x + dist x q = dist p q) : x.z.re < c :=
  (re_le_of_dist_add_eq (le_max_left p.z.re q.z.re) (le_max_right p.z.re q.z.re) h).trans_lt
    (max_lt hp hq)

/-- The plane `Re z = 0` contains the geodesic segment of two of its points. -/
theorem re_eq_zero_of_dist_add_eq {p q x : UpperHalfSpace} (hp : p.z.re = 0) (hq : q.z.re = 0)
    (h : dist p x + dist x q = dist p q) : x.z.re = 0 := by
  refine le_antisymm (re_le_of_dist_add_eq hp.le hq.le h) ?_
  set r := similarity (LinearIsometryEquiv.neg ℝ (E := ℂ)) 1 one_pos 0 with hr
  have hz : ∀ y : UpperHalfSpace, (r y).z.re = -y.z.re := fun y => by
    rw [hr, similarity_apply_z]
    simp
  have := re_le_of_dist_add_eq (c := 0) (p := r p) (q := r q) (x := r x)
    (by rw [hz, hp, neg_zero]) (by rw [hz, hq, neg_zero])
    (by rw [r.dist_eq, r.dist_eq, r.dist_eq, h])
  rw [hz] at this
  linarith

/-- A point `x` below height one is strictly farther from a point `p` of height at least one than
the point of height one above it. -/
theorem dist_lift_lt {p x : UpperHalfSpace} (hp : 1 ≤ p.t) (hx : x.t < 1) :
    dist p ⟨(x.z, 1), one_pos⟩ < dist p x := by
  have hcosh : ∀ a b : UpperHalfSpace, Real.cosh (dist a b) =
      1 + (Complex.normSq (a.z - b.z) + (a.t - b.t) ^ 2) / (2 * a.t * b.t) :=
    fun a b => HalfSpaceAux.cosh_rawDist a.z b.z a.2 b.2
  have key : Real.cosh (dist p ⟨(x.z, 1), one_pos⟩) < Real.cosh (dist p x) := by
    rw [hcosh p x]
    refine lt_of_eq_of_lt (hcosh p _) ?_
    change 1 + (Complex.normSq (p.z - x.z) + (p.t - 1) ^ 2) / (2 * p.t * 1) < _
    have hn := Complex.normSq_nonneg (p.z - x.z)
    have hpt : 0 < p.t := p.2
    have hxt : 0 < x.t := x.2
    have : (Complex.normSq (p.z - x.z) + (p.t - 1) ^ 2) / (2 * p.t * 1) <
        (Complex.normSq (p.z - x.z) + (p.t - x.t) ^ 2) / (2 * p.t * x.t) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : x.t < p.t * p.t := by nlinarith
      nlinarith [mul_pos (mul_pos hpt (sub_pos.2 hx)) (sub_pos.2 h1),
        mul_nonneg (mul_nonneg hpt.le (sub_pos.2 hx).le) hn]
    linarith
  have := Real.cosh_lt_cosh.1 key
  exact lt_of_le_of_lt (le_abs_self _) (this.trans_eq (abs_of_nonneg dist_nonneg))

/-- The horoball `1 ≤ t` contains the geodesic segment of two of its points. -/
theorem one_le_t_of_dist_add_eq {p q x : UpperHalfSpace} (hp : 1 ≤ p.t) (hq : 1 ≤ q.t)
    (h : dist p x + dist x q = dist p q) : 1 ≤ x.t := by
  by_contra hx
  rw [not_le] at hx
  have h₁ := dist_lift_lt hp hx
  have h₂ := dist_lift_lt hq hx
  have h₃ := dist_triangle p ⟨(x.z, 1), one_pos⟩ q
  have h₄ := dist_comm (α := UpperHalfSpace) ⟨(x.z, 1), one_pos⟩ q
  have h₅ := dist_comm x q
  linarith

end UpperHalfSpace

end Hyperbolic
