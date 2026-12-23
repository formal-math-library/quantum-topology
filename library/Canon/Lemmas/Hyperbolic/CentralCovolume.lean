/-
A free, properly discontinuous group of isometries of hyperbolic 3-space with a nontrivial central
element has infinite covolume.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CyclicCovolume
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# Groups with a nontrivial centre have infinite covolume

Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every closed
ball meets only finitely many of its translates. If the centre of `Γ` is not trivial, there is a
measurable set of infinite hyperbolic volume that is disjoint from its translates by the
nontrivial elements of `Γ`; so a complete hyperbolic structure with group `Γ` has infinite volume.

The square `w` of a nontrivial central element is a Möbius transformation without fixed points,
hence conjugate to the translation `z ↦ z + 1` or to a map `z ↦ exp u * z` with `re u > 0`. The
distance from a point to its image under `w` is a function on hyperbolic space that `Γ` leaves
invariant: in the coordinates of the conjugation it is a function of the height `t`, or of the
quotient `|z| / t`. So the conjugates of the elements of `Γ` commute with the doubling of the
height, which multiplies volumes by `4`, and they preserve a function that this doubling divides
by `4`. The preimages under the iterates of the doubling of a small open set are then pairwise
disjoint, of volume at least that of the set, and their union is disjoint from its translates.

## Main results

* `Hyperbolic.exists_apply_eq_self_of_mul_self_eq_one`: an isometry of order two fixes a point.
* `Hyperbolic.exists_measurableSet_disjoint_volume_eq_top_of_semiconj`: the construction of the
  set from an invariant function and a map that commutes with the group.
* `Hyperbolic.exists_measurableSet_disjoint_volume_eq_top_of_central`: the set of infinite volume
  for a group with a nontrivial central element.
* `Hyperbolic.CompleteStructure.volume_eq_top_of_central`: a complete hyperbolic structure whose
  group has a nontrivial central element has infinite volume.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-! ### Isometries of order two -/

/-- The point at height `√(s t)` of the vertical line over `0` is at the same distance from the
points at heights `s` and `t`. -/
theorem dist_mk_sqrt_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    dist (UpperHalfSpace.mk 0 (√(s * t)) (Real.sqrt_pos.2 (mul_pos hs ht)))
        (UpperHalfSpace.mk 0 s hs) =
      dist (UpperHalfSpace.mk 0 (√(s * t)) (Real.sqrt_pos.2 (mul_pos hs ht)))
        (UpperHalfSpace.mk 0 t ht) := by
  have hm := Real.sqrt_pos.2 (mul_pos hs ht)
  have hm2 : √(s * t) ^ 2 = s * t := Real.sq_sqrt (mul_pos hs ht).le
  have h : Real.cosh (dist (UpperHalfSpace.mk 0 (√(s * t)) hm) (UpperHalfSpace.mk 0 s hs)) =
      Real.cosh (dist (UpperHalfSpace.mk 0 (√(s * t)) hm) (UpperHalfSpace.mk 0 t ht)) := by
    rw [cosh_dist, cosh_dist]
    simp only [mk_z, mk_t, sub_self, map_zero, zero_add]
    field_simp
    linear_combination (t - s) * hm2
  have h1 := (Real.cosh_le_cosh.mp h.le).antisymm (Real.cosh_le_cosh.mp h.ge)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1

/-- An isometry of hyperbolic 3-space whose square is the identity fixes a point: the midpoint
of a point and its image. -/
theorem exists_apply_eq_self_of_mul_self_eq_one {z : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hz : z * z = 1) : ∃ p : UpperHalfSpace, z p = p := by
  set p := UpperHalfSpace.mk 0 1 one_pos with hp
  by_cases hpq : z p = p
  · exact ⟨p, hpq⟩
  have hzz : ∀ x, z (z x) = x := fun x => by
    have := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f x) hz
    simpa using this
  obtain ⟨g, ⟨a, ha, hap⟩, ⟨b, hb, hbq⟩⟩ := Geodesic.exists_image_axis_mem_mem p (z p)
  have ha0 : a.z = 0 := ha
  have hb0 : b.z = 0 := hb
  have hap' : g • a = p := hap
  have hbq' : g • b = z p := hbq
  have hab : a ≠ b := fun h => hpq (by rw [← hbq', ← h, hap'])
  set m₀ := UpperHalfSpace.mk 0 (√(a.t * b.t)) (Real.sqrt_pos.2 (mul_pos a.t_pos b.t_pos))
    with hm₀
  have ha' : a = UpperHalfSpace.mk 0 a.t a.t_pos := UpperHalfSpace.ext ha0 rfl
  have hb' : b = UpperHalfSpace.mk 0 b.t b.t_pos := UpperHalfSpace.ext hb0 rfl
  have hmid : dist m₀ a = dist m₀ b := by
    conv_lhs => rw [ha']
    conv_rhs => rw [hb']
    exact dist_mk_sqrt_mul a.t_pos b.t_pos
  refine ⟨g • m₀, ?_⟩
  have key : g⁻¹ • z (g • m₀) = m₀ := by
    refine Geodesic.eq_of_dist_eq_of_z_eq_zero ha0 hb0 rfl hab ?_ ?_
    · calc dist (g⁻¹ • z (g • m₀)) a = dist (z (g • m₀)) (g • a) := by
            rw [← dist_smul g, smul_inv_smul]
        _ = dist (z (g • m₀)) (z (z p)) := by rw [hap', hzz]
        _ = dist (g • m₀) (g • b) := by rw [z.dist_eq, hbq']
        _ = dist m₀ b := dist_smul g _ _
        _ = dist m₀ a := hmid.symm
    · calc dist (g⁻¹ • z (g • m₀)) b = dist (z (g • m₀)) (g • b) := by
            rw [← dist_smul g, smul_inv_smul]
        _ = dist (g • m₀) (g • a) := by rw [hbq', z.dist_eq, hap']
        _ = dist m₀ a := dist_smul g _ _
        _ = dist m₀ b := hmid
  have h2 : z (g • m₀) = g • (g⁻¹ • z (g • m₀)) := (smul_inv_smul g _).symm
  rw [h2, key]

/-! ### Isometries that commute with the doubling of the height -/

/-- An isometry of hyperbolic 3-space that preserves the height of every point commutes with the
doubling of the height. -/
theorem apply_raise_of_forall_t_eq {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : ∀ p : UpperHalfSpace, (k p).t = p.t) (p : UpperHalfSpace) :
    k (raise p) = raise (k p) := by
  have ht := p.t_pos
  refine UpperHalfSpace.ext ?_ (by rw [hk, raise_t, raise_t, hk])
  have h1 : Real.cosh (dist (k (raise p)) (k p)) = Real.cosh (dist (raise p) p) := by
    rw [k.dist_eq]
  rw [cosh_dist, cosh_dist, hk, hk, raise_z, raise_t, sub_self, map_zero, zero_add] at h1
  have h2 : Complex.normSq ((k (raise p)).z - (k p).z) = 0 := by
    field_simp at h1
    linarith
  rw [raise_z]
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 h2)

/-- An isometry of hyperbolic 3-space that fixes the points at heights `1` and `2` of the vertical
line over `0` preserves the height of every point. -/
theorem apply_t_eq_of_apply_mk_eq {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h1 : k (UpperHalfSpace.mk 0 1 one_pos) = UpperHalfSpace.mk 0 1 one_pos)
    (h2 : k (UpperHalfSpace.mk 0 2 two_pos) = UpperHalfSpace.mk 0 2 two_pos)
    (p : UpperHalfSpace) : (k p).t = p.t := by
  have ht := p.t_pos
  have ht' := (k p).t_pos
  have e1 : Real.cosh (dist (k p) (UpperHalfSpace.mk 0 1 one_pos)) =
      Real.cosh (dist p (UpperHalfSpace.mk 0 1 one_pos)) := by
    conv_lhs => rw [← h1, k.dist_eq]
  have e2 : Real.cosh (dist (k p) (UpperHalfSpace.mk 0 2 two_pos)) =
      Real.cosh (dist p (UpperHalfSpace.mk 0 2 two_pos)) := by
    conv_lhs => rw [← h2, k.dist_eq]
  rw [cosh_dist, cosh_dist] at e1 e2
  simp only [mk_z, mk_t, sub_zero] at e1 e2
  field_simp at e1 e2
  nlinarith [e1, e2]

/-- The Möbius transformation `z ↦ exp u * z` commutes with the doubling of the height. -/
theorem affineMatrix_smul_raise (u : ℂ) (p : UpperHalfSpace) :
    affineMatrix u 0 • raise p = raise (affineMatrix u 0 • p) :=
  UpperHalfSpace.ext
    (by rw [affineMatrix_smul_z, raise_z, raise_z, affineMatrix_smul_z])
    (by rw [affineMatrix_smul_t, raise_t, raise_t, affineMatrix_smul_t]; ring)

/-! ### The displacement of a parabolic and of a loxodromic isometry -/

/-- The horizontal translation by `b` moves a point at height `t` by the distance `d` with
`cosh d = 1 + |b|² / (2 t²)`. -/
theorem cosh_dist_translation_apply (b : ℂ) (p : UpperHalfSpace) :
    Real.cosh (dist (translation b p) p) = 1 + Complex.normSq b / (2 * p.t ^ 2) := by
  rw [cosh_dist, translation_apply_z, translation_apply_t, add_sub_cancel_left, sub_self]
  ring

/-- An isometry that commutes with the horizontal translation by `1` preserves the height of
every point. -/
theorem apply_t_eq_of_commute_translation {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : k * translation 1 = translation 1 * k) (p : UpperHalfSpace) : (k p).t = p.t := by
  have ht := p.t_pos
  have ht' := (k p).t_pos
  have h1 : translation 1 (k p) = k (translation 1 p) :=
    (congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) hk).symm
  have h2 : Real.cosh (dist (translation 1 (k p)) (k p)) =
      Real.cosh (dist (translation 1 p) p) := by rw [h1, k.dist_eq]
  rw [cosh_dist_translation_apply, cosh_dist_translation_apply, map_one] at h2
  have h3 : (k p).t ^ 2 = p.t ^ 2 := by
    field_simp at h2
    linarith
  exact (sq_eq_sq₀ ht'.le ht.le).1 h3

/-- The Möbius transformation `z ↦ exp u * z` moves the point `(z, t)` by the distance `d` with
`cosh d = 1 + (|exp u - 1|² |z|² / t² + (exp (re u) - 1)²) / (2 exp (re u))`. -/
theorem cosh_dist_affineMatrix_smul (u : ℂ) (p : UpperHalfSpace) :
    Real.cosh (dist (affineMatrix u 0 • p) p) =
      1 + (Complex.normSq (Complex.exp u - 1) * (Complex.normSq p.z / p.t ^ 2) +
        (Real.exp u.re - 1) ^ 2) / (2 * Real.exp u.re) := by
  have ht := p.t_pos
  have he := Real.exp_pos u.re
  rw [cosh_dist, affineMatrix_smul_z, affineMatrix_smul_t, add_zero]
  have h1 : Complex.exp u * p.z - p.z = (Complex.exp u - 1) * p.z := by ring
  rw [h1, Complex.normSq_mul]
  field_simp

/-- An isometry that commutes with the Möbius transformation `z ↦ exp u * z`, where `re u > 0`,
preserves the quotient `|z|² / t²`, a function of the distance from the vertical line over
`0`. -/
theorem normSq_div_eq_of_commute_affineMatrix {u : ℂ} (hu : 0 < u.re)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : k * moebius (affineMatrix u 0) = moebius (affineMatrix u 0) * k) (p : UpperHalfSpace) :
    Complex.normSq (k p).z / (k p).t ^ 2 = Complex.normSq p.z / p.t ^ 2 := by
  have he := Real.exp_pos u.re
  have h1 : affineMatrix u 0 • k p = k (affineMatrix u 0 • p) :=
    (congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) hk).symm
  have h2 : Real.cosh (dist (affineMatrix u 0 • k p) (k p)) =
      Real.cosh (dist (affineMatrix u 0 • p) p) := by rw [h1, k.dist_eq]
  rw [cosh_dist_affineMatrix_smul, cosh_dist_affineMatrix_smul] at h2
  have hE : Complex.normSq (Complex.exp u - 1) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]
    intro h
    have h3 := congrArg norm h
    rw [Complex.norm_exp, norm_one] at h3
    have := Real.one_lt_exp_iff.2 hu
    linarith
  have h3 : Complex.normSq (Complex.exp u - 1) * (Complex.normSq (k p).z / (k p).t ^ 2) =
      Complex.normSq (Complex.exp u - 1) * (Complex.normSq p.z / p.t ^ 2) := by
    rw [add_right_inj, div_left_inj' (by positivity)] at h2
    exact add_right_cancel h2
  exact mul_left_cancel₀ hE h3

/-- The Möbius transformation `z ↦ exp u * z` moves the points of the vertical line over `0`
along this line, by `re u`. -/
theorem affineMatrix_smul_axisPoint (u : ℂ) (s : ℝ) :
    affineMatrix u 0 • Geodesic.axisPoint s = Geodesic.axisPoint (s + u.re) :=
  UpperHalfSpace.ext
    (by rw [affineMatrix_smul_z]; simp [Geodesic.axisPoint])
    (by rw [affineMatrix_smul_t]; simp [Geodesic.axisPoint, Real.exp_add, mul_comm])

/-- The Möbius transformations `z ↦ exp c * z` and `z ↦ exp (-c) * z` are inverse to each
other. -/
theorem affineMatrix_smul_neg_smul (c : ℂ) (y : UpperHalfSpace) :
    affineMatrix c 0 • affineMatrix (-c) 0 • y = y := by
  have h1 : Complex.exp c * Complex.exp (-c) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Real.exp c.re * Real.exp (-c).re = 1 := by
    rw [← Real.exp_add, Complex.neg_re, add_neg_cancel, Real.exp_zero]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [affineMatrix_smul_z, affineMatrix_smul_z, add_zero, add_zero, ← mul_assoc, h1, one_mul]
  · rw [affineMatrix_smul_t, affineMatrix_smul_t, ← mul_assoc, h2, one_mul]

/-- An isometry that commutes with the Möbius transformation `z ↦ exp u * z`, where `re u > 0`,
commutes with the doubling of the height: it is a map `z ↦ a z` or `z ↦ a conj z`. -/
theorem apply_raise_of_commute_affineMatrix {u : ℂ} (hu : 0 < u.re)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hk : k * moebius (affineMatrix u 0) = moebius (affineMatrix u 0) * k) (p : UpperHalfSpace) :
    k (raise p) = raise (k p) := by
  have hcomm : ∀ x : UpperHalfSpace, k (affineMatrix u 0 • x) = affineMatrix u 0 • k x :=
    fun x => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f x) hk
  -- the vertical line over `0` is mapped into itself
  set τ : ℝ → ℝ := fun s => Real.log (k (Geodesic.axisPoint s)).t with hτ
  have haxis : ∀ s, k (Geodesic.axisPoint s) = Geodesic.axisPoint (τ s) := by
    intro s
    have h1 := normSq_div_eq_of_commute_affineMatrix hu hk (Geodesic.axisPoint s)
    have h2 : (Geodesic.axisPoint s).z = 0 := rfl
    rw [h2, map_zero, zero_div, div_eq_zero_iff] at h1
    have h3 : (k (Geodesic.axisPoint s)).z = 0 := by
      rcases h1 with h1 | h1
      · exact Complex.normSq_eq_zero.1 h1
      · exact absurd h1 (pow_pos (k (Geodesic.axisPoint s)).t_pos 2).ne'
    exact UpperHalfSpace.ext h3 (Real.exp_log (k (Geodesic.axisPoint s)).t_pos).symm
  have hinj : ∀ a b : ℝ, Geodesic.axisPoint a = Geodesic.axisPoint b → a = b := by
    intro a b h
    have h1 := Geodesic.dist_axisPoint a b
    rw [h, dist_self] at h1
    exact sub_eq_zero.1 (abs_eq_zero.1 h1.symm)
  have hiso : ∀ a b : ℝ, |τ a - τ b| = |a - b| := by
    intro a b
    rw [← Geodesic.dist_axisPoint, ← haxis, ← haxis, k.dist_eq, Geodesic.dist_axisPoint]
  have hshift : ∀ s, τ (s + u.re) = τ s + u.re := by
    intro s
    apply hinj
    rw [← haxis, ← affineMatrix_smul_axisPoint, hcomm, haxis, affineMatrix_smul_axisPoint]
  have hshiftn : ∀ (n : ℕ) (s : ℝ), τ (s + n * u.re) = τ s + n * u.re := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have h1 : s + ((n + 1 : ℕ) : ℝ) * u.re = s + n * u.re + u.re := by push_cast; ring
      rw [h1, hshift, ih]
      push_cast
      ring
  have hτs : ∀ s, τ s = s + τ 0 := by
    intro s
    obtain ⟨n, hn⟩ := exists_nat_gt (|s| / u.re)
    have hn' : |s| < n * u.re := by rwa [div_lt_iff₀ hu] at hn
    have h1 := hiso (s + n * u.re) 0
    rw [hshiftn, sub_zero] at h1
    have h2 := hiso s 0
    rw [sub_zero] at h2
    have h3 : 0 < s + n * u.re := by linarith [neg_abs_le s]
    have h4 : 0 < τ s + n * u.re - τ 0 := by
      have := neg_abs_le (τ s - τ 0)
      linarith
    rw [abs_of_pos h4, abs_of_pos h3] at h1
    linarith
  -- after a dilation the isometry fixes the vertical line over `0` pointwise
  set c : ℂ := ((τ 0 : ℝ) : ℂ) with hc
  set k' : UpperHalfSpace ≃ᵢ UpperHalfSpace := moebius (affineMatrix (-c) 0) * k with hk'
  have hk'axis : ∀ s, k' (Geodesic.axisPoint s) = Geodesic.axisPoint s := by
    intro s
    change affineMatrix (-c) 0 • k (Geodesic.axisPoint s) = _
    rw [haxis, affineMatrix_smul_axisPoint, hτs s]
    congr 1
    simp [hc]
  have e1 : Geodesic.axisPoint 0 = UpperHalfSpace.mk 0 1 one_pos :=
    UpperHalfSpace.ext rfl Real.exp_zero
  have e2 : Geodesic.axisPoint (Real.log 2) = UpperHalfSpace.mk 0 2 two_pos :=
    UpperHalfSpace.ext rfl (Real.exp_log two_pos)
  have hk't : ∀ x : UpperHalfSpace, (k' x).t = x.t :=
    apply_t_eq_of_apply_mk_eq (by rw [← e1, hk'axis]) (by rw [← e2, hk'axis])
  have hk'r := apply_raise_of_forall_t_eq hk't p
  have hkk' : ∀ x : UpperHalfSpace, k x = affineMatrix c 0 • k' x := fun x =>
    (affineMatrix_smul_neg_smul c (k x)).symm
  rw [hkk', hkk', hk'r, affineMatrix_smul_raise]

/-! ### A set of infinite volume that is disjoint from its translates -/

/-- Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. Then every point is the centre of a ball
that is disjoint from its translates by the nontrivial elements of `Γ`. -/
theorem exists_ball_disjoint_of_free {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (p : UpperHalfSpace) :
    ∃ r > 0, ∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' ball p r) (ball p r) := by
  set T : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    {g | g ∈ Γ ∧ (g '' closedBall p 1 ∩ closedBall p 1).Nonempty} \ {1} with hT
  have hTfin : T.Finite := (hpd p 1).subset Set.sdiff_subset
  have hmem : ∀ (r : ℝ), r ≤ 1 → ∀ g ∈ Γ, g ≠ 1 → ∀ y ∈ ball p r, g y ∈ ball p r → g ∈ T := by
    intro r hr g hg hg1 y hy hgy
    exact ⟨⟨hg, g y, ⟨y, ball_subset_closedBall (ball_subset_ball hr hy), rfl⟩,
      ball_subset_closedBall (ball_subset_ball hr hgy)⟩, hg1⟩
  rcases T.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun g hg hg1 => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hgy
    have := hmem 1 le_rfl g hg hg1 y hy hgy
    rw [hempty] at this
    exact this
  · obtain ⟨g₀, hg₀, hmin⟩ := Set.exists_min_image T (fun g => dist (g p) p) hTfin hne
    have hpos : 0 < dist (g₀ p) p :=
      dist_pos.2 fun h => hg₀.2 (hfree g₀ hg₀.1.1 p h)
    refine ⟨min 1 (dist (g₀ p) p / 2), lt_min one_pos (half_pos hpos), fun g hg hg1 =>
      Set.disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hgy
    have hgT := hmem _ (min_le_left _ _) g hg hg1 y hy hgy
    have h1 := hmin g hgT
    have h2 : dist (g p) p ≤ dist (g p) (g y) + dist (g y) p := dist_triangle _ _ _
    rw [g.dist_eq] at h2
    have h3 : dist p y < dist (g₀ p) p / 2 := by
      rw [dist_comm]
      exact lt_of_lt_of_le (mem_ball.1 hy) (min_le_right _ _)
    have h4 : dist (g y) p < dist (g₀ p) p / 2 :=
      lt_of_lt_of_le (mem_ball.1 hgy) (min_le_right _ _)
    change dist (g₀ p) p ≤ dist (g p) p at h1
    linarith

/-- Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. Let `ρ` be a continuous function that
`Γ` leaves invariant and that is positive at some point, and let `ψ` be a measurable map that
commutes with the elements of `Γ`, divides `ρ` by `4` and does not decrease volumes under
preimages. Then there is a measurable set of infinite volume that is disjoint from its translates
by the nontrivial elements of `Γ`: the union of the preimages of a small open set under the
iterates of `ψ`. -/
theorem exists_measurableSet_disjoint_volume_eq_top_of_semiconj
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {ρ : UpperHalfSpace → ℝ} {ψ : UpperHalfSpace → UpperHalfSpace}
    (hρc : Continuous ρ) (hψm : Measurable ψ) (hρψ : ∀ p, ρ (ψ p) = ρ p / 4)
    {p₀ : UpperHalfSpace} (hp₀ : 0 < ρ p₀)
    (hρ : ∀ g ∈ Γ, ∀ p, ρ (g p) = ρ p) (hψ : ∀ g ∈ Γ, ∀ p, ψ (g p) = g (ψ p))
    (hvol : ∀ A : Set UpperHalfSpace, MeasurableSet A → volume A ≤ volume (ψ ⁻¹' A)) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧
      (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' F) F) ∧ volume F = ⊤ := by
  obtain ⟨r, hr, hball⟩ := exists_ball_disjoint_of_free hfree hpd p₀
  set a := ρ p₀ with ha
  set B : Set UpperHalfSpace := ball p₀ r ∩ ρ ⁻¹' Ioo (a / 2) (2 * a) with hB
  have hBo : IsOpen B := isOpen_ball.inter (isOpen_Ioo.preimage hρc)
  have hBm : MeasurableSet B := hBo.measurableSet
  have hp₀B : p₀ ∈ B := ⟨mem_ball_self hr, by
    change a / 2 < ρ p₀ ∧ ρ p₀ < 2 * a
    constructor <;> linarith⟩
  have hBpos : 0 < volume B := hBo.measure_pos volume ⟨p₀, hp₀B⟩
  set E : ℕ → Set UpperHalfSpace := fun n => ψ^[n] ⁻¹' B with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => (hψm.iterate n) hBm
  have hρn : ∀ (n : ℕ) (p : UpperHalfSpace), ρ (ψ^[n] p) = ρ p / 4 ^ n := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', hρψ, ih, pow_succ]
      ring
  have hEρ : ∀ (n : ℕ) (p : UpperHalfSpace), p ∈ E n →
      4 ^ n * (a / 2) < ρ p ∧ ρ p < 4 ^ n * (2 * a) := by
    intro n p hp
    have h1 : a / 2 < ρ (ψ^[n] p) ∧ ρ (ψ^[n] p) < 2 * a := hp.2
    rw [hρn] at h1
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    constructor
    · have := h1.1
      rw [lt_div_iff₀ h4] at this
      linarith
    · have := h1.2
      rw [div_lt_iff₀ h4] at this
      linarith
  have hlt : ∀ (j k : ℕ) (p q : UpperHalfSpace), j < k → p ∈ E j → q ∈ E k → ρ p < ρ q := by
    intro j k p q hjk hp hq
    have h1 := (hEρ j p hp).2
    have h2 := (hEρ k q hq).1
    have h3 : (4 : ℝ) ^ (j + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hjk
    rw [pow_succ] at h3
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    nlinarith
  have hindex : ∀ (j k : ℕ) (p q : UpperHalfSpace), p ∈ E j → q ∈ E k → ρ p = ρ q → j = k := by
    intro j k p q hp hq hpq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hlt j k p q h hp hq).ne hpq
    · exact (hlt k j q p h hq hp).ne hpq.symm
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    exact Set.disjoint_left.2 fun p hpj hpk => hjk (hindex j k p p hpj hpk rfl)
  have hEvol : ∀ n, volume B ≤ volume (E n) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h1 : E (n + 1) = ψ ⁻¹' E n := by
        ext p
        simp only [hE, mem_preimage, Function.iterate_succ_apply]
      rw [h1]
      exact ih.trans (hvol _ (hEm n))
  have hψn : ∀ (n : ℕ), ∀ g ∈ Γ, ∀ p : UpperHalfSpace, ψ^[n] (g p) = g (ψ^[n] p) := by
    intro n g hg
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hψ g hg]
  refine ⟨⋃ n, E n, MeasurableSet.iUnion hEm, fun g hg hg1 => Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hjk : j = k := hindex j k y (g y) hj hk (hρ g hg y).symm
    subst hjk
    have h1 : ψ^[j] y ∈ ball p₀ r := hj.1
    have h2 : g (ψ^[j] y) ∈ ball p₀ r := by
      rw [← hψn j g hg]
      exact hk.1
    exact Set.disjoint_left.1 (hball g hg hg1) ⟨_, h1, rfl⟩ h2
  · rw [measure_iUnion hEdisj hEm]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, volume B :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hBpos.ne').symm
      _ ≤ ∑' n, volume (E n) := ENNReal.tsum_le_tsum hEvol

/-- Conjugating by `h` turns an element that commutes with `h * T * h⁻¹` into one that commutes
with `T`. -/
theorem conj_mul_eq_of_mul_eq {G : Type*} [Group G] {g w h T : G} (hw : w = h * T * h⁻¹)
    (hg : g * w = w * g) : h⁻¹ * g * h * T = T * (h⁻¹ * g * h) := by
  have hT : T = h⁻¹ * w * h := by rw [hw]; group
  calc h⁻¹ * g * h * T = h⁻¹ * (g * w) * h := by rw [hT]; group
    _ = h⁻¹ * (w * g) * h := by rw [hg]
    _ = T * (h⁻¹ * g * h) := by rw [hT]; group

/-- Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. Suppose that the conjugates `h⁻¹ g h` of
the elements of `Γ` by an isometry `h` commute with the doubling of the height and preserve a
continuous function `ρ₀` that is positive at some point and that this doubling divides by `4`.
Then there is a measurable set of infinite volume that is disjoint from its translates by the
nontrivial elements of `Γ`. -/
theorem exists_measurableSet_disjoint_volume_eq_top_of_conj_raise
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) {ρ₀ : UpperHalfSpace → ℝ} (hρc : Continuous ρ₀)
    (hρr : ∀ p, ρ₀ (raise p) = ρ₀ p / 4) {p₀ : UpperHalfSpace} (hp₀ : 0 < ρ₀ p₀)
    (hρ : ∀ g ∈ Γ, ∀ p, ρ₀ ((h⁻¹ * g * h) p) = ρ₀ p)
    (hr : ∀ g ∈ Γ, ∀ p, (h⁻¹ * g * h) (raise p) = raise ((h⁻¹ * g * h) p)) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧
      (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' F) F) ∧ volume F = ⊤ := by
  have hconj : ∀ (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace),
      (h⁻¹ * g * h) (h⁻¹ p) = h⁻¹ (g p) := by
    intro g p
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  refine exists_measurableSet_disjoint_volume_eq_top_of_semiconj hfree hpd
    (ρ := fun p => ρ₀ (h⁻¹ p)) (ψ := fun p => h (raise (h⁻¹ p))) (p₀ := h p₀)
    (hρc.comp h⁻¹.continuous)
    (h.continuous.comp (continuous_raise.comp h⁻¹.continuous)).measurable ?_ ?_ ?_ ?_ ?_
  · intro p
    rw [IsometryEquiv.inv_apply_self, hρr]
  · rwa [IsometryEquiv.inv_apply_self]
  · intro g hg p
    rw [← hconj, hρ g hg]
  · intro g hg p
    rw [← hconj, ← hr g hg, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.apply_inv_self]
  · intro A hA
    have h1 : (fun p => h (raise (h⁻¹ p))) ⁻¹' A =
        ⇑(h⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' (raise ⁻¹' (h ⁻¹' A)) := rfl
    have hAm : MeasurableSet (h ⁻¹' A) := h.continuous.measurable hA
    rw [h1, (measurePreserving_isometryEquiv h⁻¹).measure_preimage
      (continuous_raise.measurable hAm).nullMeasurableSet, volume_preimage_raise hAm,
      (measurePreserving_isometryEquiv h).measure_preimage hA.nullMeasurableSet]
    calc volume A = 1 * volume A := (one_mul _).symm
      _ ≤ 4 * volume A := by gcongr; norm_num

/-! ### Groups with a nontrivial central element -/

/-- **A group with a nontrivial centre has infinite covolume.** Let `Γ` be a group of isometries
of hyperbolic 3-space that acts freely and such that every closed ball meets only finitely many
of its translates. If a nontrivial element of `Γ` commutes with every element of `Γ`, there is a
measurable set of infinite volume that is disjoint from its translates by the nontrivial elements
of `Γ`. -/
theorem exists_measurableSet_disjoint_volume_eq_top_of_central
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {z : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hz : z ∈ Γ) (hz1 : z ≠ 1)
    (hc : ∀ g ∈ Γ, g * z = z * g) :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧
      (∀ g ∈ Γ, g ≠ 1 → Disjoint (g '' F) F) ∧ volume F = ⊤ := by
  have continuous_z : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp continuous_coords
  have continuous_t : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp continuous_coords
  -- the square of `z` is a central Möbius transformation without fixed points
  have hw : z * z ∈ Γ := Γ.mul_mem hz hz
  have hw1 : z * z ≠ 1 := by
    intro h
    obtain ⟨p, hp⟩ := exists_apply_eq_self_of_mul_self_eq_one h
    exact hz1 (hfree z hz p hp)
  have hwc : ∀ g ∈ Γ, g * (z * z) = z * z * g := by
    intro g hg
    rw [← mul_assoc, hc g hg, mul_assoc, hc g hg, mul_assoc]
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self z
  have hnofix : ¬∃ p : UpperHalfSpace, B • p = p := by
    rintro ⟨p, hp⟩
    exact hw1 (hfree _ hw p (by rw [hB]; exact hp))
  rw [exists_smul_eq_self_iff] at hnofix
  push Not at hnofix
  obtain ⟨-, -, hell⟩ := hnofix
  have htr : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = B 0 0 + B 1 1 := Matrix.trace_fin_two _
  by_cases hpar : (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · -- the parabolic case: the height is invariant
    rw [htr] at hpar
    have h2 : |(B 0 0 + B 1 1).re| = 2 := le_antisymm hpar.2 (hell hpar.1)
    have h3 : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
        (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
      rw [htr]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 h2 with h | h
      · exact Or.inl (Complex.ext (by simpa using h) (by simpa using hpar.1))
      · exact Or.inr (Complex.ext (by simpa using h) (by simpa using hpar.1))
    obtain ⟨A, hA⟩ := (exists_moebius_eq_conj_translation_iff B).2 ⟨by rw [← hB]; exact hw1, h3⟩
    rw [← hB, moebius_affineMatrix_zero_one] at hA
    have hk : ∀ g ∈ Γ, (moebius A)⁻¹ * g * moebius A * translation 1 =
        translation 1 * ((moebius A)⁻¹ * g * moebius A) := fun g hg =>
      conj_mul_eq_of_mul_eq hA (hwc g hg)
    refine exists_measurableSet_disjoint_volume_eq_top_of_conj_raise hfree hpd (moebius A)
      (ρ₀ := fun p => 1 / p.t ^ 2) (p₀ := UpperHalfSpace.mk 0 1 one_pos) ?_ ?_ ?_ ?_ ?_
    · exact continuous_const.div (continuous_t.pow 2) fun p => (pow_pos p.t_pos 2).ne'
    · intro p
      have := p.t_pos
      change 1 / (raise p).t ^ 2 = 1 / p.t ^ 2 / 4
      rw [raise_t]
      field_simp
      norm_num
    · rw [mk_t]
      norm_num
    · intro g hg p
      rw [apply_t_eq_of_commute_translation (hk g hg)]
    · intro g hg p
      exact apply_raise_of_forall_t_eq (apply_t_eq_of_commute_translation (hk g hg)) p
  · -- the loxodromic case: the quotient `|z|² / t²` is invariant
    obtain ⟨u, hu, A, hA⟩ := (exists_moebius_eq_conj_dilation_iff B).2 hpar
    rw [← hB] at hA
    have hk : ∀ g ∈ Γ, (moebius A)⁻¹ * g * moebius A * moebius (affineMatrix u 0) =
        moebius (affineMatrix u 0) * ((moebius A)⁻¹ * g * moebius A) := fun g hg =>
      conj_mul_eq_of_mul_eq hA (hwc g hg)
    refine exists_measurableSet_disjoint_volume_eq_top_of_conj_raise hfree hpd (moebius A)
      (ρ₀ := fun p => Complex.normSq p.z / p.t ^ 2) (p₀ := UpperHalfSpace.mk 1 1 one_pos)
      ?_ ?_ ?_ ?_ ?_
    · exact (Complex.continuous_normSq.comp continuous_z).div (continuous_t.pow 2) fun p =>
        (pow_pos p.t_pos 2).ne'
    · intro p
      have := p.t_pos
      change Complex.normSq (raise p).z / (raise p).t ^ 2 = Complex.normSq p.z / p.t ^ 2 / 4
      rw [raise_t, raise_z]
      field_simp
      norm_num
    · rw [mk_t, mk_z]
      norm_num
    · intro g hg p
      exact normSq_div_eq_of_commute_affineMatrix hu (hk g hg) p
    · intro g hg p
      exact apply_raise_of_commute_affineMatrix hu (hk g hg) p

/-- **A complete hyperbolic structure whose group has a nontrivial centre has infinite volume.**
If a nontrivial element `z` of the group `Γ` of a complete hyperbolic structure commutes with
every element of `Γ`, the volume of the structure is infinite. -/
theorem CompleteStructure.volume_eq_top_of_central {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (z : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hz : z ∈ S.Γ)
    (hz1 : z ≠ 1) (hc : ∀ g ∈ S.Γ, g * z = z * g) : S.volume = ⊤ := by
  obtain ⟨F, hFm, hFd, hFv⟩ := exists_measurableSet_disjoint_volume_eq_top_of_central S.free
    S.properlyDiscontinuous hz hz1 hc
  refine top_unique ?_
  rw [← hFv]
  exact le_iSup₂ (f := fun B _ => MeasureTheory.volume B) F ⟨hFm, hFd⟩

end Hyperbolic

end
