/-
The colours on the two sides of the curves of a plane diagram.
-/
import Canon.Diagram.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Colouring
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.PlaneBox

/-!
# The colours on the two sides of the curves of a plane diagram

In a checkerboard colouring of the plane for a plane diagram, the two sides of a curve near a point
that is no crossing have different colours.  So one of the two directions of the curve has black on
its left and white on its right, and it is the same direction at all points nearby.

## Main definitions and results

* `FurtherProofs.SingularCube.IsColouring`: the colouring changes where a segment crosses the
  diagram.
* `FurtherProofs.SingularCube.HasBlackLeft`: black lies on the left and white on the right of a
  vector.
* `FurtherProofs.SingularCube.IsColouring.hasBlackLeft_or`: one of the two directions of a curve
  has black on its left.
* `FurtherProofs.SingularCube.IsColouring.eventually_hasBlackLeft`: it is the same direction
  nearby.
-/

open Set Filter Topology Diagram
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- The colouring `c` of the plane is a checkerboard colouring for the plane diagram `D`: two
points have one colour if the segment between them misses the diagram, and different colours if
the segment crosses the diagram at one point of its circles, transversally. -/
structure IsColouring (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2) → Bool) : Prop where
  eq_of_disjoint : ∀ x y, (∀ i t, D i t ∉ segment ℝ x y) → c x = c y
  ne_of_cross : ∀ x y j s, (∀ i t, D i t ≠ x) → (∀ i t, D i t ≠ y) → D j s ∈ segment ℝ x y →
    (∀ i t, D i t ∈ segment ℝ x y → SameParam i j t s) →
      planeDet (deriv (D j) s) (y - x) ≠ 0 → c x ≠ c y

/-- At the point `x` of the plane black lies on the left of the vector `v` and white on its
right. -/
def HasBlackLeft (c : EuclideanSpace ℝ (Fin 2) → Bool) (x v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε, c (x + r • leftTurn v) = true ∧ c (x - r • leftTurn v) = false

/-- The quarter turn of a multiple. -/
theorem leftTurn_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    leftTurn (a • v) = a • leftTurn v := by
  ext k
  fin_cases k <;> simp [leftTurn]

/-- The signed area of a vector and its quarter turn. -/
theorem planeDet_leftTurn {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < planeDet v (leftTurn v) := by
  have h : planeDet v (leftTurn v) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [planeDet, leftTurn, sq]
  rw [h]
  positivity

/-- The quarter turn is smooth. -/
theorem contDiff_leftTurn : ContDiff ℝ ∞ leftTurn := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).neg
  · exact contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))

/-- A positive multiple has the same colours on its sides. -/
theorem HasBlackLeft.smul {c : EuclideanSpace ℝ (Fin 2) → Bool} {x v : EuclideanSpace ℝ (Fin 2)}
    (h : HasBlackLeft c x v) {a : ℝ} (ha : 0 < a) : HasBlackLeft c x (a • v) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε / a, div_pos hε ha, fun r hr => ?_⟩
  rw [leftTurn_smul, smul_smul]
  exact h _ ⟨mul_pos hr.1 ha, (lt_div_iff₀ ha).1 hr.2⟩

/-- Black does not lie on the left of a vector and of the opposite vector. -/
theorem HasBlackLeft.not_neg {c : EuclideanSpace ℝ (Fin 2) → Bool}
    {x v : EuclideanSpace ℝ (Fin 2)} (h : HasBlackLeft c x v) : ¬ HasBlackLeft c x (-v) := by
  rintro ⟨ε', hε', h'⟩
  obtain ⟨ε, hε, h⟩ := h
  have hr : min ε ε' / 2 ∈ Ioo 0 ε ∧ min ε ε' / 2 ∈ Ioo 0 ε' := by
    have := lt_min hε hε'
    exact ⟨⟨by linarith, by linarith [min_le_left ε ε']⟩,
      ⟨by linarith, by linarith [min_le_right ε ε']⟩⟩
  have h1 := (h _ hr.1).1
  have h2 := (h' _ hr.2).2
  rw [← neg_one_smul ℝ v, leftTurn_smul, smul_comm, neg_one_smul, sub_neg_eq_add, h1] at h2
  exact Bool.noConfusion h2

variable (D : PlaneDiagram n)

/-- The lines across a curve of the diagram span the plane with the curve. -/
theorem exists_hasStrictFDerivAt (j : Fin n) (s₀ : ℝ) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ a b : ℝ, A (a, b) = a • deriv (D j) s₀ + b • leftTurn (deriv (D j) s₀)) ∧
        HasStrictFDerivAt (fun p : ℝ × ℝ => D j p.1 + p.2 • leftTurn (deriv (D j) p.1))
          (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (s₀, 0) := by
  have hlt : ContDiff ℝ ∞ fun s => leftTurn (deriv (D j) s) :=
    contDiff_leftTurn.comp ((contDiff_infty_iff_deriv.1 (D.contDiff j)).2)
  have h1 := (((D.contDiff j).hasStrictDerivAt (by simp) (x := s₀)).hasStrictFDerivAt.comp
    (s₀, (0 : ℝ)) (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have h2 := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s₀, (0 : ℝ)))).smul
    ((hlt.hasStrictDerivAt (by simp) (x := s₀)).hasStrictFDerivAt.comp (s₀, (0 : ℝ))
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have hv : deriv (D j) s₀ ≠ 0 := D.deriv_ne_zero j s₀
  have h3 := h1.add h2
  set L := ContinuousLinearMap.toSpanSingleton ℝ (deriv (D j) s₀) ∘L
    ContinuousLinearMap.fst ℝ ℝ ℝ + _ with hL
  have hLa : ∀ a b : ℝ, L (a, b) = a • deriv (D j) s₀ + b • leftTurn (deriv (D j) s₀) :=
    fun a b => by simp [hL]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hLa] at hab
    have h5 : b * planeDet (deriv (D j) s₀) (leftTurn (deriv (D j) s₀)) = 0 := by
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hab
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hab
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at e0 e1
      rw [planeDet]
      linear_combination deriv (D j) s₀ 0 * e1 - deriv (D j) s₀ 1 * e0
    have hb : b = 0 := (mul_eq_zero.1 h5).resolve_right (planeDet_leftTurn hv).ne'
    rw [hb, zero_smul, add_zero] at hab
    rw [hb, (smul_eq_zero.1 hab).resolve_right hv]
    rfl
  let A := (LinearMap.linearEquivOfInjective (L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hinj
    (by simp)).toContinuousLinearEquiv
  have hA : (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L := ContinuousLinearMap.ext fun _ => rfl
  exact ⟨A, hLa, hA ▸ h3⟩

/-- **A band around a curve.**  Near a point of the diagram that is no crossing, the diagram meets
the lines across the curve on the curve only. -/
theorem exists_band {j : Fin n} {s₀ : ℝ} (hs : ∀ i t, D i t = D j s₀ → SameParam i j t s₀) :
    ∃ ε > (0 : ℝ), ∀ s r : ℝ, |s - s₀| < ε → |r| < ε → ∀ i t,
      D i t = D j s + r • leftTurn (deriv (D j) s) → r = 0 ∧ SameParam i j t s := by
  obtain ⟨A, -, hA⟩ := exists_hasStrictFDerivAt D j s₀
  obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds_of_injective_fderiv hA A.injective
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have hev := StatementNotions.StateSurfaceGuts.eventually_param D
    (P := fun i t => i = j ∧ ∃ k : ℤ, |t + k * (2 * Real.pi) - s₀| < δ) (y := D j s₀)
    (fun i k t => by
      rintro ⟨hi, m, hm⟩
      exact ⟨hi, k + m, by push_cast; rwa [add_mul, ← add_assoc]⟩)
    (fun i t ht => by
      obtain ⟨hi, k, hk⟩ := hs i t ht
      have hc : ContinuousAt (fun u : ℝ => |u + (-k : ℤ) * (2 * Real.pi) - s₀|) t := by fun_prop
      filter_upwards [hc.eventually_lt_const (u := δ) (by
        push_cast
        rw [show t + -(k : ℝ) * (2 * Real.pi) - s₀ = 0 by linarith, abs_zero]
        exact hδ)] with u hu using ⟨hi, -k, hu⟩)
  have hcont : Continuous fun p : ℝ × ℝ => D j p.1 + p.2 • leftTurn (deriv (D j) p.1) :=
    ((D.contDiff j).continuous.comp continuous_fst).add (continuous_snd.smul
      ((contDiff_leftTurn.continuous.comp ((D.contDiff j).continuous_deriv (by simp))).comp
        continuous_fst))
  have hev2 := (hcont.tendsto' (s₀, 0) (D j s₀) (by simp)).eventually hev
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev2
  refine ⟨min ε δ, lt_min hε hδ, fun s r h h' i t ht => ?_⟩
  have hsr : dist (s, r) (s₀, (0 : ℝ)) < min ε δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt h h'
  obtain ⟨hi, k, hk⟩ := hεU (hsr.trans_le (min_le_left _ _)) i t ht
  have hst : SameParam i j t (t + k * (2 * Real.pi)) := ⟨hi, -k, by push_cast; ring⟩
  have he := @hinj (t + k * (2 * Real.pi), 0) (hδU (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero]
      exact max_lt hk hδ)) (s, r) (hδU (hsr.trans_le (min_le_right _ _))) (by
    dsimp only
    rw [zero_smul, add_zero, ← D.apply_eq_of_sameParam hst, ht])
  rw [Prod.mk.injEq] at he
  exact ⟨he.2.symm, he.1 ▸ hst⟩

/-- The diagram is a closed set. -/
theorem isClosed_diagram : IsClosed {x | ∃ i t, D i t = x} := by
  have h : {x | ∃ i t, D i t = x} = ⋃ i, D i '' Icc 0 (2 * Real.pi) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    refine exists_congr fun i => ⟨fun ⟨t, ht⟩ => ?_, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    rw [zsmul_eq_mul, zero_add] at hk
    exact ⟨_, Ico_subset_Icc_self hk, by rw [(D.periodic i).int_mul k t, ht]⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (D.contDiff i).continuous).isClosed

namespace IsColouring

variable {D} {c : EuclideanSpace ℝ (Fin 2) → Bool} (hc : IsColouring D c)
include hc

/-- Near a point off the diagram the colour is constant. -/
theorem eventually_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i t, D i t ≠ x) :
    ∀ᶠ y in 𝓝 x, c y = c x := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (isClosed_diagram D).isOpen_compl x
    (by rintro ⟨i, t, ht⟩; exact hx i t ht)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact hc.eq_of_disjoint y x fun i t ht =>
    h ((convex_ball x ε).segment_subset hy (Metric.mem_ball_self hε) ht) ⟨i, t, rfl⟩

/-- A line across a curve in a band: on each side the colour is constant, and the two sides have
different colours. -/
theorem band {j : Fin n} {s ε : ℝ} (h : ∀ r : ℝ, |r| < ε → ∀ i t,
      D i t = D j s + r • leftTurn (deriv (D j) s) → r = 0 ∧ SameParam i j t s)
    {r r' : ℝ} (hr : 0 < r) (hrε : r < ε) (hr' : 0 < r') (hrε' : r' < ε) :
    c (D j s + r • leftTurn (deriv (D j) s)) = c (D j s + r' • leftTurn (deriv (D j) s)) ∧
      c (D j s - r • leftTurn (deriv (D j) s)) = c (D j s - r' • leftTurn (deriv (D j) s)) ∧
      c (D j s + r • leftTurn (deriv (D j) s)) ≠ c (D j s - r • leftTurn (deriv (D j) s)) := by
  have hseg : ∀ (a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      w ∈ segment ℝ (D j s + a • leftTurn (deriv (D j) s))
        (D j s + b • leftTurn (deriv (D j) s)) →
        ∃ u ∈ segment ℝ a b, w = D j s + u • leftTurn (deriv (D j) s) := by
    rintro a b _ ⟨l, m, hl, hm, hlm, rfl⟩
    refine ⟨l • a + m • b, ⟨l, m, hl, hm, hlm, rfl⟩, ?_⟩
    rw [show l = 1 - m by linarith]
    module
  have hsub : ∀ u : ℝ, D j s - u • leftTurn (deriv (D j) s) =
      D j s + (-u) • leftTurn (deriv (D j) s) := fun u => by rw [neg_smul, sub_eq_add_neg]
  have hcon : ∀ a b : ℝ, 0 < a * b → |a| < ε → |b| < ε →
      c (D j s + a • leftTurn (deriv (D j) s)) = c (D j s + b • leftTurn (deriv (D j) s)) := by
    intro a b hab ha hb
    refine hc.eq_of_disjoint _ _ fun i t ht => ?_
    obtain ⟨u, ⟨l, m, hl, hm, hlm, rfl⟩, hu⟩ := hseg a b _ ht
    have hu0 := (h (l • a + m • b) (by
      simpa using (convex_ball (0 : ℝ) ε).segment_subset (by simpa using ha) (by simpa using hb)
        ⟨l, m, hl, hm, hlm, rfl⟩) i t hu).1
    simp only [smul_eq_mul] at hu0
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hl.eq_or_lt with h0 | h0
      · subst h0
        nlinarith
      · nlinarith [mul_pos h0 h1, mul_nonneg hm h2.le]
    · rcases hl.eq_or_lt with h0 | h0
      · subst h0
        nlinarith
      · nlinarith [mul_pos h0 (neg_pos.2 h1), mul_nonneg hm (neg_pos.2 h2).le]
  have habs : ∀ {u : ℝ}, 0 < u → u < ε → |u| < ε ∧ |-u| < ε := fun h0 h1 => by
    rw [abs_neg, abs_of_pos h0]
    exact ⟨h1, h1⟩
  refine ⟨hcon r r' (mul_pos hr hr') (habs hr hrε).1 (habs hr' hrε').1, ?_, ?_⟩
  · rw [hsub, hsub]
    exact hcon _ _ (by rw [neg_mul_neg]; exact mul_pos hr hr') (habs hr hrε).2 (habs hr' hrε').2
  · rw [hsub]
    refine hc.ne_of_cross _ _ j s (fun i t ht => hr.ne' (h r (habs hr hrε).1 i t ht).1)
      (fun i t ht => (neg_ne_zero.2 hr.ne') (h (-r) (habs hr hrε).2 i t ht).1)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩ (fun i t ht => ?_) ?_
    · obtain ⟨u, hu, he⟩ := hseg _ _ _ ht
      refine (h u ?_ i t he).2
      simpa using (convex_ball (0 : ℝ) ε).segment_subset (by simpa using (habs hr hrε).1)
        (by simpa using (habs hr hrε).1) hu
    · have e : D j s + -r • leftTurn (deriv (D j) s) - (D j s + r • leftTurn (deriv (D j) s)) =
          (-(2 * r)) • leftTurn (deriv (D j) s) := by module
      rw [e]
      have hp := planeDet_leftTurn (D.deriv_ne_zero j s)
      have e2 : planeDet (deriv (D j) s) ((-(2 * r)) • leftTurn (deriv (D j) s)) =
          -(2 * r) * planeDet (deriv (D j) s) (leftTurn (deriv (D j) s)) := by
        simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [e2]
      exact mul_ne_zero (by linarith) hp.ne'

/-- The colour of one point of a band tells which direction of the curve has black on its left. -/
theorem hasBlackLeft_of_band {j : Fin n} {s ε r : ℝ} (h : ∀ r : ℝ, |r| < ε → ∀ i t,
      D i t = D j s + r • leftTurn (deriv (D j) s) → r = 0 ∧ SameParam i j t s)
    (hr : 0 < r) (hrε : r < ε) :
    (c (D j s + r • leftTurn (deriv (D j) s)) = true →
        HasBlackLeft c (D j s) (deriv (D j) s)) ∧
      (c (D j s + r • leftTurn (deriv (D j) s)) = false →
        HasBlackLeft c (D j s) (-deriv (D j) s)) := by
  refine ⟨fun hcol => ⟨ε, hr.trans hrε, fun r' hr' => ?_⟩,
    fun hcol => ⟨ε, hr.trans hrε, fun r' hr' => ?_⟩⟩ <;>
  obtain ⟨h3, -, h5⟩ := hc.band h hr'.1 hr'.2 hr hrε <;> rw [hcol] at h3 <;> rw [h3] at h5
  · exact ⟨h3, by simpa using h5.symm⟩
  · rw [← neg_one_smul ℝ (deriv (D j) s), leftTurn_smul, smul_comm, neg_one_smul, sub_neg_eq_add,
      ← sub_eq_add_neg]
    exact ⟨by simpa using h5.symm, h3⟩

/-- **One of the two directions of a curve has black on its left**, at every point of the diagram
that is no crossing. -/
theorem hasBlackLeft_or {j : Fin n} {s : ℝ} (hs : ∀ i t, D i t = D j s → SameParam i j t s) :
    HasBlackLeft c (D j s) (deriv (D j) s) ∨ HasBlackLeft c (D j s) (-deriv (D j) s) := by
  obtain ⟨ε, hε, h⟩ := exists_band D hs
  have hb := hc.hasBlackLeft_of_band (h s · (by rw [sub_self, abs_zero]; exact hε)) (half_pos hε)
    (half_lt_self hε)
  rcases hcol : c (D j s + (ε / 2) • leftTurn (deriv (D j) s)) with _ | _
  · exact Or.inr (hb.2 hcol)
  · exact Or.inl (hb.1 hcol)

/-- **The direction with black on its left is the same nearby.** -/
theorem eventually_hasBlackLeft {j : Fin n} {s₀ : ℝ}
    (hs : ∀ i t, D i t = D j s₀ → SameParam i j t s₀) : ∀ᶠ s in 𝓝 s₀,
      (HasBlackLeft c (D j s₀) (deriv (D j) s₀) → HasBlackLeft c (D j s) (deriv (D j) s)) ∧
        (HasBlackLeft c (D j s₀) (-deriv (D j) s₀) →
          HasBlackLeft c (D j s) (-deriv (D j) s)) := by
  obtain ⟨ε, hε, h⟩ := exists_band D hs
  have h2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have h0 : |s₀ - s₀| < ε := by rw [sub_self, abs_zero]; exact hε
  have hcont : Continuous fun s => D j s + (ε / 2) • leftTurn (deriv (D j) s) :=
    (D.contDiff j).continuous.add ((contDiff_leftTurn.continuous.comp
      ((D.contDiff j).continuous_deriv (by simp))).const_smul (ε / 2))
  have hev := hcont.continuousAt.eventually (hc.eventually_eq (x := D j s₀ + (ε / 2) •
    leftTurn (deriv (D j) s₀)) fun i t ht => (half_pos hε).ne' (h s₀ _ h0 h2 i t ht).1)
  filter_upwards [hev, Metric.ball_mem_nhds s₀ hε] with s hcs hsε
  have hb := hc.hasBlackLeft_of_band (h s · hsε) (half_pos hε) (half_lt_self hε)
  have hb0 := hc.hasBlackLeft_of_band (h s₀ · h0) (half_pos hε) (half_lt_self hε)
  rw [hcs] at hb
  rcases hcol : c (D j s₀ + (ε / 2) • leftTurn (deriv (D j) s₀)) with _ | _
  · exact ⟨fun h' => absurd (hb0.2 hcol) h'.not_neg, fun _ => hb.2 hcol⟩
  · exact ⟨fun _ => hb.1 hcol, fun h' => absurd h' (hb0.1 hcol).not_neg⟩

end IsColouring

end FurtherProofs.SingularCube
