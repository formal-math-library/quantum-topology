/-
The slide of the ends of a strip along the knot.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Bend
import Canon.Lemmas.Topology.ProductEnd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Slides

A strip runs across the boundary of a square, all the way round except for a gap at the bottom, and
the knot passes along its edges and turns off at its ends.  The ends can be pulled back to the top,
by a motion that keeps the knot.

## Main definitions

* `FurtherProofs.HaydenSundberg.Plumbing.boundaryStrip j μ`: the part of the strip above the
  slope `-μ`, in the coordinates `j`.
* `FurtherProofs.HaydenSundberg.Plumbing.boundaryEnds j μ`: its ends.
* `FurtherProofs.HaydenSundberg.Plumbing.BoundsStrip j μ K`: the knot near this strip.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.exists_slide`: the motion.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The strip across the boundary of the unit square, above the slope `-μ`. -/
def boundaryStrip (j : ℝ × ℝ × ℝ → S3) (μ : ℝ) : Set S3 :=
  j '' {q | ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ 0 ≤ q.2.2 + μ * |q.2.1|}

/-- The two ends of this strip. -/
def boundaryEnds (j : ℝ × ℝ × ℝ → S3) (μ : ℝ) : Set S3 :=
  j '' {q | ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ q.2.2 + μ * |q.2.1| = 0}

/-- Near the strip above the slope `-μ` the set `K` consists of its edges and of the lines in which
its ends go on. -/
def BoundsStrip (j : ℝ × ℝ × ℝ → S3) (μ : ℝ) (K : Set S3) : Prop :=
  ∀ q : ℝ × ℝ × ℝ, |q.1| < 2 → 7 / 8 ≤ ‖q.2‖ → ‖q.2‖ ≤ 8 / 7 →
    (j q ∈ K ↔ ‖q.2‖ = 1 ∧ (|q.1| = 1 ∧ 0 ≤ q.2.2 + μ * |q.2.1| ∨
      1 ≤ |q.1| ∧ q.2.2 + μ * |q.2.1| = 0))

section Coordinates

private theorem max_one_pos (x : ℝ) : 0 < max x 1 := lt_max_of_lt_right one_pos

/-- The plane with straight lines for the edges of a strip and the lines in which they go on. -/
private def bendEdges : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 * max |p.2| 1, p.2 / max |p.1 * max |p.2| 1| 1)
  invFun p := (p.1 / max |p.2 * max |p.1| 1| 1, p.2 * max |p.1| 1)
  left_inv p := by
    simp only [div_mul_cancel₀ _ (max_one_pos _).ne', mul_div_cancel_right₀ _ (max_one_pos _).ne']
  right_inv p := by
    simp only [div_mul_cancel₀ _ (max_one_pos _).ne', mul_div_cancel_right₀ _ (max_one_pos _).ne']
  continuous_toFun := (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * max |p.2| 1).prodMk
    (Continuous.div (by fun_prop) (by fun_prop) fun _ => (max_one_pos _).ne')
  continuous_invFun := (Continuous.div (by fun_prop) (by fun_prop) fun _ =>
    (max_one_pos _).ne').prodMk (by fun_prop)

/-- In the straight plane the two edges and the lines in which they go on are `|p.1| = 1`. -/
private theorem abs_fst_eq_one_iff {v s : ℝ} : |v| = 1 ↔
    |(bendEdges (v, s)).1| = 1 ∧ |(bendEdges (v, s)).2| ≤ 1 ∨
      1 ≤ |(bendEdges (v, s)).1| ∧ |(bendEdges (v, s)).2| = 1 := by
  obtain ⟨⟨u, t⟩, h⟩ := bendEdges.symm.surjective (v, s)
  have hu : v = u / max |t * max |u| 1| 1 := (congrArg Prod.fst h).symm
  rw [← h, bendEdges.apply_symm_apply, hu, abs_div, abs_of_pos (max_one_pos _),
    div_eq_one_iff_eq (max_one_pos _).ne', abs_mul, abs_of_pos (max_one_pos _)]
  dsimp only
  rcases lt_or_ge |u| 1 with h1 | h1
  · have h2 := le_max_right (|t| * max |u| 1) 1
    constructor
    · intro h3; linarith
    · rintro (⟨h3, -⟩ | ⟨h3, -⟩) <;> linarith
  rw [max_eq_left h1]
  constructor
  · intro h2
    rcases max_choice (|t| * |u|) 1 with h3 | h3
    · rw [h3] at h2
      exact .inr ⟨h1, by nlinarith⟩
    · rw [h3] at h2
      have := le_max_left (|t| * |u|) 1
      rw [h3, h2, mul_one] at this
      exact .inl ⟨h2, this⟩
  · rintro (⟨h2, h3⟩ | ⟨-, h3⟩)
    · rw [h2, mul_one, max_eq_right h3]
    · rw [h3, one_mul, max_eq_left h1]

/-- The square is kept, point by point. -/
private theorem bendEdges_iff {P : ℝ × ℝ → Prop} (hP : ∀ p, P p → |p.1| ≤ 1 ∧ |p.2| ≤ 1)
    (p : ℝ × ℝ) : P (bendEdges p) ↔ P p := by
  have key : ∀ q : ℝ × ℝ, P q → bendEdges q = q := fun q hq => by
    obtain ⟨h1, h2⟩ := hP q hq
    show (q.1 * max |q.2| 1, q.2 / max |q.1 * max |q.2| 1| 1) = q
    rw [max_eq_right h2, mul_one, max_eq_right h1, div_one]
  refine ⟨fun h => ?_, fun h => by rwa [key p h]⟩
  rwa [bendEdges.injective (key _ h)] at h

/-- The point on the ray to `(s, 1 - m * |s|)` at the distance `exp ρ` from the centre. -/
private def rayAt (m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.2 / ‖(p.1, 1 - m * |p.1|)‖) • (p.1, 1 - m * |p.1|)

private theorem norm_ray_pos (m s : ℝ) : 0 < ‖(s, 1 - m * |s|)‖ :=
  norm_pos_iff.2 fun h => by
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    simp at h

private theorem norm_rayAt (m s ρ : ℝ) : ‖rayAt m (s, ρ)‖ = Real.exp ρ := by
  have h := norm_ray_pos m s
  rw [rayAt, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h.ne']

/-- The slope of a ray. -/
private theorem rayAt_eq (m s ρ : ℝ) : ∃ k > 0, (rayAt m (s, ρ)).1 = k * s ∧
    ∀ n, (rayAt m (s, ρ)).2 + n * |(rayAt m (s, ρ)).1| = k * (1 + (n - m) * |s|) := by
  have h := div_pos (Real.exp_pos ρ) (norm_ray_pos m s)
  refine ⟨_, h, rfl, fun n => ?_⟩
  show _ * (1 - m * |s|) + n * |_ * s| = _
  rw [abs_mul, abs_of_pos h]
  ring

/-- The rays and distances are coordinates of the part of the plane above the slope `-m`. -/
private theorem isOpenEmbedding_rayAt (m : ℝ) : IsOpenEmbedding (rayAt m) ∧
    ∀ p : ℝ × ℝ, 0 < p.2 + m * |p.1| → p ∈ range (rayAt m) := by
  have h1 : ∀ p : ℝ × ℝ, 0 < p.2 + m * |p.1| → 0 < ‖p‖ := fun p hp =>
    norm_pos_iff.2 fun h => by simp [h] at hp
  have h2 : ∀ p : ℝ × ℝ, 0 < p.2 + m * |p.1| →
      rayAt m (p.1 / (p.2 + m * |p.1|), Real.log ‖p‖) = p := fun p hp => by
    have h2 : (p.1 / (p.2 + m * |p.1|), 1 - m * |p.1 / (p.2 + m * |p.1|)|) =
        (p.2 + m * |p.1|)⁻¹ • p := by
      refine Prod.ext (div_eq_inv_mul _ _) ?_
      show _ = _ * p.2
      rw [abs_div, abs_of_pos hp]
      field_simp
      ring
    rw [rayAt, h2, norm_smul, Real.exp_log (h1 p hp), smul_smul, norm_inv,
      Real.norm_of_nonneg hp.le]
    have := (h1 p hp).ne'
    conv_rhs => rw [← one_smul ℝ p]
    congr 1
    field_simp
  let e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := rayAt m
      invFun := fun p => (p.1 / (p.2 + m * |p.1|), Real.log ‖p‖)
      source := univ
      target := {p | 0 < p.2 + m * |p.1|}
      map_source' := fun p _ => by
        obtain ⟨k, hk, -, h⟩ := rayAt_eq m p.1 p.2
        rw [mem_ofPred_eq, h, sub_self, zero_mul, add_zero, mul_one]
        exact hk
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        obtain ⟨k, hk, h, h'⟩ := rayAt_eq m p.1 p.2
        rw [h', h, sub_self, zero_mul, add_zero, mul_one, mul_div_cancel_left₀ _ hk.ne',
          norm_rayAt, Real.log_exp]
      right_inv' := h2
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := ((Real.continuous_exp.comp continuous_snd).div (by fun_prop)
        fun p => (norm_ray_pos m p.1).ne').smul (by fun_prop) |>.continuousOn
      continuousOn_invFun := (continuousOn_fst.div (by fun_prop) fun p hp => ne_of_gt hp).prodMk
        (continuousOn_id.norm.log fun p hp => (h1 p hp).ne') }
  exact ⟨e.isOpenEmbedding rfl, fun p hp => ⟨_, h2 p hp⟩⟩

/-- The point with the straight coordinates `p.1` at the distance `exp p.2`. -/
private def slidePoint (m : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  ((bendEdges p.1).1, rayAt m ((bendEdges p.1).2, p.2))

private theorem isOpenEmbedding_slidePoint (m : ℝ) : IsOpenEmbedding (slidePoint m) :=
  (IsOpenEmbedding.id.prodMap (isOpenEmbedding_rayAt m).1).comp
    ((bendEdges.prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.prodAssoc ℝ ℝ ℝ)).isOpenEmbedding

private theorem mem_range_slidePoint {m : ℝ} {q : ℝ × ℝ × ℝ} (h : 0 < q.2.2 + m * |q.2.1|) :
    q ∈ range (slidePoint m) := by
  obtain ⟨p, hp⟩ := (isOpenEmbedding_rayAt m).2 q.2 h
  refine ⟨(bendEdges.symm (q.1, p.1), p.2), ?_⟩
  rw [slidePoint, bendEdges.apply_symm_apply]
  exact Prod.ext rfl hp

end Coordinates

section Slide

variable {j : ℝ × ℝ × ℝ → S3} {m n c v s ρ : ℝ}

/-- The strip and its ends in the straight coordinates. -/
private theorem slidePoint_mem_iff (hj : Injective j) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : (m - n) * c = 1) :
    (j (slidePoint m ((v, s), ρ)) ∈ boundaryStrip j n ↔ ρ = 0 ∧ |v| ≤ 1 ∧ |s| ≤ c) ∧
      (j (slidePoint m ((v, s), ρ)) ∈ boundaryEnds j n ↔ ρ = 0 ∧ |v| ≤ 1 ∧ |s| = c) := by
  obtain ⟨k, hk, -, hk'⟩ := rayAt_eq m (bendEdges (v, s)).2 ρ
  have h1 : ∀ x : ℝ, k * (1 + (n - m) * x) = k * (m - n) * (c - x) := fun x => by
    linear_combination -k * h
  have h2 : 0 < k * (m - n) := mul_pos hk (pos_of_mul_pos_left (h ▸ one_pos) hc.le)
  constructor
  · refine hj.mem_set_image.trans ?_
    show ‖rayAt m _‖ = 1 ∧ _ ∧ 0 ≤ (rayAt m _).2 + n * |(rayAt m _).1| ↔ _
    rw [norm_rayAt, Real.exp_eq_one_iff, hk', h1, mul_nonneg_iff_of_pos_left h2, sub_nonneg]
    exact and_congr_right' (bendEdges_iff (P := fun p => |p.1| ≤ 1 ∧ |p.2| ≤ c)
      (fun p hp => ⟨hp.1, hp.2.trans hc1⟩) (v, s))
  · refine hj.mem_set_image.trans ?_
    show ‖rayAt m _‖ = 1 ∧ _ ∧ (rayAt m _).2 + n * |(rayAt m _).1| = 0 ↔ _
    rw [norm_rayAt, Real.exp_eq_one_iff, hk', h1, mul_eq_zero, or_iff_right h2.ne', sub_eq_zero,
      eq_comm (a := c)]
    exact and_congr_right' (bendEdges_iff (P := fun p => |p.1| ≤ 1 ∧ |p.2| = c)
      (fun p hp => ⟨hp.1, hp.2.trans_le hc1⟩) (v, s))

/-- The knot in the straight coordinates. -/
private theorem slidePoint_mem_knot_iff {K : Set S3} {μ : ℝ} (hK : BoundsStrip j μ K)
    (hv : |v| ≤ 5 / 4) (hs : |s| ≤ 5 / 4) (hρ : |ρ| ≤ 1 / 8) :
    j (slidePoint (μ + 1) ((v, s), ρ)) ∈ K ↔ ρ = 0 ∧ |v| = 1 := by
  obtain ⟨k, hk, -, hk'⟩ := rayAt_eq (μ + 1) (bendEdges (v, s)).2 ρ
  have h1 : |(bendEdges (v, s)).1| < 2 := by
    show |v * max |s| 1| < 2
    rw [abs_mul, abs_of_pos (max_one_pos _)]
    have : max |s| 1 ≤ 5 / 4 := max_le hs (by norm_num)
    nlinarith [abs_nonneg v, max_one_pos |s|]
  obtain ⟨h2, h3⟩ := abs_le.1 hρ
  refine (hK _ h1 ?_ ?_).trans ?_
  · show _ ≤ ‖rayAt _ _‖
    rw [norm_rayAt]
    linarith [Real.add_one_le_exp ρ]
  · show ‖rayAt _ _‖ ≤ _
    rw [norm_rayAt]
    have h4 : Real.exp ρ * Real.exp (-ρ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp (-ρ), Real.exp_pos ρ]
  · show ‖rayAt _ _‖ = 1 ∧ (|(bendEdges (v, s)).1| = 1 ∧ 0 ≤ (rayAt _ _).2 + μ * |(rayAt _ _).1| ∨
      1 ≤ |(bendEdges (v, s)).1| ∧ (rayAt _ _).2 + μ * |(rayAt _ _).1| = 0) ↔ _
    rw [norm_rayAt, Real.exp_eq_one_iff, hk', abs_fst_eq_one_iff (v := v) (s := s),
      mul_nonneg_iff_of_pos_left hk, mul_eq_zero, or_iff_right hk.ne']
    refine and_congr_right' (or_congr (and_congr_right' ?_) (and_congr_right' ?_))
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith

/-- The motion of the straight coordinate along the strip: the ends, at `± 1`, go to `± c`. -/
private def slideFamily (hc : 0 < c) (hc1 : c ≤ 1) :
    BendFamily (ℝ × ℝ × unitInterval) (-(5 / 4)) (5 / 4) where
  u _ := -1
  v _ := 1
  r _ := -c
  s _ := c
  a x := cutoff 1 (5 / 4) x.1 * (cutoff 0 (1 / 8) x.2.1 * x.2.2)
  continuous_u := continuous_const
  continuous_v := continuous_const
  continuous_r := continuous_const
  continuous_s := continuous_const
  continuous_a := ((continuous_cutoff _ _).comp continuous_fst).mul
    (((continuous_cutoff _ _).comp (by fun_prop)).mul (by fun_prop))
  isBend _ := ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith,
    iff_of_false (by norm_num) (by linarith)⟩
  mem x := by
    obtain ⟨h1, h2⟩ := cutoff_mem 1 (5 / 4) x.1
    obtain ⟨h3, h4⟩ := cutoff_mem 0 (1 / 8) x.2.1
    have h5 := x.2.2.2
    exact ⟨mul_nonneg h1 (mul_nonneg h3 h5.1), mul_le_one₀ h2 (mul_nonneg h3 h5.1)
      (mul_le_one₀ h4 h5.1 h5.2)⟩

/-- The order of the coordinates. -/
private def reorder : (ℝ × ℝ × unitInterval) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × unitInterval where
  toFun w := (((w.1.1, w.2), w.1.2.1), w.1.2.2)
  invFun w := ((w.1.1.1, w.1.2, w.2), w.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A homeomorphism of the product with the interval that keeps the times, at the time one. -/
private theorem exists_atOne {X : Type*} [TopologicalSpace X]
    {Ψ : X × unitInterval ≃ₜ X × unitInterval} (h : ∀ p, (Ψ p).2 = p.2) :
    ∃ γ : X ≃ₜ X, ∀ u, Ψ (u, 1) = (γ u, 1) := by
  have h' : ∀ p, (Ψ.symm p).2 = p.2 := fun p => by
    rw [← h (Ψ.symm p), Ψ.apply_symm_apply]
  have h1 : ∀ u, ((Ψ (u, 1)).1, (1 : unitInterval)) = Ψ (u, 1) := fun u =>
    Prod.ext rfl (h (u, 1)).symm
  have h2 : ∀ u, ((Ψ.symm (u, 1)).1, (1 : unitInterval)) = Ψ.symm (u, 1) := fun u =>
    Prod.ext rfl (h' (u, 1)).symm
  exact ⟨{ toFun := fun u => (Ψ (u, 1)).1
           invFun := fun u => (Ψ.symm (u, 1)).1
           left_inv := fun u => by dsimp only; rw [h1, Ψ.symm_apply_apply]
           right_inv := fun u => by dsimp only; rw [h2, Ψ.apply_symm_apply] }, fun u => (h1 u).symm⟩

/-- **Slides.**  The ends of a strip can be pulled back along the knot. -/
theorem exists_slide (hj : IsOpenEmbedding j) {K : Set S3} {μ ν : ℝ} (hμ : 0 ≤ μ + ν)
    (hK : BoundsStrip j μ K) :
    ∃ (Ψ : S3 × unitInterval ≃ₜ S3 × unitInterval) (γ : S3 ≃ₜ S3),
      (∀ u, Ψ (u, 0) = (u, 0)) ∧ (∀ u, Ψ (u, 1) = (γ u, 1)) ∧
      (∀ p, (Ψ p).2 = p.2 ∧ ((Ψ p).1 ∈ K ↔ p.1 ∈ K)) ∧
      ∀ u, (γ u ∈ boundaryStrip j (-ν) ↔ u ∈ boundaryStrip j μ) ∧
        (γ u ∈ boundaryEnds j (-ν) ↔ u ∈ boundaryEnds j μ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (μ + ν + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  have hcν : (μ + 1 - -ν) * c = 1 := by rw [hc]; field_simp; ring
  set F := slideFamily hc0 hc1 with hF
  let J : (ℝ × ℝ × unitInterval) × ℝ → S3 × unitInterval := fun w =>
    (j (slidePoint (μ + 1) ((w.1.1, w.2), w.1.2.1)), w.1.2.2)
  have hJ : IsOpenEmbedding J :=
    ((hj.comp (isOpenEmbedding_slidePoint (μ + 1))).prodMap .id).comp reorder.isOpenEmbedding
  let S : Set ((ℝ × ℝ × unitInterval) × ℝ) :=
    (Icc (-(5 / 4)) (5 / 4) ×ˢ Icc (-(1 / 8)) (1 / 8) ×ˢ univ) ×ˢ Icc (-(5 / 4)) (5 / 4)
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).prod isCompact_Icc
  have hFS : ∀ w ∉ S, F.homeomorph w = w := by
    rintro ⟨⟨v, ρ, t⟩, s⟩ hw
    by_cases hv : |v| ≤ 5 / 4
    · by_cases hρ : |ρ| ≤ 1 / 8
      · refine F.homeomorph_of_notMem ?_
        by_contra! h
        exact hw ⟨⟨abs_le.1 hv, abs_le.1 hρ, mem_univ _⟩, h.1.le, h.2.le⟩
      · refine F.homeomorph_of_eq (.inl ?_) s
        show _ * (cutoff 0 (1 / 8) ρ * _) = (0 : ℝ)
        rw [cutoff_eq_zero (by norm_num) (not_le.1 hρ).le, zero_mul, mul_zero]
    · refine F.homeomorph_of_eq (.inl ?_) s
      show cutoff 1 (5 / 4) v * _ = (0 : ℝ)
      rw [cutoff_eq_zero (by norm_num) (not_le.1 hv).le, zero_mul]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := ProductEnd.exists_conjugate hJ F.homeomorph hS hFS
  have hΨ2 : ∀ p, (Ψ p).2 = p.2 := fun p => by
    by_cases hp : p ∈ range J
    · obtain ⟨w, rfl⟩ := hp
      rw [hΨ]
      rfl
    · rw [hΨ' p hp]
  obtain ⟨γ, hγ⟩ := exists_atOne hΨ2
  refine ⟨Ψ, γ, fun u => ?_, hγ, fun p => ⟨hΨ2 p, ?_⟩, fun u => ?_⟩
  · by_cases hp : (u, 0) ∈ range J
    · obtain ⟨⟨⟨v, ρ, t⟩, s⟩, hw⟩ := hp
      obtain rfl : t = 0 := congrArg Prod.snd hw
      rw [← hw, hΨ, F.homeomorph_of_eq (.inl ?_) s]
      show _ * (_ * ((0 : unitInterval) : ℝ)) = 0
      rw [Icc.coe_zero, mul_zero, mul_zero]
    · exact hΨ' _ hp
  · by_cases hp : p ∈ range J
    · obtain ⟨w, rfl⟩ := hp
      rw [hΨ]
      by_cases hw : w ∈ S
      · obtain ⟨⟨v, ρ, t⟩, s⟩ := w
        obtain ⟨⟨hv, hρ, -⟩, hs⟩ := hw
        exact (slidePoint_mem_knot_iff hK (abs_le.2 hv)
          (abs_le.2 ((F.homeomorph_mem_iff (x := (v, ρ, t)) s).2 hs)) (abs_le.2 hρ)).trans
          (slidePoint_mem_knot_iff hK (abs_le.2 hv) (abs_le.2 hs) (abs_le.2 hρ)).symm
      · rw [hFS w hw]
    · rw [hΨ' p hp]
  · by_cases hp : (u, 1) ∈ range J
    · obtain ⟨⟨⟨v, ρ, t⟩, s⟩, hw⟩ := hp
      obtain rfl : t = 1 := congrArg Prod.snd hw
      obtain rfl : _ = u := congrArg Prod.fst hw
      have h1 : γ (j (slidePoint (μ + 1) ((v, s), ρ))) =
          j (slidePoint (μ + 1) ((v, (F.homeomorph ((v, ρ, 1), s)).2), ρ)) :=
        congrArg Prod.fst ((hγ _).symm.trans (hΨ ((v, ρ, 1), s)))
      rw [h1, (slidePoint_mem_iff hj.injective hc0 hc1 hcν).1,
        (slidePoint_mem_iff hj.injective hc0 hc1 hcν).2,
        (slidePoint_mem_iff hj.injective one_pos le_rfl (by ring)).1,
        (slidePoint_mem_iff hj.injective one_pos le_rfl (by ring)).2]
      have h2 : ρ = 0 → |v| ≤ 1 → IsBend (-(5 / 4)) (5 / 4) (-1) 1 (-c) c ∧
          (F.homeomorph ((v, ρ, 1), s)).2 = bend (-(5 / 4)) (5 / 4) (-1) 1 (-c) c s :=
        fun hρ hv => ⟨F.isBend (v, ρ, 1), congrArg Prod.snd (F.homeomorph_of_one (by
          show cutoff 1 (5 / 4) v * (cutoff 0 (1 / 8) ρ * ((1 : unitInterval) : ℝ)) = 1
          rw [cutoff_eq_one (by norm_num) hv, cutoff_eq_one (by norm_num) (by simp [hρ]),
            Icc.coe_one, mul_one, mul_one]) s)⟩
      refine ⟨and_congr_right fun hρ => and_congr_right fun hv => ?_,
        and_congr_right fun hρ => and_congr_right fun hv => ?_⟩ <;> obtain ⟨h3, h4⟩ := h2 hρ hv
      · rw [h4, abs_le, abs_le, h3.fst_le_iff, h3.le_snd_iff]
      · rw [h4, abs_eq hc0.le, abs_eq zero_le_one, h3.eq_snd_iff, h3.eq_fst_iff]
    · have h1 : γ u = u := congrArg Prod.fst ((hγ u).symm.trans (hΨ' _ hp))
      have key : ∀ n ≤ μ, ∀ q : ℝ × ℝ × ℝ, ‖q.2‖ = 1 → 0 ≤ q.2.2 + n * |q.2.1| → j q ≠ u := by
        rintro n hn q hq h rfl
        have h2 : 0 < q.2.2 + (μ + 1) * |q.2.1| := by
          by_contra! h0
          have h1 : |q.2.1| = 0 := by nlinarith [abs_nonneg q.2.1]
          rw [h1, mul_zero, add_zero] at h h0
          rw [show q.2 = 0 from Prod.ext (abs_eq_zero.1 h1) (le_antisymm h0 h), norm_zero] at hq
          exact zero_ne_one hq
        obtain ⟨w, hw⟩ := mem_range_slidePoint h2
        exact hp ⟨((w.1.1, w.2, 1), w.1.2), by rw [← hw]⟩
      have h2 : ∀ n ≤ μ, u ∉ boundaryStrip j n ∧ u ∉ boundaryEnds j n := fun n hn =>
        ⟨fun ⟨q, hq, h⟩ => key n hn q hq.1 hq.2.2 h, fun ⟨q, hq, h⟩ => key n hn q hq.1 hq.2.2.ge h⟩
      rw [h1]
      exact ⟨iff_of_false (h2 _ (by linarith)).1 (h2 _ le_rfl).1,
        iff_of_false (h2 _ (by linarith)).2 (h2 _ le_rfl).2⟩

end Slide

end FurtherProofs.HaydenSundberg.Plumbing
