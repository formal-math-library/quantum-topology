/-
Loops about a point of the plane, compared by their logarithms.
-/
import Canon.Lemmas.LinkHomotopy.Decide.CircleGenerators
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Loops about a point and their logarithms

A loop about a point `c` of the plane, written as `c + exp (L t)`, is determined up to homotopy off
`c` by the change of the logarithm `L`.  The chord generator `LinkHomotopy.gen`, in which a strand
runs once around a point, can therefore be represented by any triangle about the point.

## Main results

* `homotopicIn_of_exp`: loops with logarithms that start and end alike are homotopic.
* `poly_split`: a closed polygon is the product of its first triangle and the rest.
* `gen_eq_triangle`: a triangle about one point represents the chord generator.
-/

open Set Function Metric Complex
open scoped unitInterval Topology
open DiscStringLink (openDisc centres meridianCurve)
open LinkHomotopy.Plane (straightArc straightArc_apply meridianCurve_mem)

noncomputable section

namespace Published.Links.LinkHomotopyRelations

open _root_.LinkHomotopy

/-- The middle third of the unit interval stretched over the interval. -/
def stretch (t : I) : I := projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)

/-- The stretching is continuous. -/
theorem continuous_stretch : Continuous stretch :=
  continuous_projIcc.comp (by fun_prop)

/-- The height of a trapezium over the unit interval that is one over the middle third. -/
def plateau (t : I) : ℝ := min 1 (min (3 * (t : ℝ)) (3 - 3 * (t : ℝ)))

/-- The height of the trapezium is continuous. -/
theorem continuous_plateau : Continuous plateau := by
  unfold plateau
  fun_prop

/-- The height of the trapezium lies between zero and one. -/
theorem plateau_mem (t : I) : plateau t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_min (by linarith [t.2.1]) (by linarith [t.2.2])), min_le_left _ _⟩

/-- The two functions on the three thirds of the interval. -/
theorem stretch_plateau (t : I) :
    ((t : ℝ) ≤ 1 / 3 ∧ stretch t = 0 ∧ plateau t = 3 * t) ∨
      (1 / 3 < (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 ∧ (stretch t : ℝ) = 3 * t - 1 ∧ plateau t = 1) ∨
        2 / 3 < (t : ℝ) ∧ stretch t = 1 ∧ plateau t = 3 * (1 - t) := by
  rcases le_or_gt (t : ℝ) (1 / 3) with h | h
  · refine Or.inl ⟨h, projIcc_of_le_left _ (by linarith), ?_⟩
    rw [plateau, min_eq_left (by linarith : 3 * (t : ℝ) ≤ 3 - 3 * t), min_eq_right (by linarith)]
  rcases le_or_gt (t : ℝ) (2 / 3) with h' | h'
  · refine Or.inr (Or.inl ⟨h, h', ?_, min_eq_left (le_min (by linarith) (by linarith))⟩)
    rw [stretch, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  · refine Or.inr (Or.inr ⟨h', projIcc_of_right_le _ (by linarith), ?_⟩)
    rw [plateau, min_eq_right (by linarith : 3 - 3 * (t : ℝ) ≤ 3 * t), min_eq_right (by linarith)]
    ring

/-- A point of the interval lies in the middle third, or the stretching sends it to an end. -/
theorem stretch_cases (t : I) : plateau t = 1 ∨ stretch t = 0 ∨ stretch t = 1 := by
  rcases stretch_plateau t with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
  exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]

/-- The values of the two functions at the ends. -/
theorem stretch_ends : stretch 0 = 0 ∧ stretch 1 = 1 ∧ plateau 0 = 0 ∧ plateau 1 = 0 := by
  refine ⟨projIcc_of_le_left _ (by norm_num), projIcc_of_right_le _ (by norm_num), ?_, ?_⟩ <;>
    norm_num [plateau]

/-- **Loops with logarithms that start and end alike are homotopic** in every set that holds a
punctured neighbourhood of the centre and is closed under shrinking the loops towards it. -/
theorem homotopicIn_of_exp {S : Set ℂ} {b c : ℂ} {l l' : Path b b} {L L' : C(I, ℂ)}
    (hl : ∀ t, l t = c + exp (L t)) (hl' : ∀ t, l' t = c + exp (L' t)) (h0 : L 0 = L' 0)
    (h1 : L 1 = L' 1) (hS : ∀ t, ∀ r ∈ Ioc (0 : ℝ) 1, c + r • (l t - c) ∈ S)
    (hS' : ∀ t, ∀ r ∈ Ioc (0 : ℝ) 1, c + r • (l' t - c) ∈ S) (hc : ∀ᶠ z in 𝓝[≠] c, z ∈ S) :
    l.HomotopicIn S l' := by
  obtain ⟨ε, hε, hεS⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  obtain ⟨R, hR⟩ := (isCompact_range L.continuous).isBounded.exists_norm_le
  obtain ⟨R', hR'⟩ := (isCompact_range L'.continuous).isBounded.exists_norm_le
  obtain ⟨s0, s1, p0, p1⟩ := stretch_ends
  let M : ℝ := max 0 (max R R' + 1 - Real.log ε)
  let E : I × I → ℂ := fun z => (1 - (stretch z.1 : ℝ)) • L (stretch z.2) +
    (stretch z.1 : ℝ) • L' (stretch z.2) - ((M * (plateau z.1 * plateau z.2) : ℝ) : ℂ)
  have hmem : ∀ t, l t ∈ S := fun t => by simpa using hS t 1 ⟨one_pos, le_rfl⟩
  have hmem' : ∀ t, l' t ∈ S := fun t => by simpa using hS' t 1 ⟨one_pos, le_rfl⟩
  have key : (l.reparam stretch continuous_stretch s0 s1).HomotopicIn S
      (l'.reparam stretch continuous_stretch s0 s1) := by
    have hE : Continuous E := by
      have := continuous_stretch
      have := continuous_plateau
      fun_prop
    -- at the ends of the parameters the curve is a loop shrunk towards the centre
    have hrad : ∀ (a : ℂ) (z : I × I), c + exp (a - ((M * (plateau z.1 * plateau z.2) : ℝ) : ℂ)) =
        c + Real.exp (-(M * (plateau z.1 * plateau z.2))) • (c + exp a - c) := fun a z => by
      rw [sub_eq_neg_add, exp_add, real_smul, ofReal_exp, ofReal_neg, add_sub_cancel_left]
    have hr : ∀ z : I × I, Real.exp (-(M * (plateau z.1 * plateau z.2))) ∈ Ioc (0 : ℝ) 1 :=
      fun z => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (le_max_left _ _)
        (mul_nonneg (plateau_mem _).1 (plateau_mem _).1)))⟩
    have hends : ∀ u t : I, t = 0 ∨ t = 1 → (1 - (u : ℝ)) • L t + (u : ℝ) • L' t = L t := by
      rintro u t (rfl | rfl)
      · rw [← h0, ← add_smul, sub_add_cancel, one_smul]
      · rw [← h1, ← add_smul, sub_add_cancel, one_smul]
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun z => c + exp (E z)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp [E, s0, p0, hl]
        map_one_left := fun t => by simp [E, s1, p1, hl']
        prop' := fun u t ht => ?_ } fun z => ?_
    · have e : ∀ t : I, stretch t = t → plateau t = 0 → (t = 0 ∨ t = 1) →
          c + exp (E (u, t)) = l (stretch t) := fun t h1 h2 h3 => by
        simp only [E, h1, h2, hends _ _ h3, hl, mul_zero, ofReal_zero, sub_zero]
      rcases ht with rfl | rfl
      exacts [e 0 s0 p0 (Or.inl rfl), e 1 s1 p1 (Or.inr rfl)]
    · show c + exp (E z) ∈ S
      by_cases h2 : stretch z.2 = 0 ∨ stretch z.2 = 1
      · simp only [E, hends _ _ h2]
        rw [hrad, ← hl]
        exact hS _ _ (hr z)
      have p2 := (stretch_cases z.2).resolve_right h2
      rcases stretch_cases z.1 with h | h | h
      · refine hεS ?_ (by simp)
        have hw : (1 - (stretch z.1 : ℝ)) • L (stretch z.2) + (stretch z.1 : ℝ) • L' (stretch z.2) ∈
            closedBall (0 : ℂ) (max R R') :=
          convex_closedBall _ _
            (mem_closedBall_zero_iff.2 ((hR _ (mem_range_self _)).trans (le_max_left _ _)))
            (mem_closedBall_zero_iff.2 ((hR' _ (mem_range_self _)).trans (le_max_right _ _)))
            (sub_nonneg.2 (stretch z.1).2.2) (stretch z.1).2.1 (sub_add_cancel _ _)
        rw [dist_eq_norm, add_sub_cancel_left, norm_exp, sub_re, ofReal_re, h, p2, mul_one, mul_one,
          ← Real.lt_log_iff_exp_lt hε]
        linarith [(re_le_norm _).trans (mem_closedBall_zero_iff.1 hw),
          le_max_right 0 (max R R' + 1 - Real.log ε)]
      · simp only [E, h]
        simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        rw [hrad, ← hl]
        exact hS _ _ (hr z)
      · simp only [E, h]
        simp only [Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
        rw [hrad, ← hl']
        exact hS' _ _ (hr z)
  refine ((Path.HomotopicIn.of_homotopy
    (Path.Homotopy.reparam l stretch continuous_stretch s0 s1) fun x => hmem _).trans key).trans
    (Path.HomotopicIn.of_homotopy
      (Path.Homotopy.reparam l' stretch continuous_stretch s0 s1) fun x => hmem' _).symm

/-- The point `c` lies to the left of the segment from `u` to `v`. -/
def IsLeft (c u v : ℂ) : Prop :=
  0 < (u - c).re * (v - c).im - (u - c).im * (v - c).re

/-- The quotient of the directions from a point on the left to the ends of a segment lies in the
upper half plane. -/
theorem IsLeft.im_pos {c u v : ℂ} (h : IsLeft c u v) :
    u - c ≠ 0 ∧ v - c ≠ 0 ∧ 0 < ((v - c) / (u - c)).im := by
  have hu : u - c ≠ 0 := fun e => by simp [IsLeft, e] at h
  have hv : v - c ≠ 0 := fun e => by simp [IsLeft, e] at h
  refine ⟨hu, hv, ?_⟩
  rw [div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 hu)
  unfold IsLeft at h
  linarith

/-- The logarithm along a segment about a point on its left. -/
theorem exists_log_segment {c u v A : ℂ} (hA : exp A = u - c) (h : IsLeft c u v) :
    ∃ L : Path A (A + log ((v - c) / (u - c))), ∀ t, Path.segment u v t = c + exp (L t) := by
  obtain ⟨hu, hv, him⟩ := h.im_pos
  set ρ := (v - c) / (u - c) with hρ
  have hslit : ∀ t : I, (1 - (t : ℂ)) + t * ρ ∈ slitPlane := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · refine mem_slitPlane_iff.2 (Or.inr ?_)
      have : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
      simp [this.ne', him.ne']
  refine ⟨{ toFun := fun t => A + log ((1 - (t : ℂ)) + t * ρ)
            continuous_toFun := continuous_const.add (Continuous.clog (by fun_prop) hslit)
            source' := by simp
            target' := by simp }, fun t => ?_⟩
  show _ = c + exp (A + log _)
  rw [exp_add, exp_log (slitPlane_ne_zero (hslit t)), hA, hρ, Path.segment_apply,
    AffineMap.lineMap_apply_module, real_smul, real_smul]
  field_simp
  push_cast
  ring

/-- The argument of a number in the upper half plane. -/
theorem arg_mem_Ioo {z : ℂ} (h : 0 < z.im) : arg z ∈ Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun e => h.ne' (arg_eq_zero_iff.1 e.symm).2,
    arg_lt_pi_iff.2 (Or.inr h.ne')⟩

/-- The logarithm along a counterclockwise triangle about a point. -/
theorem exists_log_triangle {c b u v A : ℂ} (hA : exp A = b - c) (h0 : IsLeft c b u)
    (h1 : IsLeft c u v) (h2 : IsLeft c v b) :
    ∃ L : C(I, ℂ), L 0 = A ∧ L 1 = A + 2 * Real.pi * Complex.I ∧
      ∀ t, poly b [u, v] b t = c + exp (L t) := by
  obtain ⟨hb, hu, i0⟩ := h0.im_pos
  obtain ⟨-, hv, i1⟩ := h1.im_pos
  obtain ⟨-, -, i2⟩ := h2.im_pos
  obtain ⟨L0, e0⟩ := exists_log_segment hA h0
  have hA1 : exp (A + log ((u - c) / (b - c))) = u - c := by
    rw [exp_add, hA, exp_log (div_ne_zero hu hb), mul_div_cancel₀ _ hb]
  obtain ⟨L1, e1⟩ := exists_log_segment hA1 h1
  have hA2 : exp (A + log ((u - c) / (b - c)) + log ((v - c) / (u - c))) = v - c := by
    rw [exp_add, hA1, exp_log (div_ne_zero hv hu), mul_div_cancel₀ _ hu]
  obtain ⟨L2, e2⟩ := exists_log_segment hA2 h2
  refine ⟨(L0.trans (L1.trans L2)).toContinuousMap, (L0.trans (L1.trans L2)).source,
    (L0.trans (L1.trans L2)).target.trans ?_, fun t => ?_⟩
  · have hs : exp (log ((u - c) / (b - c)) + log ((v - c) / (u - c)) +
        log ((b - c) / (v - c))) = 1 := by
      rw [exp_add, exp_add, exp_log (div_ne_zero hu hb), exp_log (div_ne_zero hv hu),
        exp_log (div_ne_zero hb hv)]
      field_simp
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hs
    have him := congrArg Complex.im hn
    simp only [add_im, log_im, mul_im, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, I_re,
      I_im, re_ofNat, im_ofNat, zero_mul, mul_zero, sub_zero, add_zero, mul_one] at him
    obtain ⟨a0, b0⟩ := arg_mem_Ioo i0
    obtain ⟨a1, b1⟩ := arg_mem_Ioo i1
    obtain ⟨a2, b2⟩ := arg_mem_Ioo i2
    have hπ := Real.pi_pos
    have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (b := 2 * Real.pi) (by linarith) (by linarith)
    have hn2 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right (a := 2 * Real.pi) (by linarith) (by linarith)
    have hn1 : n = 1 := by
      have h1 : 0 < n := by exact_mod_cast hn0
      have h2 : n < 2 := by exact_mod_cast hn2
      omega
    rw [add_assoc, add_assoc, ← add_assoc (log _), hn, hn1]
    simp
  · show poly b [u, v] b t = c + exp ((L0.trans (L1.trans L2)) t)
    simp only [poly, Path.trans_apply]
    split_ifs
    exacts [e0 _, e1 _, e2 _]

/-- The logarithm along a straight lasso. -/
theorem exists_log_lasso {b c A : ℂ} {τ : I} (hA : exp A = b - c) (hτ : τ ≠ 1) :
    ∃ L : C(I, ℂ), L 0 = A ∧ L 1 = A + 2 * Real.pi * Complex.I ∧
      ∀ t : I, meridianCurve (straightArc b c) c τ t = c + exp (L t) := by
  obtain ⟨s0, s1, p0, p1⟩ := stretch_ends
  have hτ' : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ (Subtype.ext e)
  have hpos : ∀ t, 0 < 1 - (τ : ℝ) * plateau t := fun t => by
    nlinarith [τ.2.1, (plateau_mem t).1, (plateau_mem t).2]
  have hplateau := continuous_plateau
  have hstretch := continuous_stretch
  let L : C(I, ℂ) := ⟨fun t => A + (Real.log (1 - (τ : ℝ) * plateau t) : ℝ) +
      2 * Real.pi * (stretch t : ℝ) * Complex.I,
    (continuous_const.add (continuous_ofReal.comp
      (Continuous.log (by fun_prop) fun t => (hpos t).ne'))).add (by fun_prop)⟩
  refine ⟨L, by simp [L, s0, p0], by simp [L, s1, p1], fun t => ?_⟩
  have hL : exp (L t) = (b - c) * (1 - (τ : ℝ) * plateau t : ℝ) *
      exp (2 * Real.pi * (stretch t : ℝ) * Complex.I) := by
    show exp (A + _ + _) = _
    rw [exp_add, exp_add, hA, ← ofReal_exp, Real.exp_log (hpos t)]
  rw [hL]
  have harc : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → straightArc b c (projIcc 0 1 zero_le_one (x * τ)) =
      c + (b - c) * (1 - (τ : ℝ) * x : ℝ) := fun x hx => by
    rw [projIcc_of_mem _ ⟨mul_nonneg hx.1 τ.2.1, mul_le_one₀ hx.2 τ.2.1 τ.2.2⟩, straightArc_apply,
      real_smul]
    push_cast
    ring
  unfold meridianCurve
  rcases stretch_plateau t with ⟨h, e1, e2⟩ | ⟨h, h', e1, e2⟩ | ⟨h, e1, e2⟩
  · rw [if_pos h, harc _ ⟨by linarith [t.2.1], by linarith⟩, e1, e2]
    simp
  · rw [if_neg (not_le.2 h), if_pos h', e1, e2, Circle.coe_exp, straightArc_apply, real_smul]
    push_cast
    ring
  · rw [if_neg (by linarith), if_neg (not_le.2 h), harc _ ⟨by linarith [t.2.2], by linarith⟩, e1,
      e2]
    simp

/-- Loops in a convex set with logarithms that start and end alike are homotopic off the centre. -/
theorem homotopicIn_of_exp_convex {S K : Set ℂ} {b c : ℂ} (hK : Convex ℝ K) (hKS : K \ {c} ⊆ S)
    (hc : K ∈ 𝓝 c) {l l' : Path b b} {L L' : C(I, ℂ)} (hl : ∀ t, l t = c + exp (L t))
    (hl' : ∀ t, l' t = c + exp (L' t)) (h0 : L 0 = L' 0) (h1 : L 1 = L' 1)
    (hlK : ∀ t, l t ∈ K) (hlK' : ∀ t, l' t ∈ K) : l.HomotopicIn S l' := by
  have key : ∀ {m : Path b b} {M : C(I, ℂ)}, (∀ t, m t = c + exp (M t)) → (∀ t, m t ∈ K) →
      ∀ t, ∀ r ∈ Ioc (0 : ℝ) 1, c + r • (m t - c) ∈ S := fun {m M} hm hmK t r hr => by
    refine hKS ⟨hK.add_smul_sub_mem (mem_of_mem_nhds hc) (hmK t) ⟨hr.1.le, hr.2⟩, ?_⟩
    simp [hm, hr.1.ne', exp_ne_zero]
  refine homotopicIn_of_exp hl hl' h0 h1 (key hl hlK) (key hl' hlK') ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with z h1 h2
  exact hKS ⟨h2, h1⟩

/-- A composite path stays in a set exactly when both paths do. -/
theorem trans_mem_iff {X : Type*} [TopologicalSpace X] {S : Set X} {a b c : X} {x : Path a b}
    {y : Path b c} : (∀ t, x.trans y t ∈ S) ↔ (∀ t, x t ∈ S) ∧ ∀ t, y t ∈ S := by
  rw [← range_subset_iff, Path.trans_range, union_subset_iff, range_subset_iff, range_subset_iff]

/-- A closed polygon is homotopic to its first triangle followed by the rest. -/
theorem poly_split {S : Set ℂ} {b u v : ℂ} {l : List ℂ} (hT : ∀ t, poly b [u, v] b t ∈ S)
    (hR : ∀ t, poly b (v :: l) b t ∈ S) :
    (poly b (u :: v :: l) b).HomotopicIn S ((poly b [u, v] b).trans (poly b (v :: l) b)) := by
  simp only [poly, trans_mem_iff] at hT hR ⊢
  obtain ⟨hx, hy, hg⟩ := hT
  obtain ⟨hg', hz⟩ := hR
  refine Path.HomotopicIn.symm ((Path.HomotopicIn.assoc hx (Path.trans_mem hy hg)
    (Path.trans_mem hg' hz)).trans ((Path.HomotopicIn.refl hx).hcomp
      ((Path.HomotopicIn.assoc hy hg (Path.trans_mem hg' hz)).trans
        ((Path.HomotopicIn.refl hy).hcomp ((Path.HomotopicIn.assoc hg hg' hz).symm.trans
          (Path.HomotopicIn.trans ?_ (Path.HomotopicIn.refl_trans hz)))))))
  rw [← Path.segment_symm v b] at hg' ⊢
  exact (Path.HomotopicIn.trans_symm hg).hcomp (Path.HomotopicIn.refl hz)

variable {n : ℕ} {p : Fin n ↪ openDisc} {j k : Fin n}

/-- There are admissible lassos inside every neighbourhood of their chord. -/
theorem exists_isLassoAt_mem (p : Fin n ↪ openDisc) (hjk : j ≠ k) {K : Set ℂ}
    (hc : K ∈ 𝓝 (centres p k)) : ∃ τ, IsLassoAt p j k τ ∧
      closedBall (centres p k) ‖straightArc (centres p j) (centres p k) τ - centres p k‖ ⊆ K := by
  obtain ⟨τ, hτ⟩ := exists_isLassoAt p hjk
  obtain ⟨ε, hε, hεK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hc
  have hd : 0 < ‖centres p k - centres p j‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (centres_ne p hjk.symm))
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ.2.1 (Subtype.ext e)
  have hx : max (τ : ℝ) (1 - ε / ‖centres p k - centres p j‖) < 1 :=
    max_lt hτ1 (sub_lt_self _ (by positivity))
  let τ' : I := ⟨max (τ : ℝ) (1 - ε / ‖centres p k - centres p j‖),
    τ.2.1.trans (le_max_left _ _), hx.le⟩
  refine ⟨τ', hτ.mono (Subtype.coe_le_coe.1 (le_max_left _ _)) fun e =>
    hx.ne (congrArg Subtype.val e), (closedBall_subset_closedBall ?_).trans hεK⟩
  rw [norm_straightArc_sub, ← le_div_iff₀ hd]
  have : 1 - ε / ‖centres p k - centres p j‖ ≤ τ' := le_max_right _ _
  linarith

/-- **A triangle about one point gives the chord generator.** -/
theorem gen_eq_triangle (hp : OnCircle p) (hjk : j ≠ k) {u v : ℂ} {K : Set ℂ} (hK : Convex ℝ K)
    (hKS : K \ {centres p k} ⊆ otherFree p j) (hc : K ∈ 𝓝 (centres p k)) (hb : centres p j ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) (h0 : IsLeft (centres p k) (centres p j) u)
    (h1 : IsLeft (centres p k) u v) (h2 : IsLeft (centres p k) v (centres p j)) :
    ∃ h, gen p j k = loopConfigClass j (poly (centres p j) [u, v] (centres p j)) h := by
  obtain ⟨τ, hτ, hτK⟩ := exists_isLassoAt_mem p hjk hc
  have hA : exp (log (centres p j - centres p k)) = centres p j - centres p k :=
    exp_log (sub_ne_zero.2 (centres_ne p hjk))
  obtain ⟨L, a0, a1, a2⟩ := exists_log_triangle hA h0 h1 h2
  obtain ⟨L', b0, b1, b2⟩ := exists_log_lasso hA hτ.2.1
  have h := homotopicIn_of_exp_convex hK hKS hc (l := lassoPath p j k τ) (L := L') b2 a2
    (b0.trans a0.symm) (b1.trans a1.symm) (fun t => ?_)
    (poly_mem_of_convex hK hb (by simp [hu, hv]) hb)
  · exact ⟨h.mem_right, (gen_eq hp hτ).trans (loopConfigClass_congr h)⟩
  · refine meridianCurve_mem (fun s _ => ?_) (sphere_subset_closedBall.trans hτK) t.2
    rw [straightArc_apply]
    exact hK.add_smul_sub_mem hb (mem_of_mem_nhds hc) s.2

end Published.Links.LinkHomotopyRelations

end
