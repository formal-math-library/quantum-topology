/-
Rays for a planar surface that are read at the base point.
-/
import Canon.GoldmanTuraev.Expansion.BasedCrossings
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.Turn
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Gap.Equivariance
import Canon.Lemmas.GoldmanTuraev.Geometry.StandardSystem
import Canon.Lemmas.GoldmanTuraev.Surface.ClassMap
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Rays at the base point

A planar surface is turned so far that its base point lies on the right of all holes, on the upper
half of the outer circle.  For upward rays at feet in the holes the outer circle from the base
point is then the product of the letters.  So the loops at the base point have the words of their
crossings as coordinates, and the loops of a standard system differ from the letters by a map
that commutes with the operations of based loops.

## Main definitions and results

* `FurtherTheory.GoldmanTuraev.BaseRays`: the rays with the coordinates.
* `FurtherTheory.GoldmanTuraev.exists_baseRays`: they exist, at any abscissas in small intervals.
* `FurtherTheory.GoldmanTuraev.BaseRays.word`: the word of a path.
* `FurtherTheory.GoldmanTuraev.BaseRays.freeClassOf_eq`: the free class of a loop by its word.
* `FurtherTheory.GoldmanTuraev.BaseRays.isEquivariant`: standard systems and letters.
-/

open Set Filter Topology
open scoped Real unitInterval
open FreeGroup (of)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev
open _root_.GoldmanTuraev.PlanarSurface

section Moves

/-- Hurwitz moves keep the entries of a list in a subgroup. -/
theorem mem_of_mem_hurwitzAt {G : Type*} [Group G] (H : Subgroup G) :
    ∀ (i : ℕ) (s : Bool) (L : List G), (∀ x ∈ L, x ∈ H) → ∀ x ∈ Braid.hurwitzAt i s L, x ∈ H
  | 0, s, a :: b :: l, h, x, hx => by
    have ha := h a (by simp)
    have hb := h b (by simp)
    cases s <;> simp only [Braid.hurwitzAt, cond_true, cond_false, List.mem_cons] at hx <;>
      rcases hx with rfl | rfl | hx
    exacts [hb, mul_mem (mul_mem (inv_mem hb) ha) hb, h x (by simp [hx]),
      mul_mem (mul_mem ha hb) (inv_mem ha), ha, h x (by simp [hx])]
  | 0, _, [], h, x, hx => h x hx
  | 0, _, [_], h, x, hx => h x hx
  | _ + 1, _, [], h, x, hx => h x hx
  | i + 1, s, a :: l, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h x (by simp)
    · exact mem_of_mem_hurwitzAt H i s l (fun y hy => h y (by simp [hy])) x hx

variable {n : ℕ}

/-- A map that permutes the generators up to conjugation and fixes their product is onto. -/
theorem surjective_of_prod_eq {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (h : ∀ i, ∃ j, IsConj (of j) (φ (of i)))
    (hprod : φ (List.ofFn of).prod = (List.ofFn of).prod) : Function.Surjective φ := by
  have hL : ∀ c ∈ List.ofFn fun i => φ (of i), FreeGroup.IsConjLetter c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨j, hj⟩ := h i
    obtain ⟨g, hg⟩ := isConj_iff.1 hj
    exact ⟨g, (j, true), hg.symm⟩
  have hP : (List.ofFn fun i => φ (of i)).prod = ((List.finRange n).map of).prod := by
    rw [← List.ofFn_eq_map, ← hprod, map_list_prod, List.map_ofFn]
    rfl
  obtain ⟨Y, -, w, -, hw⟩ := FreeGroup.exists_hurwitzReach_of_prod_eq _ hL (List.finRange n) hP
  have hrun : ∀ (w : List (ℕ × Bool)) (L : List (FreeGroup (Fin n))), (∀ x ∈ L, x ∈ φ.range) →
      ∀ x ∈ Braid.hurwitzRun w L, x ∈ φ.range := fun w => by
    induction w with
    | nil => exact fun L hL => hL
    | cons a w ih => exact fun L hL => ih _ (mem_of_mem_hurwitzAt _ _ _ _ hL)
  refine MonoidHom.range_eq_top.1 (top_le_iff.1 ?_)
  rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  refine hrun w _ (fun x hx => ?_) _ (hw ▸ List.mem_append_left _ (List.mem_map.2 ⟨k, by simp, rfl⟩))
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact ⟨_, rfl⟩

end Moves

section Pull

variable {n : ℕ} (R : Rays n) {S : Type*} [TopologicalSpace S] {b : S}

theorem holOf_refl (p : R.space) : R.holOf (.refl p) = 1 := by
  have h := R.holOf_trans (.refl p) (.refl p)
  rwa [Path.Homotopic.Quotient.refl_trans, left_eq_mul] at h

theorem holOf_symm {p q : R.space} (c : Path.Homotopic.Quotient p q) :
    R.holOf c.symm = (R.holOf c)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.holOf_trans, Path.Homotopic.Quotient.symm_trans, holOf_refl]

theorem quotient_map_trans {S' : Type*} [TopologicalSpace S'] (f : C(S, S')) {p q r : S}
    (c : Path.Homotopic.Quotient p q) (d : Path.Homotopic.Quotient q r) :
    (c.trans d).map f = (c.map f).trans (d.map f) := by
  induction c using Path.Homotopic.Quotient.ind with | mk c =>
  induction d using Path.Homotopic.Quotient.ind with | mk d =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  rfl

theorem quotient_map_symm {S' : Type*} [TopologicalSpace S'] (f : C(S, S')) {p q : S}
    (c : Path.Homotopic.Quotient p q) : c.symm.map f = (c.map f).symm := by
  induction c using Path.Homotopic.Quotient.ind with | mk c =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map]
  rfl

/-- The element of the image of a loop, closed up below the rays. -/
def pull (f : C(S, R.space)) : (FundamentalGroup S b)ᵐᵒᵖ →* R.Pi :=
  MonoidHom.mk' (fun z => R.holOf ((FundamentalGroup.toPath z.unop).map f)) fun z w => by
    rw [← R.holOf_trans, ← quotient_map_trans]
    rfl

/-- The element of a path that is closed up by paths from the base point. -/
theorem pull_trans (f : C(S, R.space)) {p q : S} (u : Path.Homotopic.Quotient b p)
    (c : Path.Homotopic.Quotient p q) (v : Path.Homotopic.Quotient b q) :
    pull R f (.op (FundamentalGroup.fromPath ((u.trans c).trans v.symm))) =
      R.holOf (u.map f) * R.holOf (c.map f) * (R.holOf (v.map f))⁻¹ := by
  show R.holOf (((u.trans c).trans v.symm).map f) = _
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, R.holOf_trans, R.holOf_trans,
    holOf_symm]

/-- If the loops in a convex set give all conjugacy classes, the feet lie in this set. -/
theorem foot_mem_of_forall_isConj {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : Convex ℝ W)
    (h : ∀ z : R.Pi, ∃ (q : R.space) (c : Path q q), (∀ t, (c t).1 ∈ W) ∧
      IsConj (R.holOf (.mk c)) z) (k : Fin n) : R.foot k ∈ W := by
  by_contra hk
  let R₁ : Rays 1 :=
    { foot := fun _ => R.foot k
      base := R.foot k - EuclideanSpace.single 1 1
      strictMono := Subsingleton.strictMono _
      below := fun _ => by simp }
  let j : C(R.space, R₁.space) := ⟨fun p => ⟨p.1, fun ⟨i, hi⟩ => p.2 ⟨k, hi⟩⟩, by fun_prop⟩
  obtain ⟨q, c, hc, hconj⟩ := h (R.gen k)
  obtain ⟨η, hη, hηR, hηR₁⟩ : ∃ η > 0, η < R.gap ∧ η < R₁.gap := by
    obtain ⟨η, h0, h1⟩ := exists_between (lt_min R.gap_pos R₁.gap_pos)
    exact ⟨η, h0, h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  have hmem : ∀ t : ℝ, R.foot k + η • !₂[Real.cos t, -Real.sin t] ∈ R.space := fun t ⟨i, hi⟩ => by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hi
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    obtain rfl : i = k := R.eq_of_abs_sub_lt_gap <| by
      rw [h0, add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact (mul_le_of_le_one_right hη.le (Real.abs_cos_le_one t)).trans_lt hηR
    have h2 := Real.sin_sq_add_cos_sq t
    simp [hη.ne'] at h0 h1
    simp [h0, h1] at h2
  let f : C(ℝ, R.space) := ⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩
  have h1 : R.hol f 0 (2 * π) = R.gen k := R.hol_smallCircle k hη hηR f fun t => rfl
  have h2 : R₁.hol (j.comp f) 0 (2 * π) = R₁.gen 0 :=
    R₁.hol_smallCircle 0 hη hηR₁ (j.comp f) fun t => rfl
  obtain ⟨T, hT⟩ : ∃ T : R.space → R₁.Pi, ∀ (p q : R.space) (c : Path.Homotopic.Quotient p q),
      pull R₁ j (R.holOf c) = T p * R₁.holOf (c.map j) * (T q)⁻¹ :=
    ⟨fun p => R₁.holOf ((R.tail p).map j), fun p q c => pull_trans R₁ j _ c _⟩
  have h3 : pull R₁ j (R.holOf (.mk c)) = 1 := by
    have hWs : W ⊆ R₁.space := fun p hp ⟨i, hi⟩ => hk (hi ▸ hp)
    have h := (R₁.holOf_eq_segHol hW hWs (c.map j.continuous) hc).trans
      (R₁.holOf_eq_segHol hW hWs (Path.refl (j q)) fun t => c.source ▸ hc 0).symm
    rw [Path.Homotopic.Quotient.mk_refl, holOf_refl] at h
    rw [hT, ← Path.Homotopic.Quotient.mk_map, h, mul_one, mul_inv_cancel]
  have h4 : pull R₁ j (R.hol f 0 (2 * π)) =
      T (f 0) * R₁.hol (j.comp f) 0 (2 * π) * (T (f 0))⁻¹ := by
    rw [Rays.hol, hT, congrArg T (show f (2 * π) = f 0 from Subtype.ext (by simp [f]))]
    rfl
  have h5 := (pull R₁ j).map_isConj hconj
  rw [h3, ← h1, h4, h2, isConj_one_right, conj_eq_one_iff] at h5
  refine FreeGroup.of_ne_one (0 : Fin 1) (R₁.toPi_injective ?_)
  rw [Rays.toPi, FreeGroup.lift_apply_of, h5, map_one]

/-- A piece of a curve that runs above all feet from the left to the right is the product of the
letters. -/
theorem hol_of_strictMonoOn (f : C(ℝ, R.space)) {s e : ℝ} (hse : s ≤ e)
    (hmono : StrictMonoOn (fun t => (f t).1 0) (Icc s e))
    (hends : ∀ k, R.foot k 0 ∈ Ioo ((f s).1 0) ((f e).1 0))
    (hup : ∀ t ∈ Icc s e, ∀ k, (f t).1 0 = R.foot k 0 → R.foot k 1 < (f t).1 1) :
    R.hol f s e = R.toPi (List.ofFn of).prod := by
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · rw [R.hol_eq_one f fun t _ i => isEmptyElim i, List.ofFn_eq_map]
    obtain rfl : n = 0 := n.eq_zero_or_pos.resolve_right fun h => he.false ⟨0, h⟩
    simp
  choose T hT hval using fun k => intermediate_value_Ioo hse
    (f := fun t => (f t).1 0) (by fun_prop) (hends k)
  have hTI : ∀ k, T k ∈ Icc s e := fun k => Ioo_subset_Icc_self (hT k)
  have hTmono : StrictMono T := fun k l hkl => (hmono.lt_iff_lt (hTI k) (hTI l)).1 <| by
    simpa only [hval] using R.strictMono hkl
  have hword : (List.ofFn of).prod =
      FreeGroup.mk ((List.ofFn T).map fun t => (Function.invFun T t, true)) := by
    rw [← FreeGroup.mk_toWord (x := (List.ofFn of).prod), List.ofFn_eq_map,
      FreeGroup.toWord_prod_map_of, List.ofFn_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun k _ => by simp [Function.leftInverse_invFun hTmono.injective k]
  rw [hword]
  refine R.hol_eq_toPi f _ _ _ _ hse (List.pairwise_ofFn.2 fun k l h => hTmono h)
    (fun t ht => ?_) fun t ht hnot i hi => ?_
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
    refine ⟨hT k, ?_⟩
    rw [Function.leftInverse_invFun hTmono.injective k]
    refine ⟨hval k, hup _ (hTI k) k (hval k), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (hT k).1 (hT k).2)]
      with t hne ht
    have hI := Ioo_subset_Icc_self ht
    rcases lt_or_gt_of_ne (show t ≠ T k from hne) with h | h
    · have := hmono hI (hTI k) h
      simp only [hval] at this
      simp only [if_true]
      nlinarith
    · have := hmono (hTI k) hI h
      simp only [hval] at this
      simp only [if_true]
      nlinarith
  · exact absurd (List.mem_ofFn.2 ⟨i, hmono.injOn (hTI i) ht ((hval i).trans hi.symm)⟩) hnot

/-- A circle around the feet, run clockwise from a point of its upper half on the right of the
feet, is the product of the letters. -/
theorem hol_circle {c : EuclideanSpace ℝ (Fin 2)} {r b : ℝ} (hr : 0 < r) (hb : b ∈ Ioo 0 (π / 2))
    (hball : ∀ k, R.foot k ∈ Metric.ball c r) (hleft : ∀ k, R.foot k 0 < c 0 + r * Real.cos b)
    (f : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = circlePoint c r (b - 2 * π * t)) :
    R.hol f 0 1 = R.toPi (List.ofFn of).prod := by
  have hpi := Real.pi_pos
  have hf0 : ∀ t, (f t).1 0 = c 0 + r * Real.cos (b - 2 * π * t) := fun t => by
    simp [hf, circlePoint]
  have hf1 : ∀ t, (f t).1 1 = c 1 + r * Real.sin (b - 2 * π * t) := fun t => by
    simp [hf, circlePoint]
  have hin : ∀ k a, c 0 + r * Real.cos a = R.foot k 0 →
      |R.foot k 1 - c 1| < r * |Real.sin a| := by
    intro k a h
    have h1 := Metric.mem_ball.1 (hball k)
    rw [dist_eq_norm] at h1
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← h, add_sub_cancel_left] at h2
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq a]
  set s := (b + π) / (2 * π) with hs
  have hs' : 2 * π * s = b + π := mul_div_cancel₀ _ (by positivity)
  have hs0 : 0 < s := by have := hb.1; positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith [hb.2]
  rw [← R.hol_trans f 0 s, R.hol_eq_one f fun t ht i hi => ?_, one_mul]
  · refine hol_of_strictMonoOn R f hs1.le (fun t ht t' ht' h => ?_) (fun k => ?_)
      fun t ht k hk => ?_
    · have hcos : ∀ u, Real.cos (b - 2 * π * u) = -Real.cos (2 * π * u - b - π) := fun u => by
        rw [Real.cos_sub_pi, neg_neg, ← Real.cos_neg, neg_sub]
      simp only [hf0, hcos]
      have := Real.strictAntiOn_cos (a := 2 * π * t - b - π) (b := 2 * π * t' - b - π)
        ⟨by nlinarith [ht.1], by nlinarith [ht.2, hb.1]⟩
        ⟨by nlinarith [ht'.1], by nlinarith [ht'.2, hb.1]⟩ (by nlinarith)
      nlinarith
    · have h1 := abs_lt.1 ((PiLp.norm_apply_le (R.foot k - c) 0).trans_lt
        (by simpa [dist_eq_norm] using hball k))
      simp only [PiLp.sub_apply] at h1
      simp only [hf0, hs']
      rw [show b - (b + π) = -π by ring, Real.cos_neg, Real.cos_pi, mul_one, Real.cos_sub_two_pi]
      exact ⟨by linarith, hleft k⟩
    · rw [hf0] at hk
      rw [hf1]
      have := (abs_lt.1 (hin k _ hk)).2
      rw [abs_of_nonneg] at this
      · linarith
      · rw [← Real.sin_add_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.2, hb.1]) (by nlinarith [ht.1])
  · rw [uIcc_of_le hs0.le] at ht
    rw [hf0] at hi
    rw [hf1]
    have := (abs_lt.1 (hin i _ hi)).1
    rw [abs_of_nonpos] at this
    · linarith
    · by_contra! h
      have h0 : 0 < b - 2 * π * t := by
        by_contra! h0
        exact h.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by nlinarith [ht.2]))
      have := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [hb.2])
        (show b - 2 * π * t ≤ b by nlinarith [ht.1])
      nlinarith [hleft i]

end Pull

variable {n : ℕ}

/-- Rays for a surface turned by an angle, with feet on the left of the base point, and the
coordinates that the loops at the base point have by their crossings with the rays. -/
structure BaseRays (P : PlanarSurface n) (θ : ℝ) where
  /-- The rays. -/
  rays : Rays n
  /-- The turned surface lies off the feet. -/
  map : C(P.carrier, rays.space)
  /-- The coordinates. -/
  coords : P.Pi ≃* FreeGroup (Fin n)
  map_apply : ∀ p, (map p).1 = place P θ p
  foot_mem : ∀ k, rays.foot k ∈ Metric.ball P.centre P.radius
  foot_lt : ∀ k, rays.foot k 0 < place P θ P.basePoint 0
  toPi_coords : ∀ c : Path P.basePoint P.basePoint,
    rays.toPi (coords (element c)) = rays.holOf (.mk (c.map map.continuous))
  hole : ∀ i, ∃ j, P.classOf (coords.symm (of j)) = P.holeClass i
  outer : coords.symm (List.ofFn of).prod = P.outerLoop

variable (P : PlanarSurface n)

variable {P} in
/-- Every element is given by a loop. -/
theorem exists_element (g : P.Pi) : ∃ c, element c = g := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  exact ⟨c, MulOpposite.unop_injective hc⟩

/-- The base point can be turned so far to the right that all holes lie on its left. -/
theorem exists_turn : ∃ θ r : ℝ, P.baseAngle + θ ∈ Ioo 0 (π / 2) ∧
    r < P.radius * Real.cos (P.baseAngle + θ) ∧
    ∀ i, Metric.closedBall (P.holeCentre i) (P.holeRadius i) ⊆ Metric.ball P.centre r := by
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball (isClosed_iUnion_of_finite fun i =>
    Metric.isClosed_closedBall (x := P.holeCentre i) (ε := P.holeRadius i))
    (iUnion_subset P.subset_ball)
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, r < P.radius * Real.cos b :=
    (Continuous.continuousAt (by fun_prop) |>.eventually_const_lt
      (by simpa using hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hb'⟩ := (h.and (Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity))).exists
  exact ⟨b - P.baseAngle, r, by simpa using hb', by simpa using hb,
    fun i => (subset_iUnion _ i).trans hsub⟩

/-- **Rays at the base point.** -/
theorem exists_baseRays : ∃ (θ : ℝ) (lo hi : Fin n → ℝ), P.baseAngle + θ ∈ Ioo 0 (π / 2) ∧
    (∀ k, lo k < hi k) ∧ ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
      ∃ B : BaseRays P θ, ∀ k, B.rays.foot k 0 = x k := by
  obtain ⟨θ, r, hb, hr, hholes⟩ := exists_turn P
  obtain ⟨rank, e, lo, hi, hhole, -, hlh, hrays⟩ := exists_rayCoordinates (turned P θ)
  refine ⟨θ, lo, hi, hb, hlh, fun x hx => ?_⟩
  obtain ⟨R, φ, hfoot, hR, hφ, hclass⟩ := hrays x hx
  have hφb : Function.Bijective φ := by
    refine ⟨fun u v huv => ?_, fun y => ⟨R.toPi (e y), by rw [hφ, e.symm_apply_apply]⟩⟩
    obtain ⟨u, rfl⟩ := R.toPi_surjective u
    obtain ⟨v, rfl⟩ := R.toPi_surjective v
    rw [hφ, hφ] at huv
    rw [e.symm.injective huv]
  -- the feet
  have hball : ∀ k, R.foot k ∈ Metric.closedBall P.centre P.radius := by
    refine foot_mem_of_forall_isConj R (convex_closedBall _ _) fun z => ?_
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (φ z).unop)
    let i : C((turned P θ).carrier, R.space) := ⟨Set.inclusion hR, continuous_inclusion hR⟩
    refine ⟨_, c.map i.continuous, fun t => (c t).2.1, ?_⟩
    have h : (turned P θ).classOf (φ (R.holOf (.mk (c.map i.continuous)))) =
        (turned P θ).classOf (φ z) := by
      rw [hclass _ c _ _ fun t => rfl, hc]
      rfl
    obtain ⟨g, hg⟩ := exists_eq_conj_of_classOf_eq h
    obtain ⟨a, rfl⟩ := hφb.2 g
    exact isConj_iff.2 ⟨a, hφb.1 (by rw [map_mul, map_mul, map_inv, ← hg])⟩
  have hnear : ∀ k, dist (R.foot k) P.centre < r := fun k => by
    have h : R.foot k ∉ (turned P θ).carrier := fun h => hR h ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h' => h ⟨hball k, h'⟩)
    have h' := Metric.mem_ball.1 (hholes i (a := (place P θ).symm (R.foot k)) ?_)
    · rwa [← (place P θ).dist_eq, (place P θ).apply_symm_apply, place_centre] at h'
    · rw [Metric.mem_closedBall, ← (place P θ).dist_eq, (place P θ).apply_symm_apply]
      exact (Metric.mem_ball.1 hi).le
  have hleft : ∀ k, R.foot k 0 < place P θ P.basePoint 0 := fun k => by
    have h1 := (le_abs_self _).trans (PiLp.norm_apply_le (R.foot k - P.centre) 0)
    have h2 := hnear k
    rw [dist_eq_norm] at h2
    simp only [basePoint, place_circlePoint]
    simp [circlePoint] at h1 ⊢
    linarith
  have hin : ∀ k, R.foot k ∈ Metric.ball P.centre P.radius := fun k => by
    have := mul_le_of_le_one_right P.radius_pos.le (Real.cos_le_one (P.baseAngle + θ))
    exact Metric.mem_ball.2 ((hnear k).trans (by linarith))
  -- the coordinates
  let m : C(P.carrier, R.space) :=
    ⟨fun p => ⟨place P θ p, hR ((place_mem_turned P θ).2 p.2)⟩, by
      have := (place P θ).continuous
      fun_prop⟩
  let T := MulEquiv.ofBijective R.toPi ⟨R.toPi_injective, R.toPi_surjective⟩
  let read : P.Pi →* FreeGroup (Fin n) := T.symm.toMonoidHom.comp (pull R m)
  have hread : ∀ g, R.toPi (read g) = pull R m g := fun g => T.apply_symm_apply _
  have hturn : ∀ g, (turned P θ).classOf (e.symm (read g)) = turnClass P θ (P.classOf g) := by
    intro g
    obtain ⟨c, rfl⟩ := exists_element g
    rw [← hφ, hread]
    exact (hclass _ (c.map (toTurned P θ).continuous) _ (c.map m.continuous) fun t => rfl).trans
      (turnClass_freeClassOf P θ c).symm
  have hconj : ∀ g z, turnClass P θ (P.classOf g) = (turned P θ).classOf (e.symm z) →
      IsConj z (read g) := fun g z h => by
    obtain ⟨c, hc⟩ := exists_eq_conj_of_classOf_eq (h.symm.trans (hturn g).symm)
    exact isConj_iff.2 ⟨e c, e.symm.injective (by simpa using hc.symm)⟩
  have hinj : Function.Injective read := (injective_iff_map_eq_one read).2 fun g hg => by
    have h := hturn g
    rw [hg, ← map_one read, hturn] at h
    obtain ⟨c, hc⟩ := exists_eq_conj_of_classOf_eq ((turnClass P θ).injective h)
    rwa [mul_one, mul_inv_cancel] at hc
  have houter : read P.outerLoop = (List.ofFn of).prod := by
    let f : C(ℝ, R.space) := ⟨fun t => m ⟨circlePoint P.centre P.radius
      (P.baseAngle - 2 * π * t), P.circlePoint_mem_carrier _⟩, by
        unfold circlePoint
        fun_prop⟩
    obtain ⟨L, hL, hLt⟩ : ∃ L : Path P.basePoint P.basePoint, P.outerLoop = element L ∧
        ∀ t : I, L t = ⟨circlePoint P.centre P.radius (P.baseAngle - 2 * π * t),
          P.circlePoint_mem_carrier _⟩ := ⟨_, rfl, fun t => rfl⟩
    refine R.toPi_injective ?_
    rw [hread, hL, ← hol_circle R P.radius_pos hb hin (fun k => ?_) f fun t => ?_]
    · have h0 : f 0 = m P.basePoint := congrArg m (Subtype.ext (by simp [basePoint]))
      have h1 : f 1 = m P.basePoint := congrArg m (Subtype.ext (by
        simp [basePoint, circlePoint, Real.cos_sub_two_pi, Real.sin_sub_two_pi]))
      refine (R.holOf_cast (.mk (L.map m.continuous)) h0 h1).symm.trans (congrArg R.holOf ?_)
      rw [Rays.piece, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext1
      funext t
      simp [f, hLt, AffineMap.lineMap_apply_module]
    · have := hleft k
      simp only [basePoint, place_circlePoint] at this
      simpa [circlePoint] using this
    · show place P θ _ = _
      rw [place_circlePoint]
      congr 1
      ring
  obtain ⟨γ, hγ, hγh, hγp⟩ := P.exists_isStandardSystem
  have hgen : ∀ i, IsConj (of (rank i)) (read (γ i)) := fun i =>
    hconj _ _ (by rw [hγh, turnClass_holeClass, hhole])
  have hsurj : Function.Surjective read := by
    refine Function.Surjective.of_comp (g := FreeGroup.lift γ) (surjective_of_prod_eq
      (φ := read.comp (FreeGroup.lift γ)) (fun i => ⟨rank i, ?_⟩) ?_)
    · rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hgen i
    · rw [MonoidHom.comp_apply, map_list_prod, List.map_ofFn, ← houter, ← hγp]
      congr 3
      exact funext fun i => FreeGroup.lift_apply_of
  let E := MulEquiv.ofBijective read ⟨hinj, hsurj⟩
  refine ⟨⟨R, m, E, fun p => rfl, hin, hleft, fun c => hread _, fun i => ⟨rank i, ?_⟩,
    (E.symm_apply_eq).2 houter.symm⟩, hfoot⟩
  rw [← hγh]
  exact (P.classOf_eq_of_isConj (E.symm.toMonoidHom.map_isConj (hgen i))).symm.trans
    (congrArg P.classOf (E.symm_apply_apply _))

namespace BaseRays

variable {P} {θ : ℝ} (B : BaseRays P θ) {p q r : P.carrier}

/-- The word of the crossings of a path with the rays. -/
def word (c : Path p q) : FreeGroup (Fin n) :=
  (MulEquiv.ofBijective B.rays.toPi ⟨B.rays.toPi_injective, B.rays.toPi_surjective⟩).symm
    (B.rays.holOf (.mk (c.map B.map.continuous)))

theorem toPi_word (c : Path p q) :
    B.rays.toPi (B.word c) = B.rays.holOf (.mk (c.map B.map.continuous)) :=
  (MulEquiv.ofBijective B.rays.toPi ⟨B.rays.toPi_injective, B.rays.toPi_surjective⟩).apply_symm_apply
    _

theorem coords_element (c : Path P.basePoint P.basePoint) : B.coords (element c) = B.word c :=
  B.rays.toPi_injective (by rw [B.toPi_coords, B.toPi_word])

theorem word_trans (c : Path p q) (d : Path q r) : B.word (c.trans d) = B.word c * B.word d := by
  refine B.rays.toPi_injective ?_
  rw [map_mul, B.toPi_word, B.toPi_word, B.toPi_word, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, B.rays.holOf_trans]

theorem word_symm (c : Path p q) : B.word c.symm = (B.word c)⁻¹ := by
  refine B.rays.toPi_injective ?_
  rw [map_inv, B.toPi_word, B.toPi_word, ← holOf_symm]
  rfl

theorem word_cast (c : Path p q) {p' q' : P.carrier} (hp : p' = p) (hq : q' = q) :
    B.word (c.cast hp hq) = B.word c := by
  subst hp hq
  rfl

/-- A path that misses the rays has the empty word. -/
theorem word_eq_one (c : Path p q) (h : ∀ t, (B.map (c t)).1 ∈ B.rays.slit) : B.word c = 1 :=
  B.rays.toPi_injective (by rw [map_one, B.toPi_word]; exact B.rays.holOf_eq_one _ h)

/-- The free class of a loop is that of its word. -/
theorem freeClassOf_eq (c : Path p p) :
    Goldman.freeClassOf (.mk c) =
      classMap B.coords.symm.toMonoidHom (ConjClasses.mk (B.word c)) := by
  have := isPathConnected_iff_pathConnectedSpace.1 P.isPathConnected_carrier
  let s := PathConnectedSpace.somePath P.basePoint p
  have h := B.coords_element ((s.trans c).trans s.symm)
  rw [B.word_trans, B.word_trans, B.word_symm, ← B.coords.eq_symm_apply] at h
  refine (Goldman.freeClassOf_conj (.mk s) (.mk c)).symm.trans ((congrArg P.classOf h).trans ?_)
  exact congrArg (classMap B.coords.symm.toMonoidHom)
    (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨B.word s, rfl⟩)).symm

/-- The coordinates of a standard system are equivariant. -/
theorem isEquivariant (K : Type*) [Field K] {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ) :
    Gap.IsEquivariant K (B.coords.toMonoidHom.comp (FreeGroup.lift γ)) := by
  refine Gap.isEquivariant_of_prod_eq K (fun i => ?_) ?_
  · obtain ⟨j, hj⟩ := B.hole i
    obtain ⟨c, hc⟩ := exists_eq_conj_of_classOf_eq (hj.trans (hγ.2.1 i).symm)
    refine ⟨j, isConj_iff.2 ⟨B.coords c, ?_⟩⟩
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hc]
    simp
  · have h : FreeGroup.lift γ (List.ofFn of).prod = P.outerLoop := by
      rw [map_list_prod, List.map_ofFn, ← hγ.2.2]
      congr 2
      exact funext fun i => FreeGroup.lift_apply_of
    rw [MonoidHom.comp_apply, h, ← B.outer]
    exact B.coords.apply_symm_apply _

end BaseRays

end FurtherTheory.GoldmanTuraev

end
