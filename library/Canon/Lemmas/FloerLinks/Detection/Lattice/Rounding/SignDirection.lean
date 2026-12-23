/-
Lemmas only: two functions with the signs of the faces rise along the same tangents.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarShare
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Topology.Order.ExtendFrom

/-!
# The direction in which a sign grows

In a plane the level `15 / 16` of the indicator of a sector is an arc, seen as a graph over the
share of one side.  Where faces of both signs are near, the arc runs from a point next to one
sign to a point next to the other.  So a function with the signs of the faces at these ends and
regular along the arc between them rises along the same tangents as the sign share.

## Main results

* `FloerLinks.Lattice.exists_levelArc`
* `FloerLinks.Lattice.IsPlanarAt.fderiv_pos_iff_signShare_pos`
-/

open Grid.Cubical Finset Filter Topology
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- On the level `15 / 16` of an upward sector that is not free on the second axis alone, the
points near both signs are the inner points of a graph between points next to opposite signs. -/
theorem exists_levelArc {m : Bool → Bool → Bool} {σ τ : Bool → Bool → ℝ} (hm : IsUpSector m)
    (hσ : ∀ i j, σ i j = 1 ∨ σ i j = -1) (hτ : ∀ i j, τ i j = 1 ∨ τ i j = -1)
    (hgraph : (∀ i j, m (!i) j = m i j) ∨ ¬∀ i j, m i (!j) = m i j)
    {X Z : ℝ} (hX : X ∈ Set.Ioo 0 1) (hZ : Z ∈ Set.Ioo 0 1) (hF : planeFun m X Z = 15 / 16)
    (hneg : ¬IsPlanePure m σ τ X Z (-1)) (hpos : ¬IsPlanePure m σ τ X Z 1) :
    ∃ (α β : ℝ) (φ : ℝ → ℝ) (s : ℝ), 0 ≤ α ∧ β ≤ 1 ∧ X ∈ Set.Ioo α β ∧ φ X = Z ∧
      ContinuousOn φ (Set.Icc α β) ∧ (∀ x ∈ Set.Ioo α β, DifferentiableAt ℝ φ x) ∧
      (∀ x ∈ Set.Icc α β, φ x ∈ Set.Icc 0 1 ∧ planeFun m x (φ x) = 15 / 16) ∧
      (∀ x ∈ Set.Ioo α β, φ x ∈ Set.Ioo 0 1 ∧
        ¬IsPlanePure m σ τ x (φ x) (-1) ∧ ¬IsPlanePure m σ τ x (φ x) 1) ∧
      (s = 1 ∨ s = -1) ∧ IsPlanePure m σ τ α (φ α) s ∧ IsPlanePure m σ τ β (φ β) (-s) := by
  have hne : ∀ {s t : ℝ}, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → (s ≠ -1 ∨ t ≠ -1) →
      (s ≠ 1 ∨ t ≠ 1) → t = -s := by
    rintro s t (rfl | rfl) (rfl | rfl) <;> norm_num
  obtain ⟨hX0, hX1⟩ := hX
  obtain ⟨hZ0, hZ1⟩ := hZ
  rcases h10 : m true false <;> rcases h01 : m false true <;> rcases h00 : m false false <;>
    first
    | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
    | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
    | simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero] at hF
  · -- a quadrant
    have key : ∀ {x z : ℝ}, 0 < x → 0 < z → ∀ {s : ℝ}, IsPlanePure m σ τ x z s ↔
        ((x < 1 → σ true true = s) ∧ (z < 1 → τ true true = s)) := fun {x z} hx hz {s} => by
      simp [IsPlanePure, IsPlaneWeighted, planeWeight, hm.top, h10, h01, h00, hx, hz]
    have hst : τ true true = -σ true true := by
      rw [key hX0 hZ0] at hneg hpos
      exact hne (hσ _ _) (hτ _ _) (by tauto) (by tauto)
    refine ⟨15 / 16, 1, fun x => 15 / 16 / x, σ true true, by norm_num, le_rfl,
      ⟨by nlinarith, hX1⟩, by rw [div_eq_iff hX0.ne']; linarith,
      continuousOn_const.div continuousOn_id fun x hx => (by linarith [hx.1] : x ≠ 0),
      fun x hx => (differentiableAt_const _).div differentiableAt_id (by linarith [hx.1]),
      fun x hx => ?_, fun x hx => ?_, hσ _ _, ?_, ?_⟩
    · have hx0 : 0 < x := by linarith [hx.1]
      refine ⟨⟨by positivity, (div_le_one hx0).2 hx.1⟩, ?_⟩
      simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero]
      field_simp
    · have hx0 : 0 < x := by linarith [hx.1]
      have hz : 15 / 16 / x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hx0).2 hx.1⟩
      refine ⟨hz, fun h => ?_, fun h => ?_⟩ <;> rw [key hx0 hz.1] at h <;>
        rcases hσ true true with e | e <;> linarith [h.1 hx.2, h.2 hz.2]
    · dsimp only
      rw [div_self (by norm_num)]
      exact (key (by norm_num) one_pos).2 ⟨fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩
    · dsimp only
      rw [div_one]
      exact (key one_pos (by norm_num)).2 ⟨fun h => absurd h (lt_irrefl _), fun _ => hst⟩
  · -- the upper half of the second axis
    have key : ∀ {x : ℝ} {s : ℝ}, IsPlanePure m σ τ x (15 / 16) s ↔
        ((0 < x → τ true true = s) ∧ (x < 1 → τ false true = s)) := fun {x s} => by
      simp [IsPlanePure, IsPlaneWeighted, planeWeight, hm.top, h10, h01, h00]
      norm_num
      tauto
    obtain rfl : Z = 15 / 16 := by linarith
    have hst : τ true true = -τ false true := by
      rw [key] at hneg hpos
      exact hne (hτ _ _) (hτ _ _) (by tauto) (by tauto)
    refine ⟨0, 1, fun _ => 15 / 16, τ false true, le_rfl, le_rfl, ⟨hX0, hX1⟩, rfl,
      continuousOn_const, fun x _ => differentiableAt_const _, fun x _ => ⟨by norm_num, ?_⟩,
      fun x hx => ⟨by norm_num, fun h => ?_, fun h => ?_⟩, hτ _ _, ?_, ?_⟩
    · simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero]
      ring
    · rw [key] at h
      rcases hτ false true with e | e <;> linarith [h.1 hx.1, h.2 hx.2]
    · rw [key] at h
      rcases hτ false true with e | e <;> linarith [h.1 hx.1, h.2 hx.2]
    · exact key.2 ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    · exact key.2 ⟨fun _ => hst, fun h => absurd h (lt_irrefl _)⟩
  · -- the half plane of the first axis is excluded
    rcases hgraph with h | h
    · exact absurd (h false false) (by simp [h10, h00])
    · exact absurd (fun i j => by cases i <;> cases j <;> simp [hm.top, h10, h01, h00]) h
  · -- three quadrants
    have key : ∀ {x z : ℝ}, x < 1 → z < 1 → ∀ {s : ℝ}, IsPlanePure m σ τ x z s ↔
        ((0 < x → σ true false = s) ∧ (0 < z → τ false true = s)) := fun {x z} hx hz {s} => by
      simp [IsPlanePure, IsPlaneWeighted, planeWeight, hm.top, h10, h01, h00, hx, hz]
    have hst : σ true false = -τ false true := by
      rw [key hX1 hZ1] at hneg hpos
      exact hne (hτ _ _) (hσ _ _) (by tauto) (by tauto)
    refine ⟨0, 15 / 16, fun x => (15 / 16 - x) / (1 - x), τ false true, le_rfl, by norm_num,
      ⟨hX0, by nlinarith⟩, by rw [div_eq_iff (by linarith)]; linarith,
      (continuousOn_const.sub continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun x hx => (by linarith [hx.2] : (1 : ℝ) - x ≠ 0),
      fun x hx => ((differentiableAt_const _).sub differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.2 (by linarith [hx.2])),
      fun x hx => ?_, fun x hx => ?_, hτ _ _, ?_, ?_⟩
    · have hx1 : 0 < 1 - x := by linarith [hx.2]
      refine ⟨⟨div_nonneg (by linarith [hx.2]) hx1.le, (div_le_one hx1).2 (by linarith)⟩, ?_⟩
      simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero]
      field_simp
      ring
    · have hx1 : x < 1 := by linarith [hx.2]
      have hz : (15 / 16 - x) / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hx.2]) (sub_pos.2 hx1), (div_lt_one (sub_pos.2 hx1)).2 (by linarith)⟩
      refine ⟨hz, fun h => ?_, fun h => ?_⟩ <;> rw [key hx1 hz.2] at h <;>
        rcases hτ false true with e | e <;> linarith [h.1 hx.1, h.2 hz.1]
    · dsimp only
      rw [sub_zero, sub_zero, div_one]
      exact (key zero_lt_one (by norm_num)).2 ⟨fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    · dsimp only
      rw [sub_self, zero_div]
      exact (key (by norm_num) zero_lt_one).2 ⟨fun _ => hst, fun h => absurd h (lt_irrefl _)⟩
  · linarith

/-- On the level `15 / 16` only one sign is near a point with the whole share of a side. -/
theorem exists_pure_of_share_eq {m : Bool → Bool → Bool} {σ τ : Bool → Bool → ℝ}
    (hm : IsUpSector m) (hτ : ∀ i j, τ i j = 1 ∨ τ i j = -1) {X Z : ℝ} (hX : X = 0 ∨ X = 1)
    (hF : planeFun m X Z = 15 / 16) :
    ∃ s, (s = 1 ∨ s = -1) ∧ IsPlanePure m σ τ X Z s := by
  rcases h10 : m true false <;> rcases h01 : m false true <;> rcases h00 : m false false <;>
    first
    | exact absurd (h10.symm.trans (hm.left false h00)) Bool.false_ne_true
    | exact absurd (h01.symm.trans (hm.right false h00)) Bool.false_ne_true
    | simp only [planeFun, Fintype.sum_bool, hm.top, h10, h01, h00, planeWeight, if_true,
        if_false, Bool.false_eq_true, add_zero] at hF
  all_goals rcases hX with rfl | rfl
  all_goals try linarith
  all_goals
    first
    | (refine ⟨τ true true, hτ _ _, ?_⟩
       simp [IsPlanePure, IsPlaneWeighted, planeWeight, hm.top, h10, h01, h00]
       done)
    | (refine ⟨τ false true, hτ _ _, ?_⟩
       simp [IsPlanePure, IsPlaneWeighted, planeWeight, hm.top, h10, h01, h00])

/-- The step is strictly monotone in the overlap. -/
theorem strictMonoOn_step : StrictMonoOn step (Set.Icc (-1 / 4) (1 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_step.continuous.continuousOn fun x hx => by
    rw [interior_Icc] at hx
    exact deriv_step_pos hx.1 hx.2

/-- The step has an inverse on the overlap, differentiable inside. -/
theorem exists_step_inverse : ∃ f : ℝ → ℝ, Continuous f ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ step (f x) = x) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (deriv step (f x))⁻¹ x ∧ 0 < deriv step (f x) := by
  have hmap : Set.MapsTo step (Set.Icc (-1 / 4) (1 / 4)) (Set.Icc 0 1) := fun t _ =>
    ⟨step_nonneg t, step_le_one t⟩
  have hbij : Function.Bijective (hmap.restrict step _ _) := by
    refine ⟨fun a b h => Subtype.ext (strictMonoOn_step.injOn a.2 b.2 (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (show (-1 / 4 : ℝ) ≤ 1 / 4 by norm_num)
      contDiff_step.continuous.continuousOn
      (show (y : ℝ) ∈ Set.Icc (step (-1 / 4)) (step (1 / 4)) by
        rw [step_of_le le_rfl, step_of_ge le_rfl]; exact y.2)
    exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (contDiff_step.continuous.continuousOn.mapsToRestrict hmap)
  let f : ℝ → ℝ := Set.IccExtend (zero_le_one (α := ℝ)) fun y => (e.symm y : ℝ)
  have hf : Continuous f := (continuous_subtype_val.comp e.symm.continuous).Icc_extend'
  have hspec : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      f x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ step (f x) = x := fun x hx => by
    simp only [f, Set.IccExtend_of_mem _ _ hx]
    exact ⟨(e.symm _).2, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  refine ⟨f, hf, hspec, fun x hx => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, hstep⟩ := hspec x (Set.Ioo_subset_Icc_self hx)
  have hd : 0 < deriv step (f x) := by
    refine deriv_step_pos (h₁.lt_of_ne fun h => ?_) (h₂.lt_of_ne fun h => ?_)
    · rw [← h, step_of_le le_rfl] at hstep
      exact hx.1.ne hstep
    · rw [h, step_of_ge le_rfl] at hstep
      exact hx.2.ne hstep.symm
  refine ⟨HasDerivAt.of_local_left_inverse hf.continuousAt
    ((contDiff_step.differentiable (by simp)) _).hasDerivAt hd.ne' ?_, hd⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (hspec y (Set.Ioo_subset_Icc_self hy)).2

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o : Octant} {A B C : Plane}
  {p w : ℝ × ℝ × ℝ}

/-- A point of the square about the vertex in the plane through `p`. -/
def InSquare (v : Vertex) (A B C : Plane) (p q : ℝ × ℝ × ℝ) : Prop :=
  pointCoord C q = pointCoord C p ∧ |pointCoord A q - normalCoord A v| ≤ 1 / 4 ∧
    |pointCoord B q - normalCoord B v| ≤ 1 / 4

/-- A nonzero vector of the plane that keeps the indicator and is supported in the overlap. -/
def IsLevelTangent (sheets : Set Square) (v : Vertex) (o : Octant) (A B C : Plane)
    (q w : ℝ × ℝ × ℝ) : Prop :=
  pointCoord C w = 0 ∧ w ≠ 0 ∧ fderiv ℝ (sectorFun sheets v o) q w = 0 ∧
    (pointCoord A w ≠ 0 → |pointCoord A q - normalCoord A v| < 1 / 4) ∧
    (pointCoord B w ≠ 0 → |pointCoord B q - normalCoord B v| < 1 / 4)

/-- A function with the signs of the faces on the level, regular along it where both are near. -/
structure HasFaceSigns (sheets : Set Square) (neg : Square → Bool) (v : Vertex) (o : Octant)
    (A B C : Plane) (p : ℝ × ℝ × ℝ) (G : ℝ × ℝ × ℝ → ℝ) : Prop where
  /-- It is differentiable on the square. -/
  differentiable : ∀ q, InSquare v A B C p q → DifferentiableAt ℝ G q
  /-- Next to negative faces only it is negative. -/
  negative : ∀ q, InSquare v A B C p q → sectorFun sheets v o q = 15 / 16 →
    IsShareOfSign sheets neg v o q (-1) → G q < 0
  /-- Next to positive faces only it is positive. -/
  positive : ∀ q, InSquare v A B C p q → sectorFun sheets v o q = 15 / 16 →
    IsShareOfSign sheets neg v o q 1 → 0 < G q
  /-- Where both are near it is regular along the level. -/
  regular : ∀ q, InSquare v A B C p q → sectorFun sheets v o q = 15 / 16 →
    ¬IsShareOfSign sheets neg v o q (-1) → ¬IsShareOfSign sheets neg v o q 1 →
      ∀ w, IsLevelTangent sheets v o A B C q w → fderiv ℝ G q w ≠ 0

/-- Coordinates on three different axes determine a point. -/
theorem ext_axes (hA : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) {q q' : ℝ × ℝ × ℝ}
    (h₁ : pointCoord A q = pointCoord A q') (h₂ : pointCoord B q = pointCoord B q')
    (h₃ : pointCoord C q = pointCoord C q') : q = q' :=
  ext_pointCoord fun r => by
    rcases (show r = A ∨ r = B ∨ r = C by
      cases r <;> cases A <;> cases B <;> cases C <;> simp_all) with rfl | rfl | rfl
    exacts [h₁, h₂, h₃]

/-- The sign share has the signs of the faces. -/
theorem IsPlanarAt.hasFaceSigns_signShare (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) :
    HasFaceSigns sheets neg v o A B C p (signShare sheets neg v o) := by
  refine ⟨fun q _ => (contDiff_signShare.differentiable (by simp)) q,
    fun q _ hF hs => ?_, fun q _ hF hs => ?_,
    fun q _ _ hn hp' w ⟨hC, hw, hl, hA, hB⟩ =>
      h.fderiv_signShare_ne_zero hac hn hp' hA hB ?_ hl⟩
  · linarith [h.signShare_le_of_sign hac hF hs]
  · linarith [h.le_signShare_of_sign hac hF hs]
  · by_contra! h0
    exact hw (ext_axes h.ne h.neA h.neB (by rw [h0.1]; cases A <;> rfl)
      (by rw [h0.2]; cases B <;> rfl) (by rw [hC]; cases C <;> rfl))

/-- Where both signs are near on the level, the point is in the overlap of the two axes. -/
theorem IsPlanarAt.abs_lt_of_mixed (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) (hF : sectorFun sheets v o p = 15 / 16)
    (hneg : ¬IsShareOfSign sheets neg v o p (-1)) (hpos : ¬IsShareOfSign sheets neg v o p 1) :
    |pointCoord A p - normalCoord A v| < 1 / 4 := by
  by_contra! hle
  obtain ⟨M⟩ := h.exists_planeModel hac
  have hX : axisShare v A (M.up A) p = 0 ∨ axisShare v A (M.up A) p = 1 := by
    rw [axisShare, sideWeight_eq_step]
    rcases le_abs'.1 hle with hl | hl <;> cases M.up A <;> simp only [sideSgn]
    exacts [.inr (step_of_ge (by norm_num; linarith)), .inl (step_of_le (by norm_num; linarith)),
      .inl (step_of_le (by norm_num; linarith)), .inr (step_of_ge (by norm_num; linarith))]
  obtain ⟨s, hs, hpure⟩ := exists_pure_of_share_eq (σ := M.signA) M.isUp M.unitB hX
    ((M.fun_eq p).symm.trans hF)
  rcases hs with rfl | rfl
  exacts [hpos ((M.pure_iff p 1).2 hpure), hneg ((M.pure_iff p (-1)).2 hpure)]

/-- Along an arc between points next to opposite signs two functions with the signs of the faces
change at the same rate up to a positive factor. -/
theorem deriv_mul_pos_of_ends {γ γ' : ℝ → ℝ} {α β x : ℝ} (hx : x ∈ Set.Ioo α β)
    (hc : ContinuousOn γ (Set.Icc α β)) (hc' : ContinuousOn γ' (Set.Icc α β))
    (hd : ∀ y ∈ Set.Ioo α β, DifferentiableAt ℝ γ y ∧ deriv γ y ≠ 0)
    (hd' : ∀ y ∈ Set.Ioo α β, DifferentiableAt ℝ γ' y ∧ deriv γ' y ≠ 0)
    (he : 0 < (γ β - γ α) * (γ' β - γ' α)) : 0 < deriv γ x * deriv γ' x := by
  have key : ∀ {γ : ℝ → ℝ}, ContinuousOn γ (Set.Icc α β) →
      (∀ y ∈ Set.Ioo α β, DifferentiableAt ℝ γ y ∧ deriv γ y ≠ 0) →
      0 < deriv γ x * (γ β - γ α) ∨ γ β = γ α := fun {γ} hc hd => by
    have hαβ : α < β := hx.1.trans hx.2
    obtain ⟨c, hc', hslope⟩ := exists_deriv_eq_slope γ hαβ hc
      fun y hy => (hd y hy).1.differentiableWithinAt
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo α β)
      (fun y hy => (hd y hy).1.hasDerivAt.hasDerivWithinAt) (fun y hy => (hd y hy).2) with h | h
    all_goals
      have h1 := h x hx
      have h2 := h c hc'
      rw [hslope] at h2
      left
      have h3 : 0 < β - α := sub_pos.2 hαβ
    · exact mul_pos_of_neg_of_neg h1 (by rwa [div_lt_iff₀ h3, zero_mul] at h2)
    · exact mul_pos h1 (by rwa [lt_div_iff₀ h3, zero_mul] at h2)
  rcases key hc hd with h | h <;> [skip; simp [h] at he]
  rcases key hc' hd' with h' | h' <;> [skip; simp [h'] at he]
  exact pos_of_mul_pos_left (by nlinarith : 0 < deriv γ x * deriv γ' x *
    ((γ β - γ α) * (γ' β - γ' α))) he.le

/-- **A function with the signs of the faces rises along the tangents along which the sign share
rises.** -/
theorem IsPlanarAt.fderiv_pos_iff_signShare_pos (h : IsPlanarAt sheets neg v o A B C)
    (hac : IsAcuteAt sheets v) {G : ℝ × ℝ × ℝ → ℝ}
    (hG : HasFaceSigns sheets neg v o A B C p G) (hF : sectorFun sheets v o p = 15 / 16)
    (hneg : ¬IsShareOfSign sheets neg v o p (-1)) (hpos : ¬IsShareOfSign sheets neg v o p 1)
    (hA : |pointCoord A p - normalCoord A v| < 1 / 4)
    (hB : |pointCoord B p - normalCoord B v| < 1 / 4)
    (hwC : pointCoord C w = 0) (hlevel : fderiv ℝ (sectorFun sheets v o) p w = 0) :
    0 < fderiv ℝ G p w ↔ 0 < fderiv ℝ (signShare sheets neg v o) p w := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  have hT := h.hasFaceSigns_signShare (p := p) hac
  suffices key : ∀ {A' B' : Plane} (uA uB : Bool) (m : Bool → Bool → Bool)
      (σ τ : Bool → Bool → ℝ), A' ≠ B' → A' ≠ C → B' ≠ C →
      |pointCoord A' p - normalCoord A' v| < 1 / 4 → |pointCoord B' p - normalCoord B' v| < 1 / 4 →
      IsUpSector m → (∀ i j, σ i j = 1 ∨ σ i j = -1) → (∀ i j, τ i j = 1 ∨ τ i j = -1) →
      ((∀ i j, m (!i) j = m i j) ∨ ¬∀ i j, m i (!j) = m i j) →
      (∀ q, sectorFun sheets v o q = planeFun m (axisShare v A' uA q) (axisShare v B' uB q)) →
      (∀ q s, IsShareOfSign sheets neg v o q s ↔
        IsPlanePure m σ τ (axisShare v A' uA q) (axisShare v B' uB q) s) →
      (∀ q, InSquare v A' B' C p q → InSquare v A B C p q) →
      (∀ q w, IsLevelTangent sheets v o A' B' C q w → IsLevelTangent sheets v o A B C q w) →
      ∃ d, IsLevelTangent sheets v o A B C p d ∧
        0 < fderiv ℝ G p d * fderiv ℝ (signShare sheets neg v o) p d by
    -- the tangents at the point are one line
    have hline : ∀ {d}, IsLevelTangent sheets v o A B C p d →
        w = (fderiv ℝ (signShare sheets neg v o) p w / fderiv ℝ (signShare sheets neg v o) p d) •
          d := fun {d} hd => by
      have hd0 := hT.regular p ⟨rfl, hA.le, hB.le⟩ hF hneg hpos d hd
      by_contra hne
      refine hT.regular p ⟨rfl, hA.le, hB.le⟩ hF hneg hpos _
        ⟨?_, sub_ne_zero.2 hne, ?_, fun _ => hA, fun _ => hB⟩ ?_
      · rw [show ∀ (u : ℝ) (a b : ℝ × ℝ × ℝ),
          pointCoord C (a - u • b) = pointCoord C a - u * pointCoord C b from
            fun u a b => by cases C <;> rfl, hwC, hd.1, mul_zero, sub_zero]
      · rw [map_sub, map_smul, hlevel, hd.2.2.1, smul_zero, sub_zero]
      · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd0, sub_self]
    obtain ⟨d, hd, hprod⟩ : ∃ d, IsLevelTangent sheets v o A B C p d ∧
        0 < fderiv ℝ G p d * fderiv ℝ (signShare sheets neg v o) p d := by
      by_cases hgr : (∀ i j, M.sector (!i) j = M.sector i j) ∨
          ¬∀ i j, M.sector i (!j) = M.sector i j
      · exact key (M.up A) (M.up B) M.sector M.signA M.signB h.ne h.neA h.neB hA hB M.isUp M.unitA
          M.unitB hgr M.fun_eq M.pure_iff (fun _ => id) fun _ _ => id
      · push Not at hgr
        exact key (M.up B) (M.up A) (fun i j => M.sector j i) (fun i j => M.signB j i)
          (fun i j => M.signA j i) h.ne.symm h.neB h.neA hB hA M.isUp.swap (fun i j => M.unitB j i)
          (fun i j => M.unitA j i) (Or.inl fun i j => hgr.2 j i)
          (fun q => (M.fun_eq q).trans planeFun_swap.symm)
          (fun q s => (M.pure_iff q s).trans
            ⟨fun e => ⟨fun i j => e.2 j i, fun i j => e.1 j i⟩,
              fun e => ⟨fun i j => e.2 j i, fun i j => e.1 j i⟩⟩)
          (fun q hq => ⟨hq.1, hq.2.2, hq.2.1⟩)
          fun q w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2, hw.2.2.2.1⟩
    set k := fderiv ℝ (signShare sheets neg v o) p w / fderiv ℝ (signShare sheets neg v o) p d
      with hk
    have he : fderiv ℝ G p w = k * fderiv ℝ G p d := by
      conv_lhs => rw [hline hd]
      rw [map_smul, smul_eq_mul]
    have hd0 := right_ne_zero_of_mul hprod.ne'
    have he' : fderiv ℝ (signShare sheets neg v o) p w =
        k * fderiv ℝ (signShare sheets neg v o) p d := (div_mul_cancel₀ _ hd0).symm
    rw [he, he']
    constructor <;> intro hh <;> by_contra hn <;> rw [not_lt] at hn <;>
      nlinarith [mul_pos hprod hh,
        mul_nonpos_of_nonpos_of_nonneg hn (mul_self_nonneg (fderiv ℝ G p d)),
        mul_nonpos_of_nonpos_of_nonneg hn
          (mul_self_nonneg (fderiv ℝ (signShare sheets neg v o) p d))]
  intro A' B' uA uB m σ τ hne hAC hBC hA' hB' hm hσ hτ hgraph hFeq hpure hsq htan
  obtain ⟨f, hf, hfs, hfd⟩ := exists_step_inverse
  obtain ⟨α, β, φ, s, hα, hβ, hX, hφX, hφc, hφd, hlev, hin, hs, hpα, hpβ⟩ :=
    exists_levelArc hm hσ hτ hgraph (axisShare_mem_Ioo hA') (axisShare_mem_Ioo hB')
      ((hFeq p).symm.trans hF) (fun e => hneg ((hpure p _).2 e)) (fun e => hpos ((hpure p _).2 e))
  have hval : ∀ (u : Bool) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      |sideSgn u * f x| ≤ 1 / 4 ∧ sideWeight u (sideSgn u * f x) = x := fun u x hx => by
    obtain ⟨hb, he⟩ := hfs x hx
    refine ⟨?_, by rw [sideWeight_eq_step, ← mul_assoc]; cases u <;> simp [sideSgn, he]⟩
    cases u <;> simp [sideSgn, abs_le] <;> constructor <;> linarith [hb.1, hb.2]
  -- the arc in space
  let q : ℝ → ℝ × ℝ × ℝ := fun x => ofCoord fun r =>
    if r = A' then normalCoord A' v + sideSgn uA * f x
    else if r = B' then normalCoord B' v + sideSgn uB * f (φ x) else pointCoord C p
  have hqA : ∀ x, pointCoord A' (q x) - normalCoord A' v = sideSgn uA * f x := fun x => by
    simp [q]
  have hqB : ∀ x, pointCoord B' (q x) - normalCoord B' v = sideSgn uB * f (φ x) := fun x => by
    simp [q, hne.symm]
  have hqC : ∀ x, pointCoord C (q x) = pointCoord C p := fun x => by
    simp [q, hAC.symm, hBC.symm]
  have hI : ∀ {x}, x ∈ Set.Icc α β → x ∈ Set.Icc (0 : ℝ) 1 := fun hx =>
    ⟨hα.trans hx.1, hx.2.trans hβ⟩
  have hshare : ∀ {x}, x ∈ Set.Icc α β →
      InSquare v A B C p (q x) ∧ axisShare v A' uA (q x) = x ∧
        axisShare v B' uB (q x) = φ x ∧ sectorFun sheets v o (q x) = 15 / 16 := fun {x} hx => by
    obtain ⟨h1, e1⟩ := hval uA (hI hx)
    obtain ⟨h2, e2⟩ := hval uB (hlev x hx).1
    have eA : axisShare v A' uA (q x) = x := by rw [axisShare, hqA, e1]
    have eB : axisShare v B' uB (q x) = φ x := by rw [axisShare, hqB, e2]
    refine ⟨hsq _ ⟨hqC x, by rwa [hqA], by rwa [hqB]⟩, eA, eB, ?_⟩
    rw [hFeq, eA, eB]
    exact (hlev x hx).2
  have hqc : ContinuousOn q (Set.Icc α β) := by
    have hc : ∀ r, ContinuousOn (fun x => pointCoord r (q x)) (Set.Icc α β) := fun r => by
      simp only [q, pointCoord_ofCoord]
      split_ifs
      exacts [continuousOn_const.add (continuousOn_const.mul hf.continuousOn),
        continuousOn_const.add (continuousOn_const.mul (hf.comp_continuousOn hφc)),
        continuousOn_const]
    exact (hc .yz).prodMk ((hc .xz).prodMk (hc .xy))
  have hqd : ∀ x ∈ Set.Ioo α β, DifferentiableAt ℝ q x ∧
      IsLevelTangent sheets v o A B C (q x) (deriv q x) := fun x hx => by
    obtain ⟨hfx, hpos'⟩ := hfd x ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩
    obtain ⟨hfz, hposz⟩ := hfd (φ x) (hin x hx).1
    have hd : ∀ r, DifferentiableAt ℝ (fun x => pointCoord r (q x)) x := fun r => by
      simp only [q, pointCoord_ofCoord]
      split_ifs
      exacts [(differentiableAt_const _).add ((differentiableAt_const _).mul hfx.differentiableAt),
        (differentiableAt_const _).add ((differentiableAt_const _).mul
          (hfz.differentiableAt.comp x (hφd x hx))), differentiableAt_const _]
    have hdq : DifferentiableAt ℝ q x := (hd .yz).prodMk ((hd .xz).prodMk (hd .xy))
    have hcoord : ∀ r, pointCoord r (deriv q x) = deriv (fun x => pointCoord r (q x)) x :=
      fun r => by
        cases r
        · exact (hasFDerivAt_snd.comp_hasDerivAt x
            (hasFDerivAt_snd.comp_hasDerivAt x hdq.hasDerivAt)).deriv.symm
        · exact (hasFDerivAt_fst.comp_hasDerivAt x
            (hasFDerivAt_snd.comp_hasDerivAt x hdq.hasDerivAt)).deriv.symm
        · exact (hasFDerivAt_fst.comp_hasDerivAt x hdq.hasDerivAt).deriv.symm
    have hA0 : pointCoord A' (deriv q x) ≠ 0 := by
      rw [hcoord, show (fun x => pointCoord A' (q x)) =
        fun x => (normalCoord A' v : ℝ) + sideSgn uA * f x from funext fun x => by simp [q]]
      rw [((hfx.const_mul (sideSgn uA)).const_add _).deriv]
      exact mul_ne_zero (by cases uA <;> simp [sideSgn]) (inv_ne_zero hpos'.ne')
    have hlt : ∀ (u : Bool) {y : ℝ}, y ∈ Set.Ioo (0 : ℝ) 1 → |sideSgn u * f y| < 1 / 4 :=
      fun u y hy => by
      obtain ⟨⟨hb, hb'⟩, he⟩ := hfs y (Set.Ioo_subset_Icc_self hy)
      have h1 : -1 / 4 < f y := hb.lt_of_ne fun e => by
        rw [← e, step_of_le le_rfl] at he
        exact hy.1.ne he
      have h2 : f y < 1 / 4 := hb'.lt_of_ne fun e => by
        rw [e, step_of_ge le_rfl] at he
        exact hy.2.ne he.symm
      cases u <;> simp [sideSgn, abs_lt] <;> constructor <;> linarith
    refine ⟨hdq, htan _ _ ⟨?_, fun h0 => hA0 (by rw [h0]; cases A' <;> rfl), ?_,
      fun _ => by rw [hqA]; exact hlt uA ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩,
      fun _ => by rw [hqB]; exact hlt uB (hin x hx).1⟩⟩
    · rw [hcoord, show (fun x => pointCoord C (q x)) = fun _ => pointCoord C p from funext hqC,
        deriv_const]
    · have h1 := ((contDiff_sectorFun (sheets := sheets) (v := v) (o := o)).differentiable
        (by simp) (q x)).hasFDerivAt.comp_hasDerivAt x hdq.hasDerivAt
      refine h1.unique ((hasDerivAt_const x (15 / 16 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hshare (Set.Ioo_subset_Icc_self hy)).2.2.2
  have hcomp : ∀ {H : ℝ × ℝ × ℝ → ℝ}, HasFaceSigns sheets neg v o A B C p H →
      ContinuousOn (H ∘ q) (Set.Icc α β) ∧
        (∀ y ∈ Set.Ioo α β, DifferentiableAt ℝ (H ∘ q) y ∧ deriv (H ∘ q) y ≠ 0) ∧
        (∀ y ∈ Set.Ioo α β, deriv (H ∘ q) y = fderiv ℝ H (q y) (deriv q y)) ∧
        (s = 1 → H (q β) < 0 ∧ 0 < H (q α)) ∧ (s = -1 → H (q α) < 0 ∧ 0 < H (q β)) := by
    intro H hH
    have hαβ : α ≤ β := (hX.1.trans hX.2).le
    have hchain : ∀ y ∈ Set.Ioo α β, HasDerivAt (H ∘ q) (fderiv ℝ H (q y) (deriv q y)) y :=
      fun y hy => (hH.differentiable _ (hshare (Set.Ioo_subset_Icc_self hy)).1).hasFDerivAt
        |>.comp_hasDerivAt y (hqd y hy).1.hasDerivAt
    have hend : ∀ {y t}, y ∈ Set.Icc α β → IsPlanePure m σ τ y (φ y) t →
        IsShareOfSign sheets neg v o (q y) t := fun {y t} hy ht => by
      obtain ⟨-, e₁, e₂, -⟩ := hshare hy
      rwa [hpure, e₁, e₂]
    refine ⟨fun y hy => (hH.differentiable _ (hshare hy).1).continuousAt.comp_continuousWithinAt
      (hqc y hy), fun y hy => ⟨(hchain y hy).differentiableAt, ?_⟩,
      fun y hy => (hchain y hy).deriv, fun e => ?_, fun e => ?_⟩
    · rw [(hchain y hy).deriv]
      obtain ⟨hsq', e₁, e₂, hFq⟩ := hshare (Set.Ioo_subset_Icc_self hy)
      refine hH.regular _ hsq' hFq ?_ ?_ _ (hqd y hy).2 <;> rw [hpure, e₁, e₂]
      exacts [(hin y hy).2.1, (hin y hy).2.2]
    all_goals subst e
    · exact ⟨hH.negative _ (hshare (Set.right_mem_Icc.2 hαβ)).1
          (hshare (Set.right_mem_Icc.2 hαβ)).2.2.2 (hend (Set.right_mem_Icc.2 hαβ) hpβ),
        hH.positive _ (hshare (Set.left_mem_Icc.2 hαβ)).1
          (hshare (Set.left_mem_Icc.2 hαβ)).2.2.2 (hend (Set.left_mem_Icc.2 hαβ) hpα)⟩
    · refine ⟨hH.negative _ (hshare (Set.left_mem_Icc.2 hαβ)).1
          (hshare (Set.left_mem_Icc.2 hαβ)).2.2.2 (hend (Set.left_mem_Icc.2 hαβ) hpα),
        hH.positive _ (hshare (Set.right_mem_Icc.2 hαβ)).1
          (hshare (Set.right_mem_Icc.2 hαβ)).2.2.2 ?_⟩
      simpa using hend (Set.right_mem_Icc.2 hαβ) hpβ
  obtain ⟨c₁, d₁, v₁, p₁, n₁⟩ := hcomp hG
  obtain ⟨c₂, d₂, v₂, p₂, n₂⟩ := hcomp hT
  set x₀ := axisShare v A' uA p
  have hq0 : q x₀ = p := by
    have hinv : ∀ (u : Bool) (r : Plane), |pointCoord r p - normalCoord r v| < 1 / 4 →
        sideSgn u * f (axisShare v r u p) = pointCoord r p - normalCoord r v := fun u r hr => by
      obtain ⟨hb, he⟩ := hfs _ (axisShare_mem v r u p)
      obtain ⟨h1, h2⟩ := abs_lt.1 hr
      have := strictMonoOn_step.injOn hb
        (show sideSgn u * (pointCoord r p - normalCoord r v) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) by
          cases u <;> constructor <;> simp [sideSgn] <;> linarith)
        (he.trans (by rw [axisShare, sideWeight_eq_step]))
      rw [this, ← mul_assoc]
      cases u <;> simp [sideSgn]
    refine ext_axes hne hAC hBC ?_ ?_ (hqC _)
    · linarith [hqA x₀, hinv uA A' hA']
    · have := hqB x₀
      rw [hφX] at this
      linarith [hinv uB B' hB']
  refine ⟨deriv q x₀, hq0 ▸ (hqd x₀ hX).2, ?_⟩
  have hmul := deriv_mul_pos_of_ends hX c₁ c₂ d₁ d₂ (by
    rcases hs with e | e
    · simp only [Function.comp_apply]
      exact mul_pos_of_neg_of_neg (by linarith [(p₁ e).1, (p₁ e).2])
        (by linarith [(p₂ e).1, (p₂ e).2])
    · simp only [Function.comp_apply]
      exact mul_pos (by linarith [(n₁ e).1, (n₁ e).2]) (by linarith [(n₂ e).1, (n₂ e).2]))
  rwa [v₁ x₀ hX, v₂ x₀ hX, hq0] at hmul

end FloerLinks.Lattice

end
