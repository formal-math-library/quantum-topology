/-
Clear stubs.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.StandardPosition
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Clear stubs

Stubs that point at the centre are clear, and so are all stubs near the rim when little is shrunk
and the cuts are near the rim.

## Main results

* `FloerLinks.InnerMoves.IsInner.isClear_radial`: stubs pointing at the centre.
* `FloerLinks.InnerMoves.IsInner.exists_isClear`: short stubs.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {D : DrawnDiagram}

/-- How far the homothety moves a point. -/
theorem dist_homothety (ν : ℝ) (x : ℝ × ℝ) :
    dist (homothety o ν x) x = |1 - ν| * dist x o := by
  rw [homothety_eq_lineMap, dist_lineMap_right, Real.norm_eq_abs, dist_comm o x]

namespace IsInner

variable (h : IsInner D U m) (ho : o ∈ interior U)
include h ho

/-- A point shrunk by no more than a point of the rim is that point. -/
theorem eq_of_homothety_eq {p x : ℝ × ℝ} {s t : ℝ} (hp : p ∉ interior U) (hx : x ∈ U) (hs : 0 < s)
    (hst : s ≤ t) (e : homothety o t p = homothety o s x) : x = p := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact (homothety_injective o hs.ne' e).symm
  refine absurd (h.strictConvex.convex.openSegment_interior_self_subset_interior ho hx ?_) hp
  rw [openSegment_eq_image_lineMap]
  refine ⟨s / t, ⟨div_pos hs (hs.trans hlt), (div_lt_one (hs.trans hlt)).2 hlt⟩, ?_⟩
  simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, add_left_inj] at e
  rw [lineMap_apply_module', div_eq_inv_mul, ← smul_smul, ← e, smul_smul,
    inv_mul_cancel₀ (hs.trans hlt).ne', one_smul, sub_add_cancel]

/-- **Radial stubs.**  Stubs that point at the centre are clear. -/
theorem isClear_radial (τ : ℝ) {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) : IsClear U m o τ ν 0 D := by
  have hstub : ∀ e z y, y ∈ stub o τ ν 0 D e z → ∃ t ∈ Icc ν 1,
      y = homothety o t (point D e z) := fun e z y hy => by
    rw [stub, stubParam, zero_mul, zero_mul, add_zero, segment_eq_image_lineMap] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    refine ⟨(1 - a) + a * ν, ⟨by nlinarith [ha.1, ha.2, hν.2], by nlinarith [ha.1, hν.2]⟩, ?_⟩
    simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, lineMap_apply_module]
    module
  have hmem : ∀ e z, IsStubEnd D U e z → point D e z ∈ U := fun e z he =>
    h.point_mem he.1 (by rcases he.2.1 with e | e <;> simp [e])
  refine ⟨fun e z he f hf hne x hx hy => ?_, fun e z he c hc x hx hy => ?_,
    fun e z f z' he hf y hy hy' => ?_⟩
  · obtain ⟨t, ht, e'⟩ := hstub e z _ hy
    obtain rfl := h.eq_of_homothety_eq ho he.2.2 (h.strictConvex.convex.segment_subset hf.1 hf.2 hx)
      hν.1 ht.1 e'.symm
    obtain ⟨b, hb, hbx⟩ := mem_segment_iff.1 hx
    have hb' := h.eq_end_of_notMem_interior hf hb (hbx ▸ he.2.2)
    exact hne (h.eq_of_rim he.1 hf he.2.1 hb' he.2.2 hbx.symm).1.symm
  · obtain ⟨t, ht, e'⟩ := hstub e z _ hy
    have hxU := convexHull_min (h.corners_mem c hc) h.strictConvex.convex.interior hx
    obtain rfl := h.eq_of_homothety_eq ho he.2.2 (interior_subset hxU) hν.1 ht.1 e'.symm
    exact he.2.2 hxU
  · obtain ⟨t, ht, rfl⟩ := hstub e z y hy
    obtain ⟨t', ht', e'⟩ := hstub f z' _ hy'
    refine h.eq_of_rim he.1 hf.1 he.2.1 hf.2.1 he.2.2 ?_
    rcases le_total t t' with hle | hle
    · exact h.eq_of_homothety_eq ho hf.2.2 (hmem e z he) (hν.1.trans_le ht.1) hle e'.symm
    · exact (h.eq_of_homothety_eq ho he.2.2 (hmem f z' hf) (hν.1.trans_le ht'.1) hle e').symm

/-- **Short stubs.**  For cuts near the rim every stub is clear as long as little is shrunk. -/
theorem exists_isClear :
    ∃ τ ∈ Ioo (0 : ℝ) (1 / 2), ∀ ν ∈ Ico (1 - τ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      IsClear U m o τ ν w D := by
  classical
  let K : Fin D.numEdges → ℝ → Set (ℝ × ℝ) := fun e z =>
    ((⋃ f ∈ {f | InDisc D U f ∧ f ≠ e}, segment ℝ (D.tail f) (D.head f)) ∪
      ⋃ c ∈ {c : Fin D.numCrossings | m ≤ (c : ℕ)}, convexHull ℝ (corners D c)) ∪
      ((range D.tail ∪ range D.head) \ {point D e z})
  have hK : ∀ e z, IsStubEnd D U e z → point D e z ∈ (K e z)ᶜ := by
    rintro e z he ((hx | hx) | hx)
    · obtain ⟨f, ⟨hf, hne⟩, hfx⟩ := mem_iUnion₂.1 hx
      obtain ⟨b, hb, hbx⟩ := mem_segment_iff.1 hfx
      have hb' := h.eq_end_of_notMem_interior hf hb (hbx ▸ he.2.2)
      exact hne (h.eq_of_rim he.1 hf he.2.1 hb' he.2.2 hbx.symm).1.symm
    · obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.1 hx
      exact he.2.2 (convexHull_min (h.corners_mem c hc) h.strictConvex.convex.interior hcx)
    · exact hx.2 rfl
  have hclosed : ∀ e z, IsClosed (K e z) := fun e z => by
    refine IsClosed.union (IsClosed.union ?_ ?_)
      (((finite_range _).union (finite_range _)).subset sdiff_subset).isClosed
    · refine (toFinite _).isClosed_biUnion fun f _ => ?_
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image lineMap_continuous).isClosed
    · refine (toFinite _).isClosed_biUnion fun c _ => ?_
      exact Set.Finite.isClosed_convexHull ℝ ((((finite_singleton _).insert _).insert _).insert _)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, ∀ z ∈ ({0, 1} : Finset ℝ), IsStubEnd D U e z →
      Metric.closedBall (point D e z) δ ⊆ (K e z)ᶜ := by
    refine eventually_all.2 fun e => (Finset.eventually_all _).2 fun z _ => ?_
    by_cases he : IsStubEnd D U e z
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.1 ((hclosed e z).isOpen_compl.mem_nhds (hK e z he))
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' _
      exact (Metric.closedBall_subset_closedBall hδ'.2.le).trans hball
    · exact Eventually.of_forall fun _ k => absurd k he
  obtain ⟨δ, hball, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨R, hR⟩ := h.agree.2.1.isBounded.subset_closedBall o
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR (interior_subset ho))
  set τ := min (1 / 4) (δ / (6 * (R + 1))) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hτ1 : τ ≤ 1 / 4 := min_le_left _ _
  have hτR : τ * (6 * (R + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨τ, ⟨hτ0, by linarith⟩, fun ν hν w hw => ?_⟩
  have hmove : ∀ x ∈ U, dist (homothety o ν x) x ≤ τ * R := fun x hx => by
    rw [dist_homothety, abs_of_nonneg (by linarith [hν.2])]
    exact mul_le_mul (by linarith [hν.1]) (hR hx) dist_nonneg hτ0.le
  have hshort : ∀ e z, IsStubEnd D U e z → ∀ y ∈ stub o τ ν w D e z,
      dist y (point D e z) ≤ 3 * τ * R := by
    intro e z he y hy
    have hy₁ := stubParam_mem (w := w) ⟨hτ0, by linarith⟩ hw he.2.1
    refine Metric.mem_closedBall.1 ((convex_closedBall _ _).segment_subset
      (Metric.mem_closedBall_self (by positivity)) (Metric.mem_closedBall.2 ?_) hy)
    refine (dist_triangle _ (point D e (stubParam τ w z)) _).trans ?_
    have h₂ : dist (point D e (stubParam τ w z)) (point D e z) ≤ τ * (2 * R) := by
      rw [point, point, dist_lineMap_lineMap]
      refine mul_le_mul ?_ ((dist_triangle_right _ _ o).trans
        (by linarith [Metric.mem_closedBall.1 (hR he.1.1), Metric.mem_closedBall.1 (hR he.1.2)]))
        dist_nonneg hτ0.le
      rw [Real.dist_eq, stubParam, add_sub_cancel_left]
      rcases he.2.1 with rfl | rfl <;> norm_num [abs_mul, abs_of_nonneg hw.1, abs_of_pos hτ0] <;>
        exact mul_le_of_le_one_left hτ0.le hw.2
    linarith [hmove _ (h.point_mem he.1 hy₁)]
  have hz : ∀ {z : ℝ}, z = 0 ∨ z = 1 → z ∈ ({0, 1} : Finset ℝ) := fun hz => by simpa using hz
  have hfar : ∀ e z, IsStubEnd D U e z → ∀ x ∈ U, homothety o ν x ∈ stub o τ ν w D e z →
      x ∈ Metric.closedBall (point D e z) δ := fun e z he x hx hy => by
    refine Metric.mem_closedBall.2 ((dist_triangle _ (homothety o ν x) _).trans ?_)
    rw [dist_comm x]
    nlinarith [hshort e z he _ hy, hmove x hx]
  refine ⟨fun e z he f hf hne x hx hy => ?_, fun e z he c hc x hx hy => ?_,
    fun e z f z' he hf y hy hy' => ?_⟩
  · exact hball e z (hz he.2.1) he
      (hfar e z he x (h.strictConvex.convex.segment_subset hf.1 hf.2 hx) hy)
      (.inl (.inl (mem_biUnion (show f ∈ {f | InDisc D U f ∧ f ≠ e} from ⟨hf, hne⟩) hx)))
  · exact hball e z (hz he.2.1) he (hfar e z he x (interior_subset
      (convexHull_min (h.corners_mem c hc) h.strictConvex.convex.interior hx)) hy)
      (.inl (.inr (mem_biUnion (show c ∈ {c : Fin D.numCrossings | m ≤ (c : ℕ)} from hc) hx)))
  · by_contra hne
    refine hball e z (hz he.2.1) he (Metric.mem_closedBall.2 ?_ :
      point D f z' ∈ Metric.closedBall (point D e z) δ) (.inr ⟨?_, fun k => hne ?_⟩)
    · refine (dist_triangle _ y _).trans ?_
      rw [dist_comm _ y]
      nlinarith [hshort e z he y hy, hshort f z' hf y hy']
    · rcases hf.2.1 with rfl | rfl
      exacts [.inl ⟨f, (point_zero f).symm⟩, .inr ⟨f, (point_one f).symm⟩]
    · exact h.eq_of_rim he.1 hf.1 he.2.1 hf.2.1 he.2.2 (mem_singleton_iff.1 k).symm

end IsInner

end FloerLinks.InnerMoves

end
