/-
An arc of a family of circles lies on one circle and has two ends.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs between crossings

On a finite family of embedded circles that meet in finitely many points only, a connected piece
off these points and the further marked ones lies on one circle, in one arc of it.  So it has at
most two ends: there are no three germs of it at marked points, of which those at one point are
disjoint.

## Main results

* `FloerTheory.BorderedUniqueness.Stabilised.exists_range_subset`: an arc lies on one circle.
* `FloerTheory.BorderedUniqueness.Stabilised.false_of_three_germs`: no arc has three ends.
-/

open Set Topology
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

/-- An interval has a point of its closure that is not in it on one side. -/
theorem exists_side {J : Set ℝ} (hJ : IsPreconnected J) {u : ℝ} (hu : u ∉ J) :
    (∀ x ∈ J, u < x) ∨ ∀ x ∈ J, x < u := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, hau⟩, b, hb, hub⟩ := h
  exact hu (hJ.ordConnected.out ha hb ⟨hau, hub⟩)

/-- Two intervals inside a third that share a point of their closures outside the third meet. -/
theorem inter_nonempty_of_mem_closure {I J J' : Set ℝ} (hI : IsPreconnected I)
    (hJ : IsPreconnected J) (hJ' : IsPreconnected J') (hJI : J ⊆ I) (hJI' : J' ⊆ I) {u : ℝ}
    (hu : u ∉ I) (h : u ∈ closure J) (h' : u ∈ closure J') : (J ∩ J').Nonempty := by
  obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨u, h⟩
  obtain ⟨b, hb⟩ := closure_nonempty_iff.1 ⟨u, h'⟩
  rcases exists_side hI hu with hs | hs
  · refine ⟨min a b, ?_, ?_⟩
    · obtain ⟨x, hx, hxJ⟩ := mem_closure_iff_nhds.1 h _
        (Iio_mem_nhds (lt_min (hs a (hJI ha)) (hs b (hJI' hb))))
      exact hJ.ordConnected.out hxJ ha ⟨le_of_lt hx, min_le_left _ _⟩
    · obtain ⟨x, hx, hxJ⟩ := mem_closure_iff_nhds.1 h' _
        (Iio_mem_nhds (lt_min (hs a (hJI ha)) (hs b (hJI' hb))))
      exact hJ'.ordConnected.out hxJ hb ⟨le_of_lt hx, min_le_right _ _⟩
  · refine ⟨max a b, ?_, ?_⟩
    · obtain ⟨x, hx, hxJ⟩ := mem_closure_iff_nhds.1 h _
        (Ioi_mem_nhds (max_lt (hs a (hJI ha)) (hs b (hJI' hb))))
      exact hJ.ordConnected.out ha hxJ ⟨le_max_left _ _, le_of_lt hx⟩
    · obtain ⟨x, hx, hxJ⟩ := mem_closure_iff_nhds.1 h' _
        (Ioi_mem_nhds (max_lt (hs a (hJI ha)) (hs b (hJI' hb))))
      exact hJ'.ordConnected.out hb hxJ ⟨le_max_right _ _, le_of_lt hx⟩

/-- An interval has no three points of its closure outside it. -/
theorem exists_eq_of_mem_closure {I : Set ℝ} (hI : IsPreconnected I) {u : Fin 3 → ℝ}
    (hu : ∀ i, u i ∈ closure I \ I) : ∃ i j, i ≠ j ∧ u i = u j := by
  by_contra hne
  push Not at hne
  have key : ∀ i j k, u i < u j → u j < u k → False := fun i j k hij hjk => by
    obtain ⟨x, hx, hxI⟩ := mem_closure_iff_nhds.1 (hu i).1 _ (Iio_mem_nhds hij)
    obtain ⟨y, hy, hyI⟩ := mem_closure_iff_nhds.1 (hu k).1 _ (Ioi_mem_nhds hjk)
    exact (hu j).2 (hI.ordConnected.out hxI hyI ⟨le_of_lt hx, le_of_lt hy⟩)
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h01 | h01 <;>
    rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h12 <;>
    rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h02
  all_goals first
    | exact key 0 1 2 h01 h12
    | exact key 0 2 1 h02 h12
    | exact key 1 0 2 h01 h02
    | exact key 1 2 0 h12 h02
    | exact key 2 0 1 h02 h01
    | exact key 2 1 0 h12 h01

/-- The position on the circle away from the point `q`, as a number in `(-π, π)`. -/
def cutAngle (q z : Circle) : ℝ :=
  Complex.arg (-((z : ℂ) / q))

/-- The point at a position. -/
def cutPoint (q : Circle) (u : ℝ) : Circle :=
  q * Circle.exp (u + π)

theorem cutPoint_cutAngle (q z : Circle) : cutPoint q (cutAngle q z) = z := by
  refine Circle.ext ?_
  have hn : ‖(-((z : ℂ) / q))‖ = 1 := by
    rw [norm_neg, norm_div, Circle.norm_coe, Circle.norm_coe, div_one]
  have h := Complex.norm_mul_exp_arg_mul_I (-((z : ℂ) / q))
  rw [hn, Complex.ofReal_one, one_mul] at h
  rw [cutPoint, cutAngle, Circle.coe_mul, Circle.coe_exp, Complex.ofReal_add, add_mul,
    Complex.exp_add, h, Complex.exp_pi_mul_I]
  field_simp [q.coe_ne_zero]

/-- The position is continuous away from the point. -/
theorem continuousOn_cutAngle (q : Circle) : ContinuousOn (cutAngle q) {q}ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hs : -((z : ℂ) / q) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hz ?_, by simp⟩
    rw [mem_singleton_iff, ← cutPoint_cutAngle q z, cutAngle, h, cutPoint]
    rw [show π + π = 2 * π by ring, Circle.exp_two_pi, mul_one]
  exact ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg hs) (by fun_prop)

theorem cutAngle_mem (q z : Circle) : cutAngle q z ∈ Icc (-π) π :=
  ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **An arc lies on one circle.**  A connected set on the circles off points that contain their
meeting points lies on one of them. -/
theorem exists_range_subset {κ : Type*} [Finite κ] {γ : κ → Circle → M}
    (hγ : ∀ k, IsEmbedding (γ k)) {F : Set M}
    (hF : Pairwise fun k k' => range (γ k) ∩ range (γ k') ⊆ F) {C : Set M} (hC : IsPreconnected C)
    (hCK : C ⊆ (⋃ k, range (γ k)) \ F) (hne : C.Nonempty) : ∃ k, C ⊆ range (γ k) := by
  obtain ⟨a, haC⟩ := hne
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hCK haC).1
  refine ⟨k₀, fun y hy => by_contra fun hy' => ?_⟩
  have hclosed : ∀ k, IsClosed (range (γ k)) := fun k =>
    (isCompact_range (hγ k).continuous).isClosed
  have hB : IsClosed (⋃ k : {k // k ≠ k₀}, range (γ k)) :=
    isClosed_iUnion_of_finite fun k => hclosed k
  have hcover : ∀ z ∈ C, z ∈ range (γ k₀) ∨ z ∈ ⋃ k : {k // k ≠ k₀}, range (γ k) := fun z hz => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCK hz).1
    by_cases e : k = k₀
    · exact Or.inl (e ▸ hk)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩)
  obtain ⟨z, hzC, hz1, hz2⟩ := isPreconnected_closed_iff.1 hC _ _ (hclosed k₀) hB
    hcover ⟨a, haC, hk₀⟩ ⟨y, hy, (hcover y hy).resolve_left hy'⟩
  obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 hz2
  exact (hCK hzC).2 (hF (Ne.symm hk) ⟨hz1, hzk⟩)

/-- **No arc has three ends.**  A connected set on the circles off the finitely many marked
points, which contain the meeting points of the circles, contains no three connected germs at
marked points of which any two at one point are disjoint. -/
theorem false_of_three_germs {κ : Type*} [Finite κ] {γ : κ → Circle → M}
    (hγ : ∀ k, IsEmbedding (γ k)) {F : Set M}
    (hF : Pairwise fun k k' => range (γ k) ∩ range (γ k') ⊆ F) {C : Set M} (hC : IsPreconnected C)
    (hCK : C ⊆ (⋃ k, range (γ k)) \ F) {G : Fin 3 → Set M} {x : Fin 3 → M}
    (hG : ∀ i, IsPreconnected (G i) ∧ G i ⊆ C ∧ x i ∈ closure (G i) ∧ x i ∈ F)
    (hsep : ∀ i j, i ≠ j → x i = x j → Disjoint (G i) (G j)) : False := by
  classical
  obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨x 0, (hG 0).2.2.1⟩
  obtain ⟨k₀, hone⟩ := exists_range_subset hγ hF hC hCK ⟨a, (hG 0).2.1 ha⟩
  have hclosed : ∀ k, IsClosed (range (γ k)) := fun k =>
    (isCompact_range (hγ k).continuous).isClosed
  have hx : ∀ i, x i ∈ range (γ k₀) := fun i =>
    closure_minimal ((hG i).2.1.trans hone) (hclosed k₀) (hG i).2.2.1
  choose t ht using hx
  set q := t 0 with hq
  -- positions on the circle cut at the first end
  set D := γ k₀ ⁻¹' C
  have hpre : ∀ s ⊆ C, IsPreconnected s → IsPreconnected (γ k₀ ⁻¹' s) := fun s hs hsc => by
    rw [← (hγ k₀).isInducing.isPreconnected_image, image_preimage_eq_of_subset (hs.trans hone)]
    exact hsc
  have hqD : ∀ z ∈ D, z ≠ q := fun z hz e => (hCK hz).2 (e ▸ (ht 0).symm ▸ (hG 0).2.2.2)
  have hcont : ContinuousOn (cutAngle q) D :=
    (continuousOn_cutAngle q).mono fun z hz => hqD z hz
  set J : Fin 3 → Set ℝ := fun i => cutAngle q '' (γ k₀ ⁻¹' G i) with hJdef
  have hJI : ∀ i, J i ⊆ cutAngle q '' D := fun i => image_mono (preimage_mono (hG i).2.1)
  have hJc : ∀ i, IsPreconnected (J i) := fun i =>
    (hpre _ (hG i).2.1 (hG i).1).image _ (hcont.mono (preimage_mono (hG i).2.1))
  have hIc : IsPreconnected (cutAngle q '' D) := (hpre C subset_rfl hC).image _ hcont
  -- a position of each end
  have hend : ∀ i, ∃ u, u ∈ closure (J i) ∧ γ k₀ (cutPoint q u) = x i := by
    intro i
    have hsub : J i ⊆ Icc (-π) π := by
      rintro _ ⟨z, -, rfl⟩
      exact cutAngle_mem q z
    have hcomp : IsCompact (closure (J i)) :=
      isCompact_Icc.closure_of_subset hsub
    have hcl : IsClosed (cutPoint q '' closure (J i)) :=
      (hcomp.image (by unfold cutPoint; fun_prop)).isClosed
    have hmem : t i ∈ closure (γ k₀ ⁻¹' G i) := by
      rw [(hγ k₀).isInducing.closure_eq_preimage_closure_image, mem_preimage,
        image_preimage_eq_of_subset ((hG i).2.1.trans hone), ht]
      exact (hG i).2.2.1
    obtain ⟨u, hu, he⟩ := closure_minimal (t := cutPoint q '' closure (J i))
      (fun z hz => ⟨cutAngle q z, subset_closure (mem_image_of_mem _ hz), cutPoint_cutAngle q z⟩)
      hcl hmem
    exact ⟨u, hu, by rw [he, ht]⟩
  choose u hu hux using hend
  have hout : ∀ i, u i ∉ cutAngle q '' D := by
    rintro i ⟨z, hz, hzu⟩
    have := hux i
    rw [← hzu, cutPoint_cutAngle] at this
    exact (hCK hz).2 (this ▸ (hG i).2.2.2)
  obtain ⟨i, j, hij, huij⟩ := exists_eq_of_mem_closure hIc
    fun i => ⟨closure_mono (hJI i) (hu i), hout i⟩
  obtain ⟨v, ⟨z, hz, hzv⟩, z', hz', hzv'⟩ := inter_nonempty_of_mem_closure hIc (hJc i) (hJc j)
    (hJI i) (hJI j) (hout i) (hu i) (huij ▸ hu j)
  have hzz : z = z' := by
    rw [← cutPoint_cutAngle q z, hzv, ← hzv', cutPoint_cutAngle]
  exact disjoint_left.1 (hsep i j hij (by rw [← hux i, ← hux j, huij])) hz (hzz ▸ hz')

end FloerTheory.BorderedUniqueness.Stabilised

end
