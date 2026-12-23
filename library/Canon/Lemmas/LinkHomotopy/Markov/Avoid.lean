/-
Polygons in space that avoid finitely many segments.
-/
import Canon.Lemmas.LinkHomotopy.Config
import Canon.Lemmas.LinkHomotopy.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# General position with respect to finitely many segments

In a space of dimension at least three a point can be chosen near any other so that the segments
to finitely many given points miss finitely many given segments.  So every path in an open subset
of the cylinder is homotopic inside it to a polygon that misses given segments.

## Main definitions and results

* `LinkHomotopy.segmentUnion`: the union of finitely many segments.
* `LinkHomotopy.exists_segment_disjoint`: the choice of a point.
* `LinkHomotopy.exists_poly_disjoint`: the polygon.
-/

open Set Module
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of finitely many segments. -/
def segmentUnion (S : List (E × E)) : Set E :=
  ⋃ e ∈ {e | e ∈ S}, segment ℝ e.1 e.2

/-- A point of a union of segments. -/
theorem mem_segmentUnion {S : List (E × E)} {z : E} :
    z ∈ segmentUnion S ↔ ∃ e ∈ S, z ∈ segment ℝ e.1 e.2 := by
  simp [segmentUnion]

variable [FiniteDimensional ℝ E]

/-- Finitely many translates of proper subspaces miss some point of every nonempty open set. -/
theorem exists_notMem_translates {ι : Type*} [Finite ι] (x : ι → E) (V : ι → Submodule ℝ E)
    (hV : ∀ i, V i ≠ ⊤) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i, y - x i ∉ V i := by
  have ho : ∀ i, IsOpen {y | y - x i ∉ V i} := fun i =>
    (Submodule.closed_of_finiteDimensional (V i)).isOpen_compl.preimage (by fun_prop)
  have hd : ∀ i, Dense {y | y - x i ∉ V i} := fun i => by
    have h : Dense ((V i : Set E))ᶜ := by
      rw [← interior_eq_empty_iff_dense_compl]
      by_contra h
      exact hV i ((V i).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 h))
    exact h.preimage ((Homeomorph.addRight (-x i)).isOpenMap) |>.mono fun y hy => by
      simpa [sub_eq_add_neg] using hy
  obtain ⟨y, hy, hy'⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open hU hne
  exact ⟨y, hy', fun i => mem_iInter.1 hy i⟩

omit [FiniteDimensional ℝ E] in
/-- The points of a segment differ from an end by multiples of its direction. -/
theorem sub_mem_span_of_mem_segment {c d z : E} (h : z ∈ segment ℝ c d) :
    z - c ∈ Submodule.span ℝ {d - c} := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, -, rfl⟩ := h
  simpa using Submodule.smul_mem _ θ (Submodule.mem_span_singleton_self (d - c))

/-- Near every point there is one off finitely many segments. -/
theorem exists_notMem_segmentUnion (hE : 2 ≤ finrank ℝ E) (S : List (E × E)) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ y ∈ U, y ∉ segmentUnion S := by
  have : Finite {e // e ∈ S} := S.finite_toSet.to_subtype
  obtain ⟨y, hy, hy'⟩ := exists_notMem_translates (fun e : {e // e ∈ S} => e.1.1)
    (fun e => Submodule.span ℝ {e.1.2 - e.1.1})
    (fun e h => by
      have := finrank_span_le_card (R := ℝ) ({e.1.2 - e.1.1} : Set E)
      rw [h, finrank_top] at this
      simp at this
      omega) hU hne
  refine ⟨y, hy, fun h => ?_⟩
  obtain ⟨e, he, h⟩ := mem_segmentUnion.1 h
  exact hy' ⟨e, he⟩ (sub_mem_span_of_mem_segment h)

/-- Near every point there is one whose segments to given points off finitely many segments miss
these segments. -/
theorem exists_segment_disjoint (hE : 3 ≤ finrank ℝ E) (S : List (E × E)) (X : List E)
    (hX : ∀ x ∈ X, x ∉ segmentUnion S) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, y ∉ segmentUnion S ∧ ∀ x ∈ X, Disjoint (segment ℝ x y) (segmentUnion S) := by
  classical
  have : Finite {e // e ∈ S} := S.finite_toSet.to_subtype
  have : Finite {x // x ∈ X} := X.finite_toSet.to_subtype
  obtain ⟨y, hy, hy'⟩ := exists_notMem_translates
    (fun z : {x // x ∈ X} × {e // e ∈ S} ⊕ {e // e ∈ S} =>
      z.elim (fun z => z.1.1) fun e => e.1.1)
    (fun z => z.elim (fun z => Submodule.span ℝ {z.2.1.1 - z.1.1, z.2.1.2 - z.1.1})
      fun e => Submodule.span ℝ {e.1.2 - e.1.1})
    (fun z h => by
      have hfin : finrank ℝ (⊤ : Submodule ℝ E) ≤ 2 := by
        rw [← h]
        rcases z with z | e
        · refine (finrank_span_le_card _).trans ?_
          simp only [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_le_two
        · refine (finrank_span_le_card _).trans ?_
          simp
      rw [finrank_top] at hfin
      omega) hU hne
  refine ⟨y, hy, fun h => ?_, fun x hx => Set.disjoint_left.2 fun z hz hzS => ?_⟩
  · obtain ⟨e, he, h⟩ := mem_segmentUnion.1 h
    exact hy' (Sum.inr ⟨e, he⟩) (sub_mem_span_of_mem_segment h)
  · obtain ⟨e, he, hze⟩ := mem_segmentUnion.1 hzS
    rw [segment_eq_image'] at hz
    obtain ⟨s, -, rfl⟩ := hz
    have hs : s ≠ 0 := fun h => hX x hx (by simpa [h] using hzS)
    apply hy' (Sum.inl (⟨x, hx⟩, ⟨e, he⟩))
    show y - x ∈ Submodule.span ℝ {e.1 - x, e.2 - x}
    rw [segment_eq_image] at hze
    obtain ⟨θ, -, hθ⟩ := hze
    have h1 : y - x = s⁻¹ • ((1 - θ) • (e.1 - x) + θ • (e.2 - x)) := by
      have h2 : (1 - θ) • (e.1 - x) + θ • (e.2 - x) = (1 - θ) • e.1 + θ • e.2 - x := by module
      simp only at hθ
      rw [eq_inv_smul_iff₀ hs, h2, hθ, add_sub_cancel_left]
    rw [h1]
    exact Submodule.smul_mem _ _ (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

omit [FiniteDimensional ℝ E] in
/-- A polygon is covered by finitely many segments. -/
theorem exists_segments_poly : ∀ (a : E) (l : List E) (b : E),
    ∃ S : List (E × E), range (poly a l b) ⊆ segmentUnion S
  | a, [], b => ⟨[(a, b)], by
      rintro _ ⟨t, rfl⟩
      exact mem_segmentUnion.2 ⟨(a, b), by simp, segment_path_mem subset_rfl t⟩⟩
  | a, v :: l, b => by
    obtain ⟨S, hS⟩ := exists_segments_poly v l b
    refine ⟨(a, v) :: S, ?_⟩
    rw [show poly a (v :: l) b = (Path.segment a v).trans (poly v l b) from rfl, Path.trans_range,
      Path.range_segment]
    refine union_subset (fun z hz => mem_segmentUnion.2 ⟨(a, v), by simp, hz⟩) fun z hz => ?_
    obtain ⟨e, he, hz⟩ := mem_segmentUnion.1 (hS hz)
    exact mem_segmentUnion.2 ⟨e, List.mem_cons_of_mem _ he, hz⟩

open DiscStringLink (cylinder)

/-- A path in an open set and the cylinder, with end points off finitely many segments, is
homotopic there to a polygon with inner vertices that misses the segments. -/
theorem exists_poly_disjoint {U : Set (ℂ × ℝ)} (hU : IsOpen U) {a b : ℂ × ℝ} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ cylinder ∩ U) (S : List ((ℂ × ℝ) × (ℂ × ℝ)))
    (ha : a ∉ segmentUnion S) (hb : b ∉ segmentUnion S) :
    ∃ l : List (ℂ × ℝ), l ≠ [] ∧ (∀ v ∈ l, v ∈ innerCylinder) ∧
      γ.HomotopicIn (cylinder ∩ U) (poly a l b) ∧ ∀ t, poly a l b t ∉ segmentUnion S := by
  have hE : 3 ≤ finrank ℝ (ℂ × ℝ) := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ t, Metric.ball (γ t) (3 * η) ⊆ U := by
    obtain ⟨δ, hδ, h⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hU
      (range_subset_iff.2 fun t => (hγ t).2)
    exact ⟨δ / 3, by linarith, fun t =>
      (Metric.ball_subset_thickening (mem_range_self t) _).trans
        ((Metric.thickening_mono (by linarith) _).trans h)⟩
  obtain ⟨ω, hω, hωd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) η hη
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ω)
  set M := M₀ + 1 with hMdef
  have hM : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / (M + 1) → dist (γ s) (γ t) < η := fun s t h =>
    hωd (lt_of_le_of_lt h (by
      rw [div_lt_iff₀ (by positivity)]
      have h' : 1 / ω * ω < M₀ * ω := mul_lt_mul_of_pos_right hM₀ hω
      rw [div_mul_cancel₀ _ hω.ne'] at h'
      push_cast [hMdef]
      nlinarith))
  -- vertices in general position, one after another
  have hstep : ∀ (k : ℕ) (x : {x : ℂ × ℝ // x ∉ segmentUnion S}),
      ∃ y : {x : ℂ × ℝ // x ∉ segmentUnion S},
      (y : ℂ × ℝ) ∈ innerCylinder ∧ dist (y : ℂ × ℝ) (γ (sampleTime M k)) < η ∧
      Disjoint (segment ℝ (x : ℂ × ℝ) y) (segmentUnion S) ∧
      Disjoint (segment ℝ (y : ℂ × ℝ) b) (segmentUnion S) := fun k x => by
    obtain ⟨y, hy, hyS, hy'⟩ := exists_segment_disjoint hE S [x.1, b] (by simp [x.2, hb])
      (Metric.isOpen_ball.inter isOpen_innerCylinder)
      (nonempty_ball_inter_inner (hγ (sampleTime M k)).1 hη)
    exact ⟨⟨y, hyS⟩, hy.2, hy.1, hy' _ (by simp), segment_symm ℝ b y ▸ hy' _ (by simp)⟩
  choose next hnI hnd hns hnb using hstep
  let w : ℕ → {x : ℂ × ℝ // x ∉ segmentUnion S} :=
    fun k => Nat.rec ⟨a, ha⟩ (fun k x => next (k + 1) x) k
  let v : ℕ → ℂ × ℝ := fun k => (w k).1
  have hedges : ∀ m k, Edges (fun x y => segment ℝ x y ⊆ (segmentUnion S)ᶜ) (v k)
      (sampleList v (k + 1) (m + 1)) b := by
    intro m
    induction m with
    | zero => exact fun k => ⟨(hns (k + 1) (w k)).subset_compl_right, (hnb _ _).subset_compl_right⟩
    | succ m ih => exact fun k => ⟨(hns (k + 1) (w k)).subset_compl_right, ih (k + 1)⟩
  refine ⟨sampleList v 1 M, ?_, fun u hu => ?_, ?_, fun t => ?_⟩
  · rw [hMdef, sampleList]
    exact List.cons_ne_nil _ _
  · obtain ⟨l, h1, -, rfl⟩ := mem_sampleList.1 hu
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    exact hnI _ _
  · refine homotopicIn_poly (S := cylinder ∩ U) convex_cylinder γ (η := η)
      (fun t x hx => ⟨hx.2, hball t hx.1⟩) (fun t => (hγ t).1) hM v fun k h1 _ => ?_
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨innerCylinder_subset (hnI _ _), hnd _ _⟩
  · exact poly_mem (hedges M₀ 0) t

end LinkHomotopy

end
