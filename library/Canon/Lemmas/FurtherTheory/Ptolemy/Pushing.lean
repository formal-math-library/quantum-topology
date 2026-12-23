/-
The corners of the tetrahedra of a glued space pushed onto their truncation triangles.
-/
import Canon.Ptolemy.Corners
import Mathlib.Topology.UnitInterval

/-!
# Pushing the corners onto the truncation triangles

In each tetrahedron a point with a coordinate above `2/3` is pushed along the ray from that corner
to the triangle where the coordinate is `2/3`.  This is compatible with every gluing, so it gives
a continuous motion of the complement of the vertices of a glued space.

## Main definitions

* `FurtherTheory.push`: the coordinates of the pushed point.
* `FurtherTheory.pushCorners`: the motion of the complement of the vertices.
-/

noncomputable section

open Set Topology TetrahedralGluing
open scoped unitInterval

universe v

namespace FurtherTheory

variable {τ : Type v}

/-- A point of one of the tetrahedra that is not a corner. -/
abbrev OffCorners (τ : Type v) : Type v :=
  {z : Σ _ : τ, stdSimplex ℝ (Fin 4) // ∀ i, (z.2 : Fin 4 → ℝ) i ≠ 1}

lemma coord_lt_one (z : OffCorners τ) (i : Fin 4) : z.1.2.1 i < 1 :=
  lt_of_le_of_ne ((Finset.single_le_sum (fun j _ => z.1.2.2.1 j) (Finset.mem_univ i)).trans_eq
    z.1.2.2.2) (z.2 i)

/-- How far a coordinate exceeds the truncation. -/
def excess (a : ℝ) : ℝ :=
  max 0 (a - 2 / 3)

/-- The coordinates of the point to which a point is pushed. -/
def push (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  x i - excess (x i) + ∑ k, if k = i then 0 else excess (x k) * (x i / (1 - x k))

lemma excess_of_le {a : ℝ} (ha : a ≤ 2 / 3) : excess a = 0 :=
  max_eq_left (by linarith)

/-- A point all of whose coordinates are at most `2/3` is not moved. -/
lemma push_eq_self {x : Fin 4 → ℝ} (hx : ∀ k, x k ≤ 2 / 3) : push x = x := by
  funext i
  simp [push, excess_of_le (hx _)]

/-- A point with a coordinate above `2/3` goes along the ray from that corner to the triangle. -/
lemma push_eq_of_gt (z : OffCorners τ) {k : Fin 4} (hk : 2 / 3 < z.1.2.1 k) (i : Fin 4) :
    push z.1.2.1 i = if i = k then 2 / 3 else z.1.2.1 i / (3 * (1 - z.1.2.1 k)) := by
  have h1 := coord_lt_one z k
  have hle : ∀ j, j ≠ k → excess (z.1.2.1 j) = 0 := fun j hj => excess_of_le <| by
    have h2 : ∑ l ∈ ({j, k} : Finset (Fin 4)), z.1.2.1 l ≤ ∑ l, z.1.2.1 l :=
      Finset.sum_le_univ_sum_of_nonneg z.1.2.2.1
    rw [Finset.sum_pair hj, show ∑ l, z.1.2.1 l = 1 from z.1.2.2.2] at h2
    linarith
  have hex : excess (z.1.2.1 k) = z.1.2.1 k - 2 / 3 := max_eq_right (by linarith)
  unfold push
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hle j hj, zero_mul, ite_self])
    (fun h => absurd (Finset.mem_univ k) h)]
  rcases eq_or_ne i k with rfl | hik
  · simp [hex]
  · rw [if_neg hik.symm, if_neg hik, hle i hik, hex]
    have : 1 - z.1.2.1 k ≠ 0 := by linarith
    field_simp
    ring

/-- The pushed point is a point of the truncated tetrahedron. -/
lemma push_mem (z : OffCorners τ) :
    push z.1.2.1 ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, push z.1.2.1 i ≤ 2 / 3 := by
  by_cases h : ∀ k, z.1.2.1 k ≤ 2 / 3
  · rw [push_eq_self h]; exact ⟨z.1.2.2, h⟩
  obtain ⟨k, hk⟩ := not_forall.1 h
  have hk := not_le.1 hk
  have h1 := coord_lt_one z k
  have h0 : ∀ i, 0 ≤ z.1.2.1 i := z.1.2.2.1
  have hd : 0 < 3 * (1 - z.1.2.1 k) := by linarith
  have hs : ∑ i ∈ Finset.univ.erase k, z.1.2.1 i = 1 - z.1.2.1 k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), show ∑ i, z.1.2.1 i = 1 from z.1.2.2.2]
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩ <;> simp only [push_eq_of_gt z hk]
  · split_ifs
    · norm_num
    · exact div_nonneg (h0 i) hd.le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, Finset.sum_congr rfl
      fun i hi => if_neg (Finset.ne_of_mem_erase hi), ← Finset.sum_div, hs]
    have : 1 - z.1.2.1 k ≠ 0 := by linarith
    field_simp
    ring
  · split_ifs with hi
    · exact le_rfl
    · rw [div_le_iff₀ hd]
      nlinarith [Finset.single_le_sum (fun j _ => h0 j)
        (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), hs]

/-- Pushing commutes with permutations of the coordinates. -/
lemma push_comp (e : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (i : Fin 4) :
    push (x ∘ e) i = push x (e i) := by
  unfold push
  rw [← Equiv.sum_comp e fun k => if k = e i then 0 else excess (x k) * (x (e i) / (1 - x k))]
  simp [e.injective.eq_iff]

/-- A pushed point on a face stays on it. -/
lemma push_eq_zero {x : Fin 4 → ℝ} {i : Fin 4} (hi : x i = 0) : push x i = 0 := by
  simp [push, hi, excess_of_le (show (0 : ℝ) ≤ 2 / 3 by norm_num)]

/-- Pushing is continuous off the vertices. -/
lemma continuous_push (i : Fin 4) : Continuous fun z : OffCorners τ => push z.1.2.1 i := by
  have hc : ∀ j, Continuous fun z : OffCorners τ => z.1.2.1 j := fun j => by
    refine (continuous_apply j).comp (continuous_subtype_val.comp ?_)
    exact (continuous_sigma fun _ => continuous_id).comp continuous_subtype_val
  have he : ∀ j, Continuous fun z : OffCorners τ => excess (z.1.2.1 j) := fun j =>
    continuous_const.max ((hc j).sub continuous_const)
  refine ((hc i).sub (he i)).add (continuous_finsetSum _ fun k _ => ?_)
  rcases eq_or_ne k i with rfl | hki
  · simpa using continuous_const
  · simp only [if_neg hki]
    exact (he k).mul ((hc i).div (continuous_const.sub (hc k))
      fun z => (sub_pos.2 (coord_lt_one z k)).ne')

/-- A point moved towards its push. -/
def pushPoint (x : stdSimplex ℝ (Fin 4)) (s : I) : stdSimplex ℝ (Fin 4) :=
  open scoped Classical in
  if hx : ∀ i, x.1 i ≠ 1 then
    ⟨fun i => (1 - (s : ℝ)) * x.1 i + (s : ℝ) * push x.1 i,
      convex_stdSimplex ℝ (Fin 4) x.2 (push_mem (τ := Unit) ⟨⟨(), x⟩, hx⟩).1
        (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  else x

lemma pushPoint_apply {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, x.1 i ≠ 1) (s : I) (i : Fin 4) :
    (pushPoint x s).1 i = (1 - (s : ℝ)) * x.1 i + (s : ℝ) * push x.1 i := by
  rw [pushPoint, dif_pos hx]

lemma pushPoint_ne_one {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, x.1 i ≠ 1) (s : I) (i : Fin 4) :
    (pushPoint x s).1 i ≠ 1 := by
  rw [pushPoint_apply hx]
  refine ne_of_lt ?_
  have h1 := coord_lt_one (⟨⟨(), x⟩, hx⟩ : OffCorners Unit) i
  have h2 := (push_mem (⟨⟨(), x⟩, hx⟩ : OffCorners Unit)).2 i
  have h3 := s.2.2
  rcases s.2.1.eq_or_lt with hs | hs
  · rw [← hs]; linarith
  · nlinarith

variable (g : TetrahedralGluing τ)

lemma mem_idealVertices_of_eq_one {t : τ} {x : stdSimplex ℝ (Fin 4)} {i : Fin 4} (hi : x.1 i = 1) :
    Quot.mk g.Glued ⟨t, x⟩ ∈ g.idealVertices := by
  refine ⟨(t, i), congrArg (Quot.mk _) (congrArg (Sigma.mk t) (Subtype.ext (funext fun j => ?_)))⟩
  rcases eq_or_ne j i with rfl | hne
  · simp [hi]
  · have h2 := x.2.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi] at h2
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => x.2.1 k).1 (by linarith) j
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
    simp [hne, h0]

lemma ne_one_of_mem_compl {z : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued z ∈ g.idealVerticesᶜ) (i : Fin 4) : (z.2 : Fin 4 → ℝ) i ≠ 1 :=
  fun hi => h (mem_idealVertices_of_eq_one g hi)

/-- The motion of the whole glued space, the vertices staying. -/
def pushSpace (p : g.space) (s : I) : g.space :=
  Quot.map (fun z => (⟨z.1, pushPoint z.2 s⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))
    (fun x y ⟨a, ha, ht, hc⟩ => by
      have hiff : (∀ i, x.2.1 i ≠ 1) ↔ ∀ i, y.2.1 i ≠ 1 :=
        (forall_congr' fun i => by rw [show x.2.1 i = y.2.1 _ from (hc i).symm]).trans
          (Equiv.forall_congr_right (q := fun i => y.2.1 i ≠ 1) (g.vertexMap (x.1, a)))
      by_cases hx : ∀ i, x.2.1 i ≠ 1
      · refine ⟨a, ?_, ht, fun c => ?_⟩
        · show (pushPoint x.2 s).1 a = 0
          rw [pushPoint_apply hx, show x.2.1 a = 0 from ha, push_eq_zero (x := x.2.1) ha]
          ring
        · show (pushPoint y.2 s).1 (g.vertexMap (x.1, a) c) = (pushPoint x.2 s).1 c
          rw [pushPoint_apply hx, pushPoint_apply (hiff.1 hx), ← push_comp,
            show (y.2.1 ∘ g.vertexMap (x.1, a)) = x.2.1 from funext hc,
            show y.2.1 (g.vertexMap (x.1, a) c) = x.2.1 c from hc c]
      · refine ⟨a, ?_, ht, fun c => ?_⟩
        · simpa [pushPoint, dif_neg hx] using ha
        · simpa [pushPoint, dif_neg hx, dif_neg (hiff.not.1 hx)] using hc c) p

lemma pushSpace_notMem (p : ↥(g.idealVerticesᶜ)) (s : I) : pushSpace g p.1 s ∉ g.idealVertices := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨z, rfl⟩ := Quot.exists_rep p
  exact not_mem_idealVertices g (pushPoint_ne_one (ne_one_of_mem_compl g hp) s)

/-- The corners pushed onto the truncation triangles: a motion of the complement of the vertices
from the identity to a map into the truncated tetrahedra. -/
def pushCorners : C(↥(g.idealVerticesᶜ) × I, ↥(g.idealVerticesᶜ)) where
  toFun q := ⟨pushSpace g q.1.1 q.2, pushSpace_notMem g q.1 q.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let P := Quot.mk g.Glued ⁻¹' g.idealVerticesᶜ
    have hq : IsQuotientMap ((g.idealVerticesᶜ).restrictPreimage (Quot.mk g.Glued)) :=
      isQuotientMap_quot_mk.restrictPreimage_isOpen
        (isClosed_of_subset_idealVertices subset_rfl).isOpen_compl
    refine hq.continuous_lift_prod_left ?_
    rw [continuous_iff_continuousAt]
    intro q
    obtain ⟨⟨⟨t, x⟩, hx⟩, s⟩ := q
    have hne : ∀ q : ↥P × I, ∀ i, q.1.1.2.1 i ≠ 1 := fun q => ne_one_of_mem_compl g q.1.2
    have hcoord : ∀ j, Continuous fun q : ↥P × I => q.1.1.2.1 j := fun j =>
      ((continuous_apply j).comp (continuous_subtype_val.comp
        (continuous_sigma fun _ => continuous_id))).comp (continuous_subtype_val.comp continuous_fst)
    let up : ↥P → OffCorners τ := fun z => ⟨z.1, ne_one_of_mem_compl g z.2⟩
    have hup : Continuous up := continuous_subtype_val.subtype_mk _
    have hf : Continuous fun q : ↥P × I => pushPoint q.1.1.2 q.2 := by
      refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun i => ?_)
      simp only [Function.comp_apply, pushPoint_apply (hne _)]
      have hs : Continuous fun q : ↥P × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub hs).mul (hcoord i)).add
        (hs.mul ((continuous_push i).comp (hup.comp continuous_fst)))
    have ho : IsOpen ((fun q : ↥P × I => q.1.1) ⁻¹' range (Sigma.mk t)) :=
      isOpen_range_sigmaMk.preimage (continuous_subtype_val.comp continuous_fst)
    refine ContinuousAt.congr ((continuous_quot_mk.comp
      ((@continuous_sigmaMk τ (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ t).comp hf))).continuousAt
      (Filter.eventually_of_mem (ho.mem_nhds ⟨_, rfl⟩) fun q ⟨y, hy⟩ => ?_)
    exact congrArg (Quot.mk _) (Sigma.ext (congrArg Sigma.fst hy :) HEq.rfl)

end FurtherTheory

end
