/-
A smooth collapse of standard simplices onto themselves that flattens them near their faces.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The collapse of a standard simplex

For `φ r = exp (-1 / (r - 1/8))`, zero for `r ≤ 1/8`, the collapse sends a point with barycentric
coordinates `yᵢ` to the point with coordinates `φ yᵢ / ∑ⱼ φ yⱼ`.  It is smooth, commutes with the
inclusions of faces and sends the points near a face into the face, so a smooth simplex composed
with it is, near each face, the composite of the face with the collapse.

## Main definitions and results

* `Manifold.faceCollapse`, `Manifold.faceCollapseIter`: the collapse and its iterates.
* `Manifold.faceCollapse_eq_map_of_le`: near a face the collapse factors through the face.
* `Manifold.SmoothSimplex.contMDiff_faceCollapseIter`: simplices composed with the collapse extend
  smoothly to the whole affine space.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The barycentric coordinates `(1 - ∑ vⱼ, v₁, …, v_k)` of a point of affine space. -/
def barycentric {k : ℕ} (v : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ j, v j) v

/-- The barycentric coordinates have sum one. -/
theorem sum_barycentric {k : ℕ} (v : Fin k → ℝ) : ∑ i, barycentric v i = 1 := by
  simp [barycentric, Fin.sum_univ_succ]

/-- The barycentric coordinates of the affine coordinates of a point with sum one. -/
theorem barycentric_tail {k : ℕ} {y : Fin (k + 1) → ℝ} (hy : ∑ i, y i = 1) :
    barycentric (Fin.tail y) = y := by
  rw [Fin.sum_univ_succ] at hy
  refine funext fun i => ?_
  induction i using Fin.cases with
  | zero =>
    show 1 - ∑ j : Fin k, y j.succ = y 0
    linarith
  | succ j => rfl

/-- Barycentric coordinates are smooth. -/
theorem contDiff_barycentric (k : ℕ) : ContDiff ℝ ∞ (barycentric (k := k)) :=
  AffineSimplex.contDiff_cons k

/-- The affine simplex is the set of points whose barycentric coordinates are nonnegative. -/
theorem mem_affineSimplex_iff_barycentric {k : ℕ} {v : Fin k → ℝ} :
    v ∈ affineSimplex k ↔ barycentric v ∈ stdSimplex ℝ (Fin (k + 1)) := by
  refine ⟨fun h => (affineSimplex.toStdSimplex ⟨v, h⟩).2, fun h => ⟨fun j => ?_, ?_⟩⟩
  · exact h.1 j.succ
  · have h0 := h.1 0
    simp only [barycentric, Fin.cons_zero] at h0
    linarith

section Face

variable {k : ℕ} (i : Fin (k + 2))

/-- The inclusion of a face keeps the coordinates of the other vertices. -/
theorem map_succAbove_apply (u : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) :
    (stdSimplex.map i.succAbove u).1 (i.succAbove j) = u.1 j := by
  show FunOnFinite.linearMap ℝ ℝ i.succAbove u.1 (i.succAbove j) = u.1 j
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    rw [if_neg fun h => hl (Fin.succAbove_right_injective h)]
  · simp

/-- The inclusion of a face has coordinate zero at the opposite vertex. -/
theorem map_succAbove_apply_self (u : stdSimplex ℝ (Fin (k + 1))) :
    (stdSimplex.map i.succAbove u).1 i = 0 := by
  show FunOnFinite.linearMap ℝ ℝ i.succAbove u.1 i = 0
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  exact Finset.sum_eq_zero fun l _ => if_neg (Fin.succAbove_ne i l)

end Face

/-- The weight of the collapse, positive exactly above `1/8`. -/
def faceWeight (r : ℝ) : ℝ :=
  expNegInvGlue (r - 1 / 8)

/-- The weight is smooth. -/
theorem contDiff_faceWeight : ContDiff ℝ ∞ faceWeight :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The weight vanishes up to `1/8`. -/
theorem faceWeight_of_le {r : ℝ} (h : r ≤ 1 / 8) : faceWeight r = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- A point of which some coordinate exceeds `1/8`. -/
def HasLargeCoord {k : ℕ} (y : Fin (k + 1) → ℝ) : Prop :=
  ∃ i, 1 / 8 < y i

/-- Points with coordinates of sum one in dimension at most three have a large coordinate. -/
theorem hasLargeCoord_of_sum {k : ℕ} (hk : k ≤ 3) {y : Fin (k + 1) → ℝ} (hy : ∑ i, y i = 1) :
    HasLargeCoord y := by
  by_contra h
  simp only [HasLargeCoord, not_exists, not_lt] at h
  have h' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  have : ((k : ℝ) + 1) ≤ 4 := by exact_mod_cast Nat.succ_le_succ hk
  push_cast at h'
  nlinarith

/-- Points of simplices of dimension at most three have a large coordinate. -/
theorem hasLargeCoord_stdSimplex {k : ℕ} (hk : k ≤ 3) (u : stdSimplex ℝ (Fin (k + 1))) :
    HasLargeCoord u.1 :=
  hasLargeCoord_of_sum hk u.2.2

/-- The total weight at a point with a large coordinate is positive. -/
theorem sum_faceWeight_pos {k : ℕ} {y : Fin (k + 1) → ℝ} (hy : HasLargeCoord y) :
    0 < ∑ i, faceWeight (y i) := by
  obtain ⟨i, hi⟩ := hy
  exact Finset.sum_pos' (fun j _ => expNegInvGlue.nonneg _)
    ⟨i, Finset.mem_univ i, expNegInvGlue.pos_of_pos (by linarith)⟩

open Classical in
/-- The collapse: the normalised weights of the coordinates, and the first vertex at the points
without a large coordinate. -/
def faceCollapse {k : ℕ} (y : Fin (k + 1) → ℝ) : stdSimplex ℝ (Fin (k + 1)) :=
  if h : HasLargeCoord y then
    ⟨fun i => faceWeight (y i) / ∑ j, faceWeight (y j),
      fun _ => div_nonneg (expNegInvGlue.nonneg _) (sum_faceWeight_pos h).le, by
        rw [← Finset.sum_div, div_self (sum_faceWeight_pos h).ne']⟩
  else stdSimplex.vertex 0

/-- The coordinates of the collapse of a point with a large coordinate. -/
theorem faceCollapse_apply {k : ℕ} {y : Fin (k + 1) → ℝ} (hy : HasLargeCoord y) (i : Fin (k + 1)) :
    (faceCollapse y).1 i = faceWeight (y i) / ∑ j, faceWeight (y j) := by
  rw [faceCollapse, dif_pos hy]

/-- Near the face opposite the vertex `i` the collapse is the collapse of the face. -/
theorem faceCollapse_eq_map_of_le {k : ℕ} {y : Fin (k + 2) → ℝ} (hy : HasLargeCoord y)
    {i : Fin (k + 2)} (hi : y i ≤ 1 / 8) :
    faceCollapse y = stdSimplex.map i.succAbove (faceCollapse (y ∘ i.succAbove)) := by
  have hy' : HasLargeCoord (y ∘ i.succAbove) := by
    obtain ⟨l, hl⟩ := hy
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun h => by
      rw [h] at hl
      linarith
    exact ⟨l', hl⟩
  refine Subtype.ext (funext fun l => ?_)
  rw [faceCollapse_apply hy]
  obtain rfl | hl := eq_or_ne l i
  · rw [map_succAbove_apply_self, faceWeight_of_le hi, zero_div]
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [map_succAbove_apply, faceCollapse_apply hy', Fin.sum_univ_succAbove _ i,
      faceWeight_of_le hi, zero_add]
    rfl

/-- The collapse commutes with the inclusions of faces. -/
theorem faceCollapse_map_succAbove {k : ℕ} (hk : k ≤ 2) (i : Fin (k + 2))
    (u : stdSimplex ℝ (Fin (k + 1))) :
    faceCollapse (stdSimplex.map i.succAbove u).1 =
      stdSimplex.map i.succAbove (faceCollapse u.1) := by
  rw [faceCollapse_eq_map_of_le (hasLargeCoord_stdSimplex (Nat.succ_le_succ hk) _)
    (show (stdSimplex.map i.succAbove u).1 i ≤ 1 / 8 by
      rw [map_succAbove_apply_self]; norm_num)]
  exact congrArg (fun z => stdSimplex.map i.succAbove (faceCollapse z))
    (funext fun j => map_succAbove_apply i u j)

/-- The iterates of the collapse: `faceCollapseIter n` collapses `n + 1` times. -/
def faceCollapseIter {k : ℕ} : ℕ → (Fin (k + 1) → ℝ) → stdSimplex ℝ (Fin (k + 1))
  | 0, y => faceCollapse y
  | n + 1, y => faceCollapseIter n (faceCollapse y).1

/-- The iterates of the collapse commute with the inclusions of faces. -/
theorem faceCollapseIter_map_succAbove {k : ℕ} (hk : k ≤ 2) (i : Fin (k + 2)) :
    ∀ (n : ℕ) (u : stdSimplex ℝ (Fin (k + 1))),
      faceCollapseIter n (stdSimplex.map i.succAbove u).1 =
        stdSimplex.map i.succAbove (faceCollapseIter n u.1)
  | 0, u => faceCollapse_map_succAbove hk i u
  | n + 1, u => by
    show faceCollapseIter n (faceCollapse _).1 = _
    rw [faceCollapse_map_succAbove hk i u, faceCollapseIter_map_succAbove hk i n]
    rfl

/-- Near a face an iterate of the collapse factors through the face. -/
theorem faceCollapseIter_eq_map_of_le {k : ℕ} (hk : k ≤ 2) {y : Fin (k + 2) → ℝ}
    (hy : HasLargeCoord y) {i : Fin (k + 2)} (hi : y i ≤ 1 / 8) (n : ℕ) :
    faceCollapseIter (n + 1) y =
      stdSimplex.map i.succAbove (faceCollapseIter n (faceCollapse (y ∘ i.succAbove)).1) := by
  show faceCollapseIter n (faceCollapse y).1 = _
  rw [faceCollapse_eq_map_of_le hy hi, faceCollapseIter_map_succAbove hk i n]

/-- The collapse is smooth at the points with a large coordinate. -/
theorem contDiffAt_faceCollapse {k : ℕ} {y : Fin (k + 1) → ℝ} (hy : HasLargeCoord y) :
    ContDiffAt ℝ ∞ (fun z => (faceCollapse z).1) y := by
  have hw : ∀ i : Fin (k + 1), ContDiff ℝ ∞ fun z : Fin (k + 1) → ℝ => faceWeight (z i) :=
    fun i => contDiff_faceWeight.comp (contDiff_apply ℝ ℝ i)
  refine (contDiffAt_pi.2 fun i => ((hw i).contDiffAt.div
    (ContDiff.sum fun j _ => hw j).contDiffAt (sum_faceWeight_pos hy).ne')).congr_of_eventuallyEq
    ?_
  obtain ⟨i, hi⟩ := hy
  filter_upwards [(isOpen_lt continuous_const (continuous_apply i)).mem_nhds hi] with z hz
  exact funext fun l => faceCollapse_apply ⟨i, hz⟩ l

/-- The iterates of the collapse are smooth at the points with a large coordinate. -/
theorem contDiffAt_faceCollapseIter {k : ℕ} (hk : k ≤ 3) :
    ∀ (n : ℕ) {y : Fin (k + 1) → ℝ}, HasLargeCoord y →
      ContDiffAt ℝ ∞ (fun z => (faceCollapseIter n z).1) y
  | 0, _, hy => contDiffAt_faceCollapse hy
  | n + 1, y, hy =>
    ContDiffAt.comp (f := fun z => (faceCollapse z).1) (g := fun z => (faceCollapseIter n z).1) y
      (contDiffAt_faceCollapseIter hk n (hasLargeCoord_stdSimplex hk (faceCollapse y)))
      (contDiffAt_faceCollapse hy)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A simplex composed with an iterate of the collapse is smooth on all of affine space. -/
theorem SmoothSimplex.contMDiff_faceCollapseIter {k : ℕ} (σ : SmoothSimplex I M k) (hk : k ≤ 3)
    (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ fun v => σ.1 (faceCollapseIter n (barycentric v)) := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  have h : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞
      fun v => g (faceCollapseIter n (barycentric v)).1 := fun v =>
    ((hg.contMDiffAt (hU.mem_nhds (hsub (faceCollapseIter n (barycentric v)).2))).comp v
      ((contDiffAt_faceCollapseIter hk n (hasLargeCoord_of_sum hk (sum_barycentric v))).comp v
        (contDiff_barycentric k).contDiffAt).contMDiffAt)
  exact h.congr fun v => (hσ _).symm

end Manifold
