/-
The coordinates of a point of a simplex cut the unit interval into parts.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.UnitInterval

/-!
# The parts of the unit interval that belong to the vertices of a simplex

The coordinates of a point of a standard simplex are the lengths of consecutive parts of the unit
interval, one for each vertex.  So a number inside one of the parts chooses a vertex, in a way that
is monotone in the number and compatible with maps of simplices.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.InPart u c j`: the number `c` lies inside the part of the
  vertex `j`.
* `FurtherTheorems.SemisimplicialRealisation.mix`: the segment between two points of a simplex.
-/

open Finset unitInterval

namespace FurtherTheorems.SemisimplicialRealisation

variable {r q n : ℕ} {u v : stdSimplex ℝ (Fin (r + 1))} {c c' : ℝ} {i j : Fin (r + 1)}

/-- The number `c` lies inside the part of the unit interval that belongs to the vertex `j`. -/
def InPart (u : stdSimplex ℝ (Fin (r + 1))) (c : ℝ) (j : Fin (r + 1)) : Prop :=
  ∑ i ∈ Iio j, u i < c ∧ c < ∑ i ∈ Iic j, u i

/-- The sums of the coordinates of the image of a point. -/
theorem sum_map (f : Fin (r + 1) → Fin (q + 1)) (u : stdSimplex ℝ (Fin (r + 1)))
    (S : Finset (Fin (q + 1))) : ∑ i ∈ S, stdSimplex.map f u i = ∑ j with f j ∈ S, u j := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact sum_fiberwise_eq_sum_filter _ _ _ _

/-- Larger numbers lie in later parts. -/
theorem InPart.le (h : InPart u c i) (h' : InPart u c' j) (hc : c ≤ c') : i ≤ j := by
  by_contra hij
  have hs : Iic j ⊆ Iio i := fun k hk ↦ mem_Iio.2 ((mem_Iic.1 hk).trans_lt (not_le.1 hij))
  linarith [h.1, h'.2, sum_le_sum_of_subset_of_nonneg (f := u) hs fun k _ _ ↦ u.2.1 k]

/-- A number lies in one part at most. -/
theorem InPart.unique (h : InPart u c i) (h' : InPart u c j) : i = j :=
  le_antisymm (h.le h' le_rfl) (h'.le h le_rfl)

/-- Some number lies in the part of a vertex. -/
theorem exists_inPart (u : stdSimplex ℝ (Fin (r + 1))) : ∃ c j, InPart u c j := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < u j := by
    by_contra! h
    have h' := sum_nonpos fun i (_ : i ∈ univ) ↦ h i
    rw [stdSimplex.sum_eq_one] at h'
    exact one_pos.not_ge h'
  refine ⟨∑ i ∈ Iio j, u i + u j / 2, j, by linarith, ?_⟩
  rw [← Iio_insert, sum_insert notMem_Iio_self]
  linarith

/-- A monotone map of simplices keeps numbers in the parts of the vertices. -/
theorem InPart.map {f : Fin (r + 1) → Fin (q + 1)} (hf : Monotone f) (h : InPart u c j) :
    InPart (stdSimplex.map f u) c (f j) := by
  rw [InPart, sum_map, sum_map]
  refine ⟨(sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ u.2.1 k).trans_lt h.1,
    h.2.trans_le (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ u.2.1 k)⟩
  · exact mem_Iio.2 (hf.reflect_lt (mem_Iio.1 (mem_filter.1 hk).2))
  · exact mem_filter.2 ⟨mem_univ k, mem_Iic.2 (hf (mem_Iic.1 hk))⟩

/-- A number in a part of a point of a face lies in the part of a vertex of the face. -/
theorem InPart.exists_of_map {f : Fin (r + 1) → Fin (q + 1)} (hf : StrictMono f) {k : Fin (q + 1)}
    (h : InPart (stdSimplex.map f u) c k) : ∃ j, f j = k ∧ InPart u c j := by
  rw [InPart, sum_map, sum_map] at h
  obtain ⟨j, rfl⟩ : ∃ j, f j = k := by
    by_contra! hk
    refine (h.1.trans h.2).ne (sum_congr (filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl)
    rw [mem_Iio, mem_Iic, lt_iff_le_and_ne, and_iff_left (hk j)]
  refine ⟨j, rfl, ?_⟩
  have h₁ : ({k | f k ∈ Iio (f j)} : Finset _) = Iio j := by ext; simp [hf.lt_iff_lt]
  have h₂ : ({k | f k ∈ Iic (f j)} : Finset _) = Iic j := by ext; simp [hf.le_iff_le]
  rwa [h₁, h₂] at h

/-- The points with a number in the part of a given vertex form an open set. -/
theorem isOpen_inPart (j : Fin (r + 1)) :
    IsOpen {p : stdSimplex ℝ (Fin (r + 1)) × ℝ | InPart p.1 p.2 j} := by
  have h (S : Finset (Fin (r + 1))) :
      Continuous fun p : stdSimplex ℝ (Fin (r + 1)) × ℝ ↦ ∑ i ∈ S, p.1 i :=
    continuous_finsetSum S fun i _ ↦
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  exact (isOpen_lt (h _) continuous_snd).inter (isOpen_lt continuous_snd (h _))

/-- The point of the segment from `u` to `v` at the time `τ`. -/
def mix (τ : I) (u v : stdSimplex ℝ (Fin (r + 1))) : stdSimplex ℝ (Fin (r + 1)) :=
  ⟨(1 - τ.1) • u.1 + τ.1 • v.1, convex_stdSimplex ℝ _ u.2 v.2 (sub_nonneg.2 τ.2.2) τ.2.1
    (sub_add_cancel _ _)⟩

/-- The coordinates of the points of a segment. -/
theorem mix_apply (τ : I) (u v : stdSimplex ℝ (Fin (r + 1))) (i : Fin (r + 1)) :
    mix τ u v i = (1 - τ.1) * u i + τ.1 * v i :=
  rfl

/-- A segment begins at its first end. -/
theorem mix_zero (u v : stdSimplex ℝ (Fin (r + 1))) : mix 0 u v = u := by
  ext i
  simp [mix_apply]

/-- A segment ends at its last end. -/
theorem mix_one (u v : stdSimplex ℝ (Fin (r + 1))) : mix 1 u v = v := by
  ext i
  simp [mix_apply]

/-- The point of a segment depends continuously on the time and the ends. -/
theorem continuous_mix : Continuous fun p : I × stdSimplex ℝ (Fin (r + 1)) ×
    stdSimplex ℝ (Fin (r + 1)) ↦ mix p.1 p.2.1 p.2.2 := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : I × stdSimplex ℝ (Fin (r + 1)) × stdSimplex ℝ (Fin (r + 1)) ↦ p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub h).smul (continuous_subtype_val.comp continuous_snd.fst)).add
    (h.smul (continuous_subtype_val.comp continuous_snd.snd))

/-- Maps of simplices keep segments. -/
theorem map_mix (f : Fin (r + 1) → Fin (q + 1)) (τ : I) (u v : stdSimplex ℝ (Fin (r + 1))) :
    stdSimplex.map f (mix τ u v) = mix τ (stdSimplex.map f u) (stdSimplex.map f v) := by
  ext i
  exact congrFun (((FunOnFinite.linearMap ℝ ℝ f).map_add _ _).trans (congrArg₂ _
    ((FunOnFinite.linearMap ℝ ℝ f).map_smul _ _) ((FunOnFinite.linearMap ℝ ℝ f).map_smul _ _))) i

/-- The parts of a vertex at the points of a segment. -/
theorem InPart.mix (h : InPart u c j) (h' : InPart v c' j) (τ : I) :
    InPart (mix τ u v) ((1 - τ.1) * c + τ.1 * c') j := by
  have hs (S : Finset (Fin (r + 1))) : ∑ i ∈ S, SemisimplicialRealisation.mix τ u v i =
      (1 - τ.1) * ∑ i ∈ S, u i + τ.1 * ∑ i ∈ S, v i := by
    simp only [mix_apply, sum_add_distrib, mul_sum]
  have h₀ := τ.2.1
  have h₁ := τ.2.2
  rw [InPart, hs, hs]
  rcases h₀.eq_or_lt with h₂ | h₂
  · simpa [← h₂, InPart] using h
  · constructor <;> nlinarith [h.1, h.2, h'.1, h'.2, mul_lt_mul_of_pos_left h'.1 h₂,
      mul_lt_mul_of_pos_left h'.2 h₂]

/-- The middle of the part of a vertex at the barycentre. -/
noncomputable def middle (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (i + 1 / 2) / (n + 1)

/-- The middles of the parts at the barycentre lie in these parts. -/
theorem inPart_middle (i : Fin (n + 1)) : InPart stdSimplex.barycenter (middle n i) i := by
  have h (S : Finset (Fin (n + 1))) :
      ∑ i ∈ S, (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) i = S.card / (n + 1) := by
    change ∑ i ∈ S, (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ = _
    simp [div_eq_mul_inv]
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [InPart, h, h, Fin.card_Iio, Fin.card_Iic, middle, div_lt_div_iff_of_pos_right hn,
    div_lt_div_iff_of_pos_right hn]
  constructor <;> push_cast <;> linarith

/-- The middles of the parts are ordered like the vertices. -/
theorem monotone_middle (n : ℕ) : Monotone (middle n) := fun i j h ↦ by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold middle
  gcongr

end FurtherTheorems.SemisimplicialRealisation
