/-
The strata of the ends of a bordism.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.Map

/-!
# Strata of the ends of a bordism

A map of the vertices that keeps the labels of the simplices carries each point into its stratum. So
a point of an end of a bordism lies in the stratum that it has in the end, also if the incoming end
is a disjoint union and the point is given in its first summand.

## Main results

* `FurtherTheory.labelAt_of_eq_markPoint`, `FurtherTheory.continuous_of_eq_markPoint`: points moved
  with the vertices.
* `FurtherTheory.labelAt_outMap`, `FurtherTheory.labelAt_inMap_first`: the strata of the points of
  the ends.
-/

noncomputable section

open DefectTQFT DefectTQFT.StratifiedComplex

namespace FurtherTheory

universe u

/-- A point moved by a map that keeps the label of its simplex keeps its stratum. -/
theorem labelAt_of_eq_markPoint {n : ℕ} {L : Fin (n + 1) → Type u} {c c' : ℕ}
    {K : StratifiedComplex L c}
    {P : StratifiedComplex L c'} {m : ℕ → ℕ} {x : K.Space} {y : P.Space}
    (hm : Set.InjOn m (K.support x.1))
    (hl : P.label ((K.support x.1).image m) = K.label (K.support x.1))
    (hy : y.1 = markPoint m (K.support x.1) x.1) : P.labelAt y = K.labelAt x := by
  have hs : ∀ v ∈ K.support x.1, y.1 (m v) = x.1 v := fun v hv => by
    rw [hy, markPoint, Finset.sum_filter, Finset.sum_eq_single_of_mem v hv
      fun w hw hwv => if_neg fun h => hwv (hm hw hv h), if_pos rfl]
  have h : P.support y.1 = (K.support x.1).image m := by
    ext p
    rw [StratifiedComplex.support, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hne⟩
      rw [hy, markPoint] at hne
      obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
    · rintro ⟨v, hv, rfl⟩
      have hne : y.1 (m v) ≠ 0 := by
        rw [hs v hv]
        exact (Finset.mem_filter.1 hv).2
      exact ⟨by_contra fun h => hne (y.2.2.1 _ h), hne⟩
  rw [labelAt, h, hl, labelAt]

/-- Moving the points by a map of the vertices is continuous. -/
theorem continuous_of_eq_markPoint {n : ℕ} {L : Fin (n + 1) → Type u} {c c' : ℕ}
    {K : StratifiedComplex L c} {P : StratifiedComplex L c'} {m : ℕ → ℕ} {F : K.Space → P.Space}
    (hF : ∀ x, (F x).1 = markPoint m (K.support x.1) x.1) : Continuous F := by
  refine continuous_induced_rng.2 (continuous_pi fun u => ?_)
  have h : (fun x => (F x).1 u) =
      fun x : K.Space => ∑ v ∈ K.vertexFinset.filter (m · = u), x.1 v := by
    funext x
    rw [hF, markPoint]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      fun v hv hv' => by_contra fun h => hv' (Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hv).1, h⟩, (Finset.mem_filter.1 hv).2⟩)
  exact h ▸ continuous_finsetSum _ fun v _ => (continuous_apply v).comp continuous_subtype_val

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M N S T : DefectObj D}

/-- A point of the outgoing end lies in the stratum that it has there. -/
theorem labelAt_outMap (W : DefectBordism M N) {x : N.complex.Space} {y : W.complex.Space}
    (hy : y.1 = markPoint W.outMap (N.complex.support x.1) x.1) :
    W.complex.labelAt y = N.complex.labelAt x :=
  labelAt_of_eq_markPoint (fun _ hv _ hw => W.injOn_out
    (mem_vertexFinset.1 (Finset.mem_filter.1 hv).1) (mem_vertexFinset.1 (Finset.mem_filter.1 hw).1))
    (W.label_out _ x.2.2.2.1) hy

/-- A simplex of the first summand of a disjoint union is one of the union. -/
theorem label_tensor_first {s : Finset ℕ} (hs : s ∈ S.complex.faces) :
    (S.tensor T).complex.label (s.image (2 * ·)) = S.complex.label s := by
  have h := label_map_image (P := S.complex) (f := (2 * ·)) (fun _ _ _ _ h => by simpa using h)
    (subset_vertexFinset hs)
  have hf : s.image (2 * ·) ∈ (S.complex.map (2 * ·)).faces := by
    rw [mem_faces, h]
    exact hs
  exact ((Sub.union_left (S.complex.map (2 * ·)) (T.complex.map (2 * · + 1))).label_eq _ hf).trans h

/-- A point of the first summand of the incoming end lies in the stratum that it has there. -/
theorem labelAt_inMap_first (W : DefectBordism (S.tensor T) N) {x : S.complex.Space}
    {y : W.complex.Space}
    (hy : y.1 = markPoint (fun v => W.inMap (2 * v)) (S.complex.support x.1) x.1) :
    W.complex.labelAt y = S.complex.labelAt x := by
  have hx := x.2.2.2.1
  have hf : (S.complex.support x.1).image (2 * ·) ∈ (S.tensor T).complex.faces := by
    rw [mem_faces, label_tensor_first hx]
    exact hx
  refine labelAt_of_eq_markPoint (fun v hv w hw h => ?_) ?_ hy
  · have := W.injOn_in (mem_vertexFinset.1 (subset_vertexFinset hf (Finset.mem_image_of_mem _ hv)))
      (mem_vertexFinset.1 (subset_vertexFinset hf (Finset.mem_image_of_mem _ hw))) h
    simpa using this
  · rw [← label_tensor_first (T := T) hx, ← W.label_in _ hf, Finset.image_image]
    rfl

end FurtherTheory

end
