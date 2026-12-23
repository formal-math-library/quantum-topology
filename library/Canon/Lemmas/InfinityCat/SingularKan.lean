import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Lattice

/-!
# The singular simplicial set of a space is a Kan complex

A horn in the singular simplicial set of a topological space is a compatible family of
singular simplices on all faces but one of a topological simplex; these glue to a continuous
map on the union of these faces, and the topological simplex retracts onto this union.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SingularKan

variable {n : ℕ}

/-- The point of the standard `n`-simplex obtained from a point of the standard
`(n + 1)`-simplex whose coordinate `j` vanishes by removing that coordinate. -/
def faceProj (j : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 2))) (hz : z j = 0) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun k => z (j.succAbove k), fun k => z.2.1 _, by
    have h := z.2.2
    rw [Fin.sum_univ_succAbove _ j] at h
    have hz' : z.1 j = 0 := hz
    rw [hz', zero_add] at h
    exact h⟩

/-- The coordinates of a point with the coordinate `j` removed are its other coordinates. -/
theorem faceProj_apply (j : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 2))) (hz : z j = 0)
    (k : Fin (n + 1)) : faceProj j z hz k = z (j.succAbove k) :=
  rfl

/-- Removing the coordinate `j` from equal points gives equal points. -/
theorem faceProj_congr (j : Fin (n + 2)) {z z' : stdSimplex ℝ (Fin (n + 2))} (h : z = z')
    (hz : z j = 0) (hz' : z' j = 0) : faceProj j z hz = faceProj j z' hz' := by
  subst h
  rfl

/-- The coordinate `j` vanishes on the face of the standard simplex opposite to the vertex
`j`. -/
theorem map_succAbove_apply_self (j : Fin (n + 2)) (w : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map j.succAbove w j = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne j k)

/-- The inclusion of the face opposite to the vertex `j` inserts the coordinate `j` and keeps
the other coordinates. -/
theorem map_succAbove_apply_succAbove (j : Fin (n + 2)) (w : stdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) : stdSimplex.map j.succAbove w (j.succAbove k) = w k := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single k]
  · intro b hb' hb
    exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb').2) hb
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, (rfl : j.succAbove k = _)⟩) h

/-- A point whose coordinate `j` vanishes lies on the face opposite to the vertex `j`: it is
the image of the point obtained by removing that coordinate. -/
theorem map_faceProj (j : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 2))) (hz : z j = 0) :
    stdSimplex.map j.succAbove (faceProj j z hz) = z := by
  refine stdSimplex.ext (funext fun l => ?_)
  rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨k, rfl⟩
  · rw [map_succAbove_apply_self, hz]
  · rw [map_succAbove_apply_succAbove, faceProj_apply]

/-- Removing the coordinate `j` from a point of the face opposite to the vertex `j` gives back
the point of the smaller simplex. -/
theorem faceProj_map (j : Fin (n + 2)) (w : stdSimplex ℝ (Fin (n + 1))) :
    faceProj j (stdSimplex.map j.succAbove w) (map_succAbove_apply_self j w) = w :=
  stdSimplex.ext (funext fun k => map_succAbove_apply_succAbove j w k)

/-- The simplicial identity between the inclusions of faces of the standard simplices. -/
theorem map_succAbove_map_succAbove (j k : Fin (n + 3)) (hjk : j < k)
    (w : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map k.succAbove
        (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w) =
      stdSimplex.map j.succAbove
        (stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove w) := by
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  funext x
  have h := SimplexCategory.δ_comp_δ' (n := n) (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k)
    (by simpa using hjk)
  have h2 := congrArg (fun θ : ⦋n⦌ ⟶ ⦋n + 2⦌ => θ.toOrderHom x) h
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h2
  exact h2

variable (i : Fin (n + 2))

/-- There is an index other than `i`. -/
theorem erase_nonempty : (Finset.univ.erase i : Finset (Fin (n + 2))).Nonempty :=
  ⟨i.succAbove 0, Finset.mem_erase.2 ⟨Fin.succAbove_ne i 0, Finset.mem_univ _⟩⟩

/-- The least of the coordinates other than the coordinate `i` of a point of the standard
simplex. -/
noncomputable def minCoord (y : stdSimplex ℝ (Fin (n + 2))) : ℝ :=
  (Finset.univ.erase i).inf' (erase_nonempty i) fun k => y k

/-- The least coordinate other than the coordinate `i` is at most each of them. -/
theorem minCoord_le (y : stdSimplex ℝ (Fin (n + 2))) {k : Fin (n + 2)} (hk : k ≠ i) :
    minCoord i y ≤ y k :=
  Finset.inf'_le (fun k => y k) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)

/-- The least coordinate other than the coordinate `i` is not negative. -/
theorem minCoord_nonneg (y : stdSimplex ℝ (Fin (n + 2))) : 0 ≤ minCoord i y :=
  (Finset.le_inf'_iff _ _).2 fun k _ => y.2.1 k

/-- The least coordinate other than the coordinate `i` is one of these coordinates. -/
theorem exists_eq_minCoord (y : stdSimplex ℝ (Fin (n + 2))) :
    ∃ k, k ≠ i ∧ y k = minCoord i y := by
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_inf' (erase_nonempty i) fun k => y k
  exact ⟨k, (Finset.mem_erase.1 hk).1, h.symm⟩

/-- The least coordinate other than the coordinate `i` depends continuously on the point. -/
theorem continuous_minCoord : Continuous (minCoord i) :=
  Continuous.finset_inf'_apply (erase_nonempty i) fun k _ =>
    (continuous_apply k).comp continuous_subtype_val

/-- The retraction of the standard simplex onto the union of its faces other than the face
opposite to the vertex `i`: the least `m` of the coordinates other than the coordinate `i` is
subtracted from each of them, and the coordinate `i` is increased accordingly. -/
noncomputable def retr (y : stdSimplex ℝ (Fin (n + 2))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨fun k => if k = i then y i + (n + 1) * minCoord i y else y k - minCoord i y,
    fun k => by
      by_cases hk : k = i
      · simp only [hk, if_true]
        have h1 := y.2.1 i
        have h2 := minCoord_nonneg i y
        positivity
      · simp only [hk, if_false]
        exact sub_nonneg.2 (minCoord_le i y hk),
    by
      rw [Fin.sum_univ_succAbove _ i]
      simp only [if_true, Fin.succAbove_ne, if_false, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h := y.2.2
      rw [Fin.sum_univ_succAbove _ i] at h
      have h' : y i + ∑ l, y (i.succAbove l) = 1 := h
      push_cast
      linarith⟩

/-- The coordinates of the retracted point other than the coordinate `i`. -/
theorem retr_apply_of_ne (y : stdSimplex ℝ (Fin (n + 2))) {k : Fin (n + 2)} (hk : k ≠ i) :
    retr i y k = y k - minCoord i y :=
  if_neg hk

/-- The retracted point lies on a face other than the face opposite to the vertex `i`. -/
theorem exists_retr_eq_zero (y : stdSimplex ℝ (Fin (n + 2))) : ∃ k, k ≠ i ∧ retr i y k = 0 := by
  obtain ⟨k, hk, h⟩ := exists_eq_minCoord i y
  exact ⟨k, hk, by rw [retr_apply_of_ne i y hk, h, sub_self]⟩

/-- The retraction fixes the points of the faces other than the face opposite to the vertex
`i`. -/
theorem retr_eq_self (y : stdSimplex ℝ (Fin (n + 2))) {j : Fin (n + 2)} (hj : j ≠ i)
    (hy : y j = 0) : retr i y = y := by
  have hm : minCoord i y = 0 :=
    le_antisymm (hy ▸ minCoord_le i y hj) (minCoord_nonneg i y)
  refine stdSimplex.ext (funext fun k => ?_)
  change (if k = i then y i + (n + 1) * minCoord i y else y k - minCoord i y) = y k
  rw [hm]
  split_ifs with hk
  · rw [hk, mul_zero, add_zero]
  · rw [sub_zero]

/-- The retraction of the standard simplex onto the union of all faces but one is
continuous. -/
theorem continuous_retr : Continuous (retr i) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have hy : ∀ l : Fin (n + 2), Continuous fun y : stdSimplex ℝ (Fin (n + 2)) => y l :=
    fun l => (continuous_apply l).comp continuous_subtype_val
  by_cases hk : k = i
  · simp only [hk, if_true]
    exact (hy i).add (continuous_const.mul (continuous_minCoord i))
  · simp only [hk, if_false]
    exact (hy k).sub (continuous_minCoord i)

/-- Continuous maps on the faces of the standard simplex other than the face opposite to the
vertex `i`, which agree where two faces meet, extend to a continuous map on the simplex: the
composite of their union with the retraction of the simplex onto these faces. -/
theorem exists_horn_filler {X : Type*} [TopologicalSpace X]
    (σ : ∀ j : Fin (n + 2), j ≠ i → C(stdSimplex ℝ (Fin (n + 1)), X))
    (hσ : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : stdSimplex ℝ (Fin (n + 2)))
      (hyj : y j = 0) (hyk : y k = 0),
      σ j hj (faceProj j y hyj) = σ k hk (faceProj k y hyk)) :
    ∃ τ : C(stdSimplex ℝ (Fin (n + 2)), X), ∀ (j : Fin (n + 2)) (hj : j ≠ i)
      (w : stdSimplex ℝ (Fin (n + 1))), τ (stdSimplex.map j.succAbove w) = σ j hj w := by
  classical
  let g : stdSimplex ℝ (Fin (n + 2)) → X := fun y =>
    σ (exists_retr_eq_zero i y).choose (exists_retr_eq_zero i y).choose_spec.1
      (faceProj _ (retr i y) (exists_retr_eq_zero i y).choose_spec.2)
  have hg : ∀ (j : Fin (n + 2)) (hj : j ≠ i) (y : stdSimplex ℝ (Fin (n + 2)))
      (hy : retr i y j = 0), g y = σ j hj (faceProj j (retr i y) hy) := fun j hj y hy =>
    hσ _ j _ hj (retr i y) _ hy
  let A : {j : Fin (n + 2) // j ≠ i} → Set (stdSimplex ℝ (Fin (n + 2))) := fun j =>
    {y | retr i y j.1 = 0}
  have hA : ∀ j, IsClosed (A j) := fun j =>
    isClosed_eq (((continuous_apply j.1).comp continuous_subtype_val).comp (continuous_retr i))
      continuous_const
  have hcov : ⋃ j, A j = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨k, hk, h⟩ := exists_retr_eq_zero i y
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, h⟩
  have hcont : ∀ j, ContinuousOn g (A j) := fun j => by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (A j).domRestrict g = fun y : A j => σ j.1 j.2 (faceProj j.1 (retr i y.1) y.2) :=
      funext fun y => hg j.1 j.2 y.1 y.2
    rw [this]
    refine (σ j.1 j.2).continuous.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
    exact ((continuous_apply (j.1.succAbove k)).comp continuous_subtype_val).comp
      ((continuous_retr i).comp continuous_subtype_val)
  refine ⟨⟨g, (locallyFinite_of_finite A).continuous hcov hA hcont⟩, fun j hj w => ?_⟩
  have h0 := map_succAbove_apply_self j w
  have hr := retr_eq_self i (stdSimplex.map j.succAbove w) hj h0
  have hy : retr i (stdSimplex.map j.succAbove w) j = 0 := by rw [hr]; exact h0
  change g _ = _
  rw [hg j hj _ hy, faceProj_congr j hr hy h0, faceProj_map]

end SingularKan

open SingularKan in
/-- The singular simplicial set of a topological space is a Kan complex. -/
instance TopCat.kanComplex_toSSet_obj (X : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let σ : ∀ j : Fin (n + 2), j ≠ i → C(stdSimplex ℝ (Fin (n + 1)), X) := fun j hj =>
    X.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (f j hj))
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : stdSimplex ℝ (Fin (n + 2)))
      (hyj : y j = 0) (hyk : y k = 0), j < k →
      σ j hj (faceProj j y hyj) = σ k hk (faceProj k y hyk) := by
    intro j k hj hk y hyj hyk hjk
    obtain _ | n := n
    · exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · have hc := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
      have hu0 : faceProj j y hyj (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
        rw [faceProj_apply, Fin.succAbove_pred_of_lt j k hjk]
        exact hyk
      set w := faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (faceProj j y hyj) hu0 with hw
      have h1 : stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove w = faceProj j y hyj :=
        map_faceProj _ _ hu0
      have h2 : stdSimplex.map k.succAbove
          (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w) = y := by
        rw [map_succAbove_map_succAbove j k hjk w, h1, map_faceProj]
      have h3 : faceProj k y hyk =
          stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
        rw [← faceProj_map k (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w)]
        exact faceProj_congr k h2.symm _ _
      rw [h3, ← h1]
      exact congrArg (fun s => X.toSSetObjEquiv (op ⦋n⦌) s w) hc
  have hσ : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : stdSimplex ℝ (Fin (n + 2)))
      (hyj : y j = 0) (hyk : y k = 0),
      σ j hj (faceProj j y hyj) = σ k hk (faceProj k y hyk) := by
    intro j k hj hk y hyj hyk
    rcases lt_trichotomy j k with h | rfl | h
    · exact key j k hj hk y hyj hyk h
    · rfl
    · exact (key k j hk hj y hyk hyj h).symm
  obtain ⟨τ, hτ⟩ := exists_horn_filler i σ hσ
  refine ⟨SSet.yonedaEquiv.symm ((X.toSSetObjEquiv (op ⦋n + 1⦌)).symm τ), fun j hj => ?_⟩
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ j).trans ?_
  rw [Equiv.symm_apply_eq]
  apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
  refine ContinuousMap.ext fun z => ?_
  rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  exact hτ j hj z
