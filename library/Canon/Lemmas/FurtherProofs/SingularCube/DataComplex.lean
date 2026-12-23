/-
The almost complex structure of all changes of a cube of resolutions.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.FurtherProofs.SingularCube.PairMetric

/-!
# The almost complex structure of all changes of a cube of resolutions

The cobordism from the last to the first vertex of a cube of resolutions has an almost complex
structure.  Where and when the balls show the pictures of a vertex it does not depend on the time.
The almost complex structures of all pairs of vertices are the same in the balls where they differ.

## Main definition

* `FurtherProofs.SingularCube.dataComplex X τ`

## Main results

* `FurtherProofs.SingularCube.dataComplex_eq`: the links.
* `FurtherProofs.SingularCube.movedComplex_eq`: the pairs of vertices.
-/

open Set SingularInstanton
open scoped Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- A matrix is determined by its values on pairs. -/
private theorem eq_of_applyMatrix {M M' : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {x : ℍ[ℝ]}
    (h : ∀ u : Pair, (applyMatrix M u).1 x = (applyMatrix M' u).1 x ∧
      ∀ k, (applyMatrix M u).2 k x = (applyMatrix M' u).2 k x) : M x = M' x := by
  have h0 := h (fun _ => 1, 0)
  have h1 (l : Fin 3) := h (0, Pi.single l fun _ => 1)
  have hs (f : Fin 3 → ℝ) (l : Fin 3) : ∑ k, f k • (Pi.single l (fun _ => 1) : Form) k x =
      f l • (1 : ℍ[ℝ]) := by
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp),
      Pi.single_eq_same]
  simp only [applyMatrix, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero, zero_add, hs]
    at h0 h1
  have hi {a b : ℝ} (e : a • (1 : ℍ[ℝ]) = b • 1) : a = b := smul_left_injective ℝ one_ne_zero e
  ext μ ν
  refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν
  exacts [hi h0.1, hi (h1 l).1, hi (h0.2 k), hi ((h1 l).2 k)]

/-- Off the link the structure of a vector field is determined by the field. -/
private theorem isStructureOfField_eq {n : ℕ}
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
    {v : Fin 3 → ℍ[ℝ] → ℝ} {J J' : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsStructureOfField K G v J) (h' : IsStructureOfField K G v J') {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hK : ∀ i θ, x ≠ toQuaternion (K i θ)) : J x = J' x := by
  have e := eq_of_applyMatrix (x := x) (M := fun y => -(J y).transpose)
    (M' := fun y => -(J' y).transpose) fun u =>
      ⟨(h x hx hK u).1.trans (h' x hx hK u).1.symm, fun k =>
        ((h x hx hK u).2 k).trans ((h' x hx hK u).2 k).symm⟩
  exact Matrix.transpose_injective (neg_injective e)

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)

/-- The almost complex structure of all changes of a cube of resolutions, at the times `τ`. -/
def dataComplex (τ : Fin P.numCrossings → ℝ) : Gram4 :=
  movedGram (pieceBall X) Finset.univ (X.complex 1 0 fun _ => Fin.zero_le _).toFun τ

variable {X} {τ : Fin P.numCrossings → ℝ} {x : ℍ[ℝ]} {v u w : Fin P.numCrossings → Fin 2} {t : ℝ}

/-- A point in the ball of a crossing lies in no other ball. -/
private theorem notMem_of_mem {i : Fin P.numCrossings} (hi : x ∈ pieceBall X i)
    {s : Set (Fin P.numCrossings)} (hs : i ∉ s) : x ∉ crossingBalls X.chart s := fun hx => by
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  exact disjoint_left.1 (disjoint_crossingBall X (ne_of_mem_of_not_mem hj hs))
    (mem_iUnion₂.2 ⟨j, rfl, hxj⟩) hi

section Vertices

variable (hx : ‖x‖ = 1)
include hx

/-- On the incoming end the almost complex structure is that of the first vertex. -/
private theorem complex_of_nonpos (h : u ≤ v) (ht : t ≤ 0)
    (hK : ¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) :
    (X.complex v u h).toFun t x = (X.complex v v le_rfl).toFun 0 x :=
  isStructureOfField_eq ((X.complex_isOrthogonal v u h).ends.1 t ht)
    ((X.complex_isOrthogonal v v le_rfl).ends.1 0 le_rfl) hx fun i θ e => hK ⟨i, θ, e⟩

/-- On the outgoing end it is that of the second vertex. -/
private theorem complex_of_one_le (h : u ≤ v) (ht : 1 ≤ t)
    (hK : ¬ ∃ i θ, x = toQuaternion ((X.ball u).arcLink.link i θ)) :
    (X.complex v u h).toFun t x = (X.complex u u le_rfl).toFun 0 x :=
  isStructureOfField_eq ((X.complex_isOrthogonal v u h).ends.2 t ht)
    ((X.complex_isOrthogonal u u le_rfl).ends.1 0 le_rfl) hx fun i θ e => hK ⟨i, θ, e⟩

/-- Off the balls where two vertices differ their almost complex structures are the same. -/
private theorem complex_self_eq (hb : x ∉ crossingBalls X.chart {i | v i ≠ w i})
    (hK : ¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) :
    (X.complex v v le_rfl).toFun 0 x = (X.complex w w le_rfl).toFun 0 x := by
  have key {v u : Fin P.numCrossings → Fin 2} (h : u ≤ v)
      (hb : x ∉ crossingBalls X.chart {i | v i ≠ u i})
      (hK : ¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) :
      (X.complex v v le_rfl).toFun 0 x = (X.complex u u le_rfl).toFun 0 x :=
    (complex_of_nonpos hx h le_rfl hK).symm.trans <| (X.complex_product v u h 1 x hx hb).symm.trans
      (complex_of_one_le hx h le_rfl (mt (exists_link_iff X hb).2 hK))
  have h1 {z : Fin P.numCrossings → Fin 2} (hz : ∀ i, v i = w i → (v ⊔ w) i = z i) :
      x ∉ crossingBalls X.chart {i | (v ⊔ w) i ≠ z i} := fun h =>
    hb (biUnion_subset_biUnion_left (fun i hi => mt (hz i) hi) h)
  have h2 := h1 (z := v) fun i hi => by rw [Pi.sup_apply, ← hi, sup_idem]
  have h3 := h1 (z := w) fun i hi => by rw [Pi.sup_apply, hi, sup_idem]
  have h4 := mt (exists_link_iff X h2).1 hK
  exact (key le_sup_left h2 h4).symm.trans (key le_sup_right h3 h4)

/-- In the ball of a crossing at which two vertices differ, the almost complex structure of the pair
is that of the last and the first vertex. -/
private theorem pairComplex_eq (h : u ≤ v) {i : Fin P.numCrossings} (hi : v i ≠ u i)
    (hxi : x ∈ pieceBall X i) (h01 : (0 : Fin P.numCrossings → Fin 2) ≤ 1)
    (hxS : (t, x) ∉ hopfSurface (X.surface 1 0 h01).carrier (X.ball 0)) :
    (X.complex v u h).toFun t x = (X.complex 1 0 h01).toFun t x := by
  have hv : v i = 1 ∧ u i = 0 := by
    have := Fin.le_def.1 (h i)
    omega
  have h1 : x ∉ crossingBalls X.chart {i | (1 : Fin P.numCrossings → Fin 2) i ≠ v i} :=
    notMem_of_mem hxi fun h => h hv.1.symm
  have h2 : x ∉ crossingBalls X.chart {i | u i ≠ (0 : Fin P.numCrossings → Fin 2) i} :=
    notMem_of_mem hxi fun h => h hv.2
  rcases le_or_gt t 0 with ht | ht
  · have h3 := mt ((X.cobordism 1 0 h01).mem_iff_of_nonpos t ht x).2 hxS
    rw [complex_of_nonpos hx h ht (mt (exists_link_iff X h1).2 h3),
      complex_of_nonpos hx h01 ht h3, complex_self_eq hx h1 h3]
  rcases le_or_gt t 1 with ht' | ht'
  · have h3 : x ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.2 hx
    have h4 := X.complex_comp 1 u 0 (fun _ => Fin.le_last _) (fun _ => Fin.zero_le _) t x h3
    have h5 := X.complex_comp 1 v u (fun _ => Fin.le_last _) h t x h3
    have h6 : x ∈ crossingBalls X.chart {i | v i ≠ u i} := by
      obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 hxi
      exact mem_iUnion₂.2 ⟨j, hi, hj⟩
    rw [if_neg h2, concatenate, if_pos ht'] at h4
    rw [if_pos h6, concatenate, if_neg (by linarith), add_sub_cancel_right] at h5
    exact (h4.trans h5).symm
  · have h3 := mt ((X.cobordism 1 0 h01).mem_iff_of_one_le t ht'.le x).2 hxS
    have h4 := mt (exists_link_iff X h2).1 h3
    rw [complex_of_one_le hx h ht'.le h4, complex_of_one_le hx h01 ht'.le h3,
      complex_self_eq hx h2 h4]

end Vertices

/-- Where and when the balls show the pictures of the vertex `v`, the almost complex structure is
that of its vector field. -/
theorem dataComplex_eq
    (h : ∀ i, x ∈ pieceBall X i → (v i = 1 → t ≤ τ i) ∧ (v i = 0 → τ i + 1 ≤ t)) (hx : ‖x‖ = 1)
    (hK : ∀ i θ, x ≠ toQuaternion ((X.ball v).arcLink.link i θ)) :
    dataComplex X τ t x = (X.complex v v le_rfl).toFun 0 x := by
  have h01 : (0 : Fin P.numCrossings → Fin 2) ≤ 1 := fun _ => Fin.zero_le _
  have hK' : ¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ) := fun ⟨i, θ, e⟩ => hK i θ e
  rw [dataComplex, movedGram]
  by_cases hb : ∃ i, x ∈ pieceBall X i
  · obtain ⟨i, hi⟩ := hb
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (Finset.mem_univ i) hi]
    rcases (by omega : v i = 1 ∨ v i = 0) with hv | hv
    · have h1 : x ∉ crossingBalls X.chart {i | v i ≠ (1 : Fin P.numCrossings → Fin 2) i} :=
        notMem_of_mem hi fun h => h hv
      rw [complex_of_nonpos hx h01 (sub_nonpos.2 ((h i hi).1 hv)) (mt (exists_link_iff X h1).2 hK'),
        complex_self_eq hx h1 hK']
    · have h1 : x ∉ crossingBalls X.chart {i | v i ≠ (0 : Fin P.numCrossings → Fin 2) i} :=
        notMem_of_mem hi fun h => h hv
      rw [complex_of_one_le hx h01 (by linarith [(h i hi).2 hv]) (mt (exists_link_iff X h1).2 hK'),
        complex_self_eq hx h1 hK']
  · have hd (s : Set (Fin P.numCrossings)) : x ∉ crossingBalls X.chart s := fun h => by
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
      exact hb ⟨i, mem_iUnion₂.2 ⟨i, rfl, hi⟩⟩
    rw [X.complex_product 1 0 h01 _ x hx (hd _),
      complex_of_nonpos hx h01 le_rfl (mt (exists_link_iff X (hd _)).2 hK'),
      complex_self_eq hx (hd _) hK']

/-- **The almost complex structure of a pair of vertices is that of all changes**, after a
translation of the time: in a ball both are at the same time of a change, or both show the picture
of `w`. -/
theorem movedComplex_eq (h : u < v) {τ₀ : Fin P.numCrossings → ℝ} {s : ℝ}
    (H : ∀ i, x ∈ pieceBall X i → v i ≠ u i ∧ s - τ i = t - τ₀ i ∨
      ((w i = 1 → t ≤ τ₀ i) ∧ (w i = 0 → τ₀ i + 1 ≤ t)) ∧ (v i = u i → w i = v i) ∧
        (v i ≠ u i → (w i = 1 → s ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ s)))
    (hx : ‖x‖ = 1) (hxS : (t, x) ∉ dataSurface X τ₀) :
    movedComplex X h τ s x = dataComplex X τ₀ t x := by
  have hm {i : Fin P.numCrossings} (hi : x ∈ pieceBall X i) (hvu : v i ≠ u i) :
      movedTime (pieceBall X) (differing v u) τ s x = s - τ i :=
    movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (by simpa [differing] using hvu) hi τ s
  by_cases hb : ∃ i, x ∈ pieceBall X i ∧ v i ≠ u i ∧ s - τ i = t - τ₀ i
  · obtain ⟨i, hi, hvu, h1⟩ := hb
    have h2 : movedTime (pieceBall X) Finset.univ τ₀ t x = s - τ i :=
      (movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (Finset.mem_univ i) hi τ₀ t).trans h1.symm
    have h3 : (movedTime (pieceBall X) Finset.univ τ₀ t x, x) ∉
        hopfSurface (X.surface 1 0 fun _ => Fin.zero_le _).carrier (X.ball 0) := hxS
    rw [h2] at h3
    rw [movedComplex, movedGram, hm hi hvu, dataComplex, movedGram, h2,
      pairComplex_eq hx h.le hvu hi _ h3]
  have H' (i) (hi : x ∈ pieceBall X i) := (H i hi).resolve_left fun h' => hb ⟨i, hi, h'⟩
  have hw := mt (mem_dataSurface_iff fun i hi => (H' i hi).1).2 hxS
  rw [dataComplex_eq (fun i hi => (H' i hi).1) hx fun i θ e => hw ⟨i, θ, e⟩, movedComplex,
    movedGram]
  by_cases hb : ∃ i, x ∈ pieceBall X i ∧ v i ≠ u i
  · obtain ⟨i, hi, hvu⟩ := hb
    have hv : v i = 1 ∧ u i = 0 := by
      have := Fin.le_def.1 (h.le i)
      omega
    have h1 := (H' i hi).2.2 hvu
    rw [hm hi hvu]
    rcases (by omega : w i = 1 ∨ w i = 0) with hwi | hwi
    · have h2 : x ∉ crossingBalls X.chart {i | w i ≠ v i} :=
        notMem_of_mem hi fun h => h (hwi.trans hv.1.symm)
      rw [complex_of_nonpos hx h.le (sub_nonpos.2 (h1.1 hwi)) (mt (exists_link_iff X h2).2 hw),
        complex_self_eq hx h2 hw]
    · have h2 : x ∉ crossingBalls X.chart {i | w i ≠ u i} :=
        notMem_of_mem hi fun h => h (hwi.trans hv.2.symm)
      rw [complex_of_one_le hx h.le (by linarith [h1.2 hwi]) (mt (exists_link_iff X h2).2 hw),
        complex_self_eq hx h2 hw]
  · have h1 : x ∉ crossingBalls X.chart {i | v i ≠ u i} := fun h' => by
      obtain ⟨i, hvu, hi⟩ := mem_iUnion₂.1 h'
      exact hb ⟨i, mem_iUnion₂.2 ⟨i, rfl, hi⟩, hvu⟩
    have h2 : x ∉ crossingBalls X.chart {i | w i ≠ v i} := fun h' => by
      obtain ⟨i, hwv, hi⟩ := mem_iUnion₂.1 h'
      have hi' : x ∈ pieceBall X i := mem_iUnion₂.2 ⟨i, rfl, hi⟩
      exact hwv ((H' i hi').2.1 (by_contra fun h' => hb ⟨i, hi', h'⟩))
    rw [X.complex_product v u h.le _ x hx h1,
      complex_of_nonpos hx h.le le_rfl (mt (exists_link_iff X h2).2 hw), complex_self_eq hx h2 hw]

end FurtherProofs.SingularCube
