/-
A link with a disconnected diagram is a split link.
-/
import Canon.Diagram.Reduced
import Canon.Knot.SplitLink
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SegmentIsotopy

/-!
# A link with a disconnected diagram is a split link

If the curves of a diagram of a link fall into two families whose pictures in the plane do not
meet, one family can be raised along the vertical direction by a straight-line isotopy.  Raised
far enough, it leaves a ball that contains the other family.  So every diagram of a non-split
link with at least one component is connected.

## Main results

* `Knot.Link.isSplitLink_of_vertProj_ne`: two families with disjoint pictures split a link;
* `Diagram.PD.IsDiagramOf.isConnected_of_not_isSplitLink`: the diagrams of a non-split link.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

namespace Link

variable {n : ℕ}

/-- A vector added to each component of a link, the same one for components whose vertical
projections meet, gives an isotopic link when the vectors are vertical. -/
theorem exists_isotopicB_add_vertical
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (T : Fin n → ℝ)
    (hT : ∀ i j s t, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) → T i = T j) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ ∀ i t, L' i t = L i t + EuclideanSpace.single 2 (T i) := by
  set v : Fin n → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single 2 (T i)
  have hinj : ∀ (a : ℝ) i j s t, L i s + a • v i = L j t + a • v j →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a i j s t h
    have hp : Diagram.vertProj (L i s) = Diagram.vertProj (L j t) := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      simp [v] at h0 h1
      simp [Diagram.vertProj, h0, h1]
    rw [show v i = v j by simp only [v, hT i j s t hp]] at h
    exact L.injective (add_right_cancel h)
  have hd : ∀ i t, deriv (fun t => L i t + v i) t = deriv (L i) t := fun i t =>
    deriv_add_const (v i)
  let L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    ofContDiff (fun i t => L i t + v i) (fun i => (L.contDiff i).add contDiff_const)
      (fun i t => by
        show L i (t + 2 * Real.pi) + v i = L i t + v i
        rw [L.periodic i t])
      (fun i t => by rw [hd]; exact L.deriv_ne_zero i t)
      (fun i j s t h => hinj 1 i j s t (by rw [one_smul, one_smul]; exact h))
  refine ⟨L', isotopic_of_segment L L' (fun a _ i t => ?_) (fun a _ i j s t h => ?_),
    fun _ _ => rfl⟩
  · rw [show deriv (L' i) t = deriv (L i) t from hd i t, ← add_smul, sub_add_cancel, one_smul]
    exact L.deriv_ne_zero i t
  · refine hinj a i j s t ?_
    have e : ∀ k u, (1 - a) • L k u + a • L' k u = L k u + a • v k := fun k u => by
      show (1 - a) • L k u + a • (L k u + v k) = _
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    rwa [e, e] at h

/-- A link some of whose components have a picture in the plane that misses the picture of all
the others is a split link. -/
theorem isSplitLink_of_vertProj_ne
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (S : Set (Fin n))
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∉ S, ∀ s t, Diagram.vertProj (L i s) ≠ Diagram.vertProj (L j t)) :
    L.IsSplitLink := by
  classical
  have hcomp : ∀ i, IsCompact (range (L i)) := fun i => by
    rw [← (L.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact isCompact_Icc.image (L.contDiff i).continuous
  obtain ⟨M, hM⟩ := (isCompact_iUnion hcomp).isBounded.subset_closedBall 0
  have hbd : ∀ i t, ‖L i t‖ ≤ M := fun i t =>
    mem_closedBall_zero_iff.1 (hM (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  obtain ⟨L', hiso, hL'⟩ := exists_isotopicB_add_vertical L
    (fun i => if i ∈ S then 0 else 2 * |M| + 2) fun i j s t he => by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp [hi, hj]
      · exact absurd he (h i hi j hj s t)
      · exact absurd he.symm (h j hj i hi t s)
      · simp [hi, hj]
  refine ⟨L', 0, |M| + 1, S, hiso, hS, hS', fun i hi t => ?_, fun i hi t => ?_⟩
  · rw [hL', if_pos hi, dist_zero_right]
    have := hbd i t
    have := le_abs_self M
    simp only [PiLp.single_eq_zero_iff _ _ |>.2 rfl, add_zero]
    linarith
  · rw [hL', if_neg hi, dist_zero_right]
    have h1 := norm_sub_norm_le (EuclideanSpace.single (2 : Fin 3) (2 * |M| + 2)) (-L i t)
    rw [sub_neg_eq_add, norm_neg, add_comm _ (L i t), PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h1
    have := hbd i t
    have := le_abs_self M
    linarith

end Link

end Knot

namespace Diagram.PD

variable {k : ℕ} {P : PD} {o : P.Orientation}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Every diagram of a non-split link with at least one component is connected. -/
theorem IsDiagramOf.isConnected_of_not_isSplitLink (hk : 0 < k) (h : P.IsDiagramOf o L)
    (hs : ¬L.IsSplitLink) : P.IsConnected := by
  obtain ⟨D, hpres, L', hiso, hproj, -⟩ := h
  rw [P.isConnected_iff_numPieces_add_loops, hpres.numPieces_add_loops_eq_one_iff]
  have hcl : ∀ i, IsClosed (range (D i)) := fun i => by
    rw [← (D.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
    exact (isCompact_Icc.image (D.contDiff i).continuous).isClosed
  rw [isConnected_iUnion_iff_reflTransGen (fun i => isConnected_range (D.contDiff i).continuous)
    hcl]
  refine ⟨⟨⟨0, hk⟩⟩, fun i j => by_contra fun hij => hs ?_⟩
  set S : Set (Fin k) :=
    {a | Relation.ReflTransGen (fun a b => (range (D a) ∩ range (D b)).Nonempty) i a}
  have hsplit : L'.IsSplitLink := by
    refine L'.isSplitLink_of_vertProj_ne S ⟨i, Relation.ReflTransGen.refl⟩ ⟨j, hij⟩
      fun a ha b hb s t he => hb ?_
    exact Relation.ReflTransGen.tail ha ⟨D a s, mem_range_self s, t, by rw [hproj, hproj, he]⟩
  obtain ⟨L'', p, r, T, hiso', hrest⟩ := hsplit
  exact ⟨L'', p, r, T, Knot.Link.IsotopicB.trans hiso hiso', hrest⟩

end Diagram.PD
