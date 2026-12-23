/-
Scanning submanifolds, in the proofs and officially.
-/
import Canon.CobordismProgram.Collapse.Proofs.BordismScan
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Structure
import Canon.Published2.ManifoldSpace.Scanning

/-!
# Scanning submanifolds

In the proofs a submanifold of `ℝ^N` with a field is scanned along one axis after the other.
Officially it is translated along all these axes at once, by a vector that depends on a point of the
cube.  The two constructions give the same submanifold with structure at each point of the cube, up
to the order of the coordinates of the cube, which in the proofs begin with the last axis.

## Main results

* `Published2.Links.ManifoldSpace.mem_graph_scan`: scanning along one vector.
* `Published2.Links.ManifoldSpace.graph_scanFrom`: scanning along several axes.
* `Published2.Links.ManifoldSpace.scanning_member`: the official scanning map.
* `Published2.Links.ManifoldSpace.scanIter_eq_scanFrom`: the iterated scan of long manifolds.
-/

open CobordismProgram CobordismProgram.Stages CobordismProgram.Submanifolds HigherBord Set
open Published2.ManifoldSpace
open scoped unitInterval

namespace Published2.Links.ManifoldSpace

/-- The tangent spaces of a translated set are those of the set. -/
theorem tangentSpace_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E)
    (a x : E) : tangentSpace {y | y - a ∈ M} x = tangentSpace M (x - a) := by
  have h (M : Set E) (a x : E) : tangentSpace {y | y - a ∈ M} x ≤ tangentSpace M (x - a) := by
    refine le_sInf ?_
    rintro _ ⟨G, _, _, F, ⟨U, hU, hx, hF, hM, s, hs⟩, rfl⟩
    refine sInf_le ⟨G, _, _, fun y => F (y - a), ⟨(fun y => y - a) ⁻¹' U,
      hU.preimage (by fun_prop), hx, hF.comp (by fun_prop) fun _ hy => hy, ?_, s, ?_⟩, ?_⟩
    · ext y
      exact Set.ext_iff.1 hM (y - a)
    · rwa [fderiv_comp_sub]
    · rw [fderiv_comp_sub]
  refine le_antisymm (h M a x) ?_
  simpa using h {y | y - a ∈ M} (-a) (x - a)

section Member

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ}

/-- The graph of a translated member is the translated graph. -/
theorem graph_translate (a : E) (μ : Member D) :
    graph d (translate a μ) = {z | (z.1 - a, z.2) ∈ graph d μ} := by
  ext z
  exact and_congr_right fun _ => by
    rw [← tangentSpace_translate]
    rfl

theorem graph_emptyMember : graph d (emptyMember D) = ∅ :=
  eq_empty_of_forall_notMem fun _ h => nomatch h.1

/-- **Scanning along a vector.**  At a time between `0` and `1` the scanned member has the graph
translated to the official position on the line, and at the ends the graph is empty. -/
theorem mem_graph_scan {a : E} {u : I} {μ : Member D} {z : E × ValuePlane D d} :
    z ∈ graph d (scan a u μ) ↔ ¬ (u = 0 ∨ u = 1) ∧ (z.1 - position u • a, z.2) ∈ graph d μ := by
  have hu : (u : ℝ) ∈ Ioo 0 1 ↔ ¬ (u = 0 ∨ u = 1) :=
    (and_congr unitInterval.pos_iff_ne_zero unitInterval.lt_one_iff_ne_one).trans not_or.symm
  rw [← hu, scan]
  split_ifs with h
  · rw [graph_translate]
    exact (and_iff_right h).symm
  · simp [graph_emptyMember, h]

end Member

variable {N a k : ℕ}

/-- Translating officially along one more axis. -/
theorem mem_scanned_succ {Y : Type*} (h : a + (k + 1) ≤ N)
    {W : Set (EuclideanSpace ℝ (Fin N) × Y)} {t : Fin (k + 1) → I}
    {z : EuclideanSpace ℝ (Fin N) × Y} :
    z ∈ scanned h W t ↔ ¬ (t (Fin.last k) = 0 ∨ t (Fin.last k) = 1) ∧
      (z.1 - position (t (Fin.last k)) • axis ⟨a + k, h⟩, z.2) ∈
        scanned ((Nat.le_succ _).trans h) W fun i => t i.castSucc := by
  have h1 : displacement h t = displacement ((Nat.le_succ _).trans h) (fun i => t i.castSucc) +
      position (t (Fin.last k)) • axis ⟨a + k, h⟩ := Fin.sum_univ_castSucc _
  have h2 : t ∈ Cube.boundary (Fin (k + 1)) ↔ (fun i => t i.castSucc) ∈ Cube.boundary (Fin k) ∨
      t (Fin.last k) = 0 ∨ t (Fin.last k) = 1 := Fin.exists_fin_succ'
  rw [scanned, Set.mem_ofPred_eq, h1, h2, not_or, and_assoc, and_left_comm,
    sub_add_eq_sub_sub_swap]
  rfl

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- **Scanning along several axes.**  The iterated scan of the proofs, along the axes
`a, …, a + k - 1` in turn, is at each point of the cube the official translate of the submanifold
with its structure, by the point with its coordinates in the opposite order. -/
theorem graph_scanFrom (h : a + k ≤ N) (μ : Member (kind θ N)) (y : Fin k → I) :
    graph d (Collapse.scanFrom θ a k h μ y) = scanned h (graph d μ) fun i => y i.rev := by
  induction k with
  | zero => simp [Collapse.scanFrom, scanned, displacement, Cube.boundary]
  | succ k ih =>
    ext z
    rw [mem_scanned_succ]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [← ih _ fun i => y i.succ]
    exact mem_graph_scan

/-- **The scanning map.**  The official map from the space of the submanifolds with structure in
`ℝ^a × (-1, 1)^(N - a)` to a loop space takes each of them to its iterated scans. -/
theorem scanning_member (h : a + k ≤ N) {P : TopCat.{0}ᵒᵖ}
    (W : (confined ⊤ d a (planeOf (D := kind θ N))).toFunctor.obj P) (p : P.unop) (t : Fin k → I) :
    ((scanning ⊤ d h planeOf).app P W).family.1.member (p, t) =
      graph d (Collapse.scanFrom θ a k h (ofGraph (W.1.member p)) fun i => t i.rev) := by
  rw [graph_scanFrom, graph_ofGraph W.1.isStructuredFamily]
  simp only [Fin.rev_rev]
  rfl

variable (θ) in
/-- The iterated scan of long manifolds, along the axes `1, …, k`, is the one from the axis `1`. -/
theorem scanIter_eq_scanFrom : ∀ (k : ℕ) (h : k < N) (μ : Member (kind θ N)),
    scanIter θ k h μ = Collapse.scanFrom θ 1 k ((Nat.add_comm 1 k).trans_le h) μ
  | 0, _, _ => rfl
  | k + 1, h, μ => by
    have h1 : (⟨k + 1, h⟩ : Fin N) = ⟨1 + k, (Nat.add_comm 1 k).trans_lt h⟩ :=
      Fin.ext (Nat.add_comm k 1)
    exact congrArg₂ (fun i s => FamilyClass.suspend (scan (axis i)) s) h1
      (scanIter_eq_scanFrom k (Nat.lt_of_succ_lt h) μ)

end Published2.Links.ManifoldSpace
