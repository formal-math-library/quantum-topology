import Canon.Lemmas.KhovanovRozansky.LinkCube
import Canon.Lemmas.KhovanovRozansky.CircleSplitting

/-!
# The cube of resolutions with the circles as directions, for `n = 2`

For `n = 2` the factorization of a circle without marks is split into two summands of rank one
(`KhovanovRozansky.circleSplitting`), so a circle may be treated like a crossing whose
differential is zero. When a marked oriented diagram has no arcs, which is the case for the
minimal marking of a diagram without end points (`KhovanovRozansky.Marking.arcs_minimal`), the
tensor product of its pieces is therefore split over the cube whose directions are the crossings
followed by the circles without marks
(`KhovanovRozansky.complex.exists_splitting_pieces_loops`): the matrix of the differential is
supported on the edges in the directions of the crossings.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Marking

/-- The minimal marking of a diagram without end points has no arcs: every segment joins two
crossings and carries one mark, and the circles without crossings carry none. -/
theorem arcs_minimal (D : TangleB.PD 0 0) (o : D.Orientation) : (minimal D).arcs o = [] := by
  have hdart : ∀ d : D.Dart, ∃ x, d = Sum.inl x := by
    rintro (x | p)
    · exact ⟨x, rfl⟩
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
  have hat : ∀ d : D.Dart, (minimal D).arcsAt o d = [] := by
    intro d
    unfold arcsAt
    split_ifs with h
    · obtain ⟨x, rfl⟩ := hdart d
      obtain ⟨y, hy⟩ := hdart (D.edge (Sum.inl x))
      have hmarks : (minimal D).marks (Sum.inl x) = 1 := by
        show (if (Sum.inl x : D.Dart).isLeft = true ∧ (D.edge (Sum.inl x)).isLeft = true
          then 1 else 0) = 1
        rw [hy]
        simp
      have hlen : ((minimal D).arcMarks o ⟨Sum.inl x, h⟩).length = 1 := by
        unfold arcMarks
        simp only [hy, List.nil_append, List.append_nil, List.length_ofFn]
        exact hmarks
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 hlen
      rw [hz]
      rfl
    · rfl
  unfold arcs
  have h1 : (allDarts D).flatMap ((minimal D).arcsAt o) = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun d _ => hat d
  have h2 : (List.ofFn ((minimal D).loopArcs o)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
    rfl
  rw [h1, h2]
  rfl

/-- Under the minimal marking no closed component without crossings carries a mark, so all of
them are circles without marks. -/
theorem length_marklessLoops_minimal {a b : ℕ} (D : TangleB.PD a b) :
    (minimal D).marklessLoops.length = D.loops := by
  unfold marklessLoops
  rw [List.filter_eq_self.2 fun l _ => by simp [minimal], List.length_finRange]

end Marking

namespace complex

section zeroEdge

variable {ι : Type} {n : ℕ} {w₀ w₀' : MvPolynomial ι ℚ} {A : GradedFactorization ι n w₀}
  {B : GradedFactorization ι n w₀'} {E : A.carrier →ₗ[MvPolynomial ι ℚ] B.carrier}
  {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)}
  {P P' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
  {F : P.2.carrier →ₗ[MvPolynomial ι ℚ] P'.2.carrier}

/-- An edge that is built from the zero map is the zero map. -/
theorem IsNestedEdge.eq_zero (h : IsNestedEdge E l l' P P' F) (hE : E = 0) : F = 0 := by
  subst hE
  induction h with
  | single => rfl
  | head r hr => exact TensorProduct.map_zero_left _
  | cons M _ ih =>
    rw [ih]
    exact TensorProduct.map_zero_right _
  | neg _ ih => rw [ih, neg_zero]

end zeroEdge

variable {a b : ℕ}

/-- The two-term pieces of a marked oriented diagram for `n = 2`: the complexes of the
crossings, each split into its two terms, followed by one copy of the factorization of a circle
for every closed component without crossings and without marks, split into its two summands of
rank one. -/
noncomputable def loopCube (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) :
    Fin (D.numCrossings + m.marklessLoops.length) →
      Σ P : Piece (m.Mark o) 2, Splitting P.2 Bool :=
  Fin.addCases (crossingCube 2 D o m)
    fun _ => ⟨Piece.ofFactorization (loopFactor (m.Mark o) 2), circleSplitting (m.Mark o)⟩

/-- In the direction of a crossing the two-term piece is the complex of the crossing. -/
@[simp]
theorem loopCube_castAdd (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (c : Fin D.numCrossings) :
    loopCube D o m (Fin.castAdd m.marklessLoops.length c) = crossingCube 2 D o m c :=
  Fin.addCases_left c

/-- In the direction of a circle the two-term piece is the split factorization of a circle. -/
@[simp]
theorem loopCube_natAdd (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (j : Fin m.marklessLoops.length) :
    loopCube D o m (Fin.natAdd D.numCrossings j)
      = ⟨Piece.ofFactorization (loopFactor (m.Mark o) 2), circleSplitting (m.Mark o)⟩ :=
  Fin.addCases_right j

/-- The cube of resolutions of a marked oriented diagram without arcs, for `n = 2`, with the
circles as directions: the tensor product of the pieces is split over the cube whose directions
are the crossings followed by the closed components without crossings and without marks. The
degree of a vertex is the sum of the degrees of the chosen terms of the crossings; the summand
at a vertex is the tensor product of one term of the complex of each crossing and of one
summand of rank one of each circle; the matrix of the differential vanishes unless its target
is obtained from its source by one step in the direction of a crossing, and there it is, up to
sign, the differential of the complex of that crossing tensored with identities. -/
theorem exists_splitting_pieces_loops (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (harcs : m.arcs o = []) :
    ∃ S : Splitting (Piece.tensorList (pieces 2 D o m)).2
        (Fin (D.numCrossings + m.marklessLoops.length) → Bool),
      (∀ t, S.deg t = ∑ c : Fin D.numCrossings,
        (crossingCube 2 D o m c).2.deg (t (Fin.castAdd _ c))) ∧
      (∀ t, (⟨_, S.obj t⟩ : Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w)
        = nestedTensor (vertexList [] (loopCube D o m) t)) ∧
      (∀ t t', (∀ c : Fin D.numCrossings, t (Fin.castAdd _ c) = false →
          t' ≠ Function.update t (Fin.castAdd _ c) true) → S.mat t t' = 0) ∧
      ∀ t (c : Fin D.numCrossings), t (Fin.castAdd _ c) = false →
        IsNestedEdge ((crossingCube 2 D o m c).2.mat false true).1
          (vertexList [] (loopCube D o m) t)
          (vertexList [] (loopCube D o m) (Function.update t (Fin.castAdd _ c) true))
          ⟨_, S.obj t⟩ ⟨_, S.obj (Function.update t (Fin.castAdd _ c) true)⟩
          (S.mat t (Function.update t (Fin.castAdd _ c) true)).1 := by
  have hmat : ∀ i, ∀ b b' : Bool, ¬(b = false ∧ b' = true) →
      (loopCube D o m i).2.mat b b' = 0 := by
    intro i
    induction i using Fin.addCases with
    | left c =>
      rw [loopCube_castAdd]
      exact fun b b' hb => crossingSplitting_mat_of_ne 2 _ _ _ _ _ hb
    | right j =>
      rw [loopCube_natAdd]
      exact fun b b' _ => circleSplitting_mat b b'
  have hL : pieces 2 D o m = List.ofFn (fun i => (loopCube D o m i).1) ++
      ([] : List (Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) 2 w)).map
        (fun q => Piece.ofFactorization q.2) := by
    unfold pieces
    rw [harcs, List.map_nil, List.append_nil, List.map_nil, List.append_nil, List.ofFn_add]
    congr 1
    · refine congrArg List.ofFn (funext fun c => ?_)
      show crossingPiece 2 D o m c = (loopCube D o m (Fin.castAdd _ c)).1
      rw [loopCube_castAdd]
      rfl
    · rw [List.map_const', ← List.ofFn_const]
      refine congrArg List.ofFn (funext fun j => ?_)
      show _ = (loopCube D o m (Fin.natAdd _ j)).1
      rw [loopCube_natAdd]
  obtain ⟨S, hdeg, hobj, hzero, hedge⟩ := exists_splitting_cube [] _ (loopCube D o m) hmat
    (pieces 2 D o m) hL
  refine ⟨S, fun t => ?_, hobj, fun t t' H => ?_, fun t c ht => ?_⟩
  · rw [hdeg, Fin.sum_univ_add]
    have h0 : ∑ j : Fin m.marklessLoops.length,
        (loopCube D o m (Fin.natAdd D.numCrossings j)).2.deg (t (Fin.natAdd D.numCrossings j))
          = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [loopCube_natAdd]
      exact circleSplitting_deg _
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun c _ => by rw [loopCube_castAdd]
  · by_cases hall : ∀ i, t i = false → t' ≠ Function.update t i true
    · exact hzero t t' hall
    · simp only [not_forall, ne_eq, not_not, exists_prop] at hall
      obtain ⟨i, hti, rfl⟩ := hall
      induction i using Fin.addCases with
      | left c => exact absurd rfl (H c hti)
      | right j =>
        have key : ∀ X : Σ P : Piece (m.Mark o) 2, Splitting P.2 Bool,
            X = ⟨Piece.ofFactorization (loopFactor (m.Mark o) 2),
              circleSplitting (m.Mark o)⟩ → (X.2.mat false true).1 = 0 := by
          rintro _ rfl
          rw [circleSplitting_mat]
          rfl
        exact Subtype.ext ((hedge t _ hti).eq_zero (key _ (loopCube_natAdd D o m j)))
  · have h := hedge t (Fin.castAdd _ c) ht
    rw [loopCube_castAdd] at h
    exact h

end complex

end KhovanovRozansky
