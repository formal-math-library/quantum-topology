import Canon.KhovanovRozansky.ClosedGraph
import Canon.Lemmas.KhovanovRozansky.TwoStep

/-!
# The factorization of a closed graph in Koszul form

The factorization of a wide edge is of Koszul type for the pairs `(u₁, x₁ + x₂ - x₃ - x₄)` and
`(u₂, x₁ x₂ - x₃ x₄)`, and the factorization of an arc for the pair `(π_{ij}, xᵢ - xⱼ)`.  So the
tensor product of the factorizations of a list of wide edges and a list of arcs is in Koszul form
over the polynomial ring, for the list of all these pairs, whatever their flags are.
-/

open MatrixFactorization MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The Koszul pairs, with flags, of a list of wide edges and a list of arcs: for every wide edge
the pairs `(u₁, x₁ + x₂ - x₃ - x₄)` and `(u₂, x₁ x₂ - x₃ x₄)`, for every arc the pair
`(π_{ij}, xᵢ - xⱼ)`. -/
noncomputable def koszulPairs (n : ℕ) (wide : List (Fin 4 → ι)) (arcs : List (ι × ι))
    (fA fB : (Fin 4 → ι) → Bool) (fa : ι × ι → Bool) :
    List (MvPolynomial ι ℚ × MvPolynomial ι ℚ × Bool) :=
  wide.flatMap (fun t =>
    [(wideEdgeU₁ n (MvPolynomial.X (t 0)) (MvPolynomial.X (t 1)) (MvPolynomial.X (t 2))
        (MvPolynomial.X (t 3)),
      MvPolynomial.X (t 0) + MvPolynomial.X (t 1) - MvPolynomial.X (t 2) - MvPolynomial.X (t 3),
      fA t),
     (wideEdgeU₂ n (MvPolynomial.X (t 0)) (MvPolynomial.X (t 1)) (MvPolynomial.X (t 2))
        (MvPolynomial.X (t 3)),
      MvPolynomial.X (t 0) * MvPolynomial.X (t 1) - MvPolynomial.X (t 2) * MvPolynomial.X (t 3),
      fB t)]) ++
    arcs.map fun a =>
      (arcPoly n (MvPolynomial.X a.1) (MvPolynomial.X a.2),
        MvPolynomial.X a.1 - MvPolynomial.X a.2, fa a)

/-- The parity of the summand selected by the flags: the number of wide edges with different
flags plus the number of arcs with a set flag. -/
def flagParity (wide : List (Fin 4 → ι)) (arcs : List (ι × ι)) (fA fB : (Fin 4 → ι) → Bool)
    (fa : ι × ι → Bool) : ℕ :=
  (wide.map fun t => if fA t = fB t then 0 else 1).sum
    + (arcs.map fun a => if fa a then 1 else 0).sum

/-- The degree of the summand selected by the flags: the sum of the degrees of the basis elements
that the flags select in the factorizations of the wide edges and of the arcs. -/
def flagDegree (n : ℕ) (wide : List (Fin 4 → ι)) (arcs : List (ι × ι))
    (fA fB : (Fin 4 → ι) → Bool) (fa : ι × ι → Bool) : ℤ :=
  (wide.map fun t =>
      Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] (twoStepSel (fA t) (fB t)) + -1).sum
    + (arcs.map fun a => if fa a then 1 - (n : ℤ) else 0).sum

/-- The factorizations of a list of wide edges followed by those of a list of arcs. -/
noncomputable def graphPieces (n : ℕ) (wide : List (Fin 4 → ι)) (arcs : List (ι × ι)) :
    List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :=
  (wide.map fun t => ⟨_, resolutionOne n (t 0) (t 1) (t 2) (t 3)⟩) ++
    arcs.map fun a => ⟨_, arcFactorizationB n a.1 a.2⟩

/-- The tensor product of the factorizations of a list of wide edges and a list of arcs is in
Koszul form over the polynomial ring, for the list of their pairs and any flags; the generator of
the summand selected by the flags has the parity `flagParity` and the degree `flagDegree`. -/
theorem exists_isKoszulOver_tensorList (n : ℕ) (wide : List (Fin 4 → ι)) (arcs : List (ι × ι))
    (fA fB : (Fin 4 → ι) → Bool) (fa : ι × ι → Bool) :
    ∃ emb : (zeroDifferential ι n Unit (fun _ => 0) fun _ => 0).Gen →
        (tensorList n (graphPieces n wide arcs)).Gen,
      IsKoszulOver (tensorList n (graphPieces n wide arcs))
        (zeroDifferential ι n Unit (fun _ => 0) (fun _ => 0))
        (koszulPairs n wide arcs fA fB fa) emb ∧
      (tensorList n (graphPieces n wide arcs)).parity (emb ())
        = (flagParity wide arcs fA fB fa : ZMod 2) ∧
      (tensorList n (graphPieces n wide arcs)).deg (emb ())
        = flagDegree n wide arcs fA fB fa := by
  induction wide with
  | nil =>
    induction arcs with
    | nil =>
      exact ⟨id, isKoszulOver_self _ fun _ => rfl, by simp [flagParity]; rfl,
        by simp [flagDegree]; rfl⟩
    | cons a arcs ih =>
      obtain ⟨emb, hK, hp, hd⟩ := ih
      refine ⟨_, (isOneStep_arcFactorization n a.1 a.2).isKoszulOver_tensor hK (fa a), ?_, ?_⟩
      · refine (congrArg (fun z : ZMod 2 =>
          (arcFactorizationB n a.1 a.2).parity (id (bif fa a then 1 else 0 : Fin 2)) + z) hp).trans
            ?_
        simp only [flagParity, List.map_nil, List.sum_nil, zero_add, List.map_cons,
          List.sum_cons, Nat.cast_add]
        congr 1
        cases fa a <;> rfl
      · refine (congrArg (fun z : ℤ =>
          (arcFactorizationB n a.1 a.2).deg (id (bif fa a then 1 else 0 : Fin 2)) + z) hd).trans ?_
        simp only [flagDegree, List.map_nil, List.sum_nil, zero_add, List.map_cons,
          List.sum_cons]
        congr 1
        cases fa a
        · rfl
        · show (if (1 : Fin 2) = 0 then (0 : ℤ) else (n : ℤ) + 1 - 2 * n) = _
          rw [if_neg (by decide), if_pos rfl]
          ring
  | cons t wide ih =>
    obtain ⟨emb, hK, hp, hd⟩ := ih
    refine ⟨_, (isTwoStep_resolutionOne n (t 0) (t 1) (t 2) (t 3)).isKoszulOver_tensor hK (fA t)
      (fB t), ?_, ?_⟩
    · refine (congrArg (fun z : ZMod 2 =>
        (resolutionOne n (t 0) (t 1) (t 2) (t 3)).parity (id (twoStepSel (fA t) (fB t))) + z)
          hp).trans ?_
      simp only [flagParity, List.map_cons, List.sum_cons, Nat.cast_add]
      rw [add_assoc]
      congr 1
      cases fA t <;> cases fB t <;> rfl
    · refine (congrArg (fun z : ℤ =>
        (resolutionOne n (t 0) (t 1) (t 2) (t 3)).deg (id (twoStepSel (fA t) (fB t))) + z)
          hd).trans ?_
      simp only [flagDegree, List.map_cons, List.sum_cons]
      rw [add_assoc]
      rfl

end KhovanovRozansky
