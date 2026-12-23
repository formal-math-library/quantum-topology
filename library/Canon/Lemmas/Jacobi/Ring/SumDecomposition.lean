/-
Ways to see a diagram as placed pieces next to a diagram of one line.
-/
import Canon.Lemmas.Jacobi.Ring.SumTerm

/-!
# Decompositions

A decomposition of a named diagram is a list of pieces and a diagram of one line with strands for
its legs, whose union is the diagram after their vertices and legs are numbered.  The limit of an
integral is the sum of their weights, each divided by the number of numberings of the parts.

## Main definitions

* `Jacobi.ThinRing.Decomposition`, `Jacobi.ThinRing.decompositions`

## Main results

* `Jacobi.ThinRing.mem_decompositions`
* `Jacobi.ThinRing.placedSum_eq_sum`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram NamingOrbits Invariance

variable {n t s : ℕ}

/-- Pieces and a diagram of one line with strands, and numberings of their vertices and legs. -/
structure Decomposition (n t s : ℕ) where
  /-- The pieces. -/
  pieces : List (Piece n)
  /-- The number of the vertices of the diagram of one line. -/
  verts : ℕ
  /-- The number of its legs. -/
  legs : ℕ
  /-- The diagram of one line. -/
  rest : Diagram (Fin verts) (Fin legs)
  linked : rest.IsLegLinked
  /-- The numbers of all vertices. -/
  vertexEquiv : (pieceLine pieces).V ⊕ Fin verts ≃ Fin t
  /-- The strands of its legs. -/
  colour : Fin legs → Fin n
  /-- The numbers of all legs. -/
  legEquiv : (pieceLine pieces).L ⊕ Fin legs ≃ Fin s

namespace Decomposition

variable (δ : Decomposition n t s)

/-- The union with the numbers. -/
def assembled : Diagram (Fin t) (Fin s) :=
  assemble δ.pieces (δ.rest.toTangleDiagram δ.linked) δ.vertexEquiv δ.legEquiv

/-- The number of numberings of the vertices of the parts. -/
def multiplicity : ℝ :=
  (δ.pieces.map fun P => (P.t.factorial : ℝ)).prod * δ.verts.factorial

variable {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
  {Y : ℕ → ℕ → Type*} [∀ t s, MeasureSpace (Y t s)]
  (g π : ∀ P, X P → ℝ) (a b : ℝ) (key : ∀ t s, Y t s → Fin s → ℝ)
  (F : ∀ t s, Diagram (Fin t) (Fin s) → Y t s → ℝ) (R : ∀ t s, Set (Y t s))
  (o : List (Fin n))

/-- The weight of a decomposition. -/
def weight : ℝ :=
  placedWeight g π δ.pieces (δ.rest.toTangleDiagram δ.linked) (key _ _) (F _ _ δ.rest) (R _ _) a b o
    δ.colour δ.legEquiv

end Decomposition

open Classical in
/-- The decompositions of degree `m` of a named diagram. -/
def decompositions (n m : ℕ) {t s : ℕ} (D : Diagram (Fin t) (Fin s)) :
    Finset (Decomposition n t s) :=
  (Finset.antidiagonal m).biUnion fun p => (finite_pieceLists (n := n) p.1).toFinset.biUnion fun Q =>
    (Finset.range (2 * p.2 + 1)).biUnion fun sM => (loopFree (2 * p.2 - sM) sM).biUnion fun M =>
      if hM : M.IsLegLinked then
        (Finset.univ.filter fun e : (((pieceLine Q).stack (M.toTangleDiagram hM)).V ≃ Fin t) ×
            (Fin sM → Fin n) × (((pieceLine Q).stack (M.toTangleDiagram hM)).L ≃ Fin s) =>
          assemble Q (M.toTangleDiagram hM) e.1 e.2.2 = D).image
          fun e => ⟨Q, _, sM, M, hM, e.1, e.2.1, e.2.2⟩
      else ∅

/-- The decompositions are those that assemble to the diagram. -/
theorem mem_decompositions {m : ℕ} {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    (hm : t + s = 2 * m) {δ : Decomposition n t s} :
    δ ∈ decompositions n m D ↔ δ.assembled = D := by
  classical
  simp only [decompositions, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, -, Q, -, sM, -, M, -, h⟩
    split_ifs at h with hM
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp he).2
    · exact absurd h (Finset.notMem_empty δ)
  · intro h
    obtain ⟨Q, v, l, M, hM, eV, f, eL⟩ := δ
    obtain ⟨hV, hVL⟩ := card_pieceLine Q
    have ht : Fintype.card (pieceLine Q).V + v = t :=
      ((congrArg₂ (· + ·) rfl (Fintype.card_fin v).symm).trans Fintype.card_sum.symm).trans
        ((Fintype.card_congr eV).trans (Fintype.card_fin t))
    have hs : Fintype.card (pieceLine Q).L + l = s :=
      ((congrArg₂ (· + ·) rfl (Fintype.card_fin l).symm).trans Fintype.card_sum.symm).trans
        ((Fintype.card_congr eL).trans (Fintype.card_fin s))
    set i := (Q.map Piece.degree).sum with hi
    obtain ⟨j, hj⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
    obtain rfl : v = 2 * j - l := by omega
    refine ⟨(i, j), Finset.mem_antidiagonal.mpr hj.symm, Q, by simp [hi], l,
      Finset.mem_range.mpr (by omega), M, ?_, ?_⟩
    · rw [← h] at hD
      exact mem_loopFree.mpr (isLoopFree_sum_iff.mp
        ((isLoopFree_rename_iff eV eL _).mp hD)).2
    · rw [dif_pos hM]
      exact Finset.mem_image.mpr ⟨(eV, f, eL), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

variable {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
  {Y : ℕ → ℕ → Type*} [∀ t s, MeasureSpace (Y t s)]
  (g π : ∀ P, X P → ℝ) (a b : ℝ) (key : ∀ t s, Y t s → Fin s → ℝ)
  (F : ∀ t s, Diagram (Fin t) (Fin s) → Y t s → ℝ) (R : ∀ t s, Set (Y t s))
  (o : List (Fin n))

/-- **The limit of an integral as a sum over decompositions.** -/
theorem placedSum_eq_sum (m : ℕ) (D : Diagram (Fin t) (Fin s)) :
    placedSum g π a b key F R o m D =
      ∑ δ ∈ decompositions n m D, δ.multiplicity⁻¹ * δ.weight g π a b key F R o := by
  classical
  rw [decompositions, Finset.sum_biUnion]
  swap
  · intro p hp p' hp' hne
    refine Finset.disjoint_left.mpr fun δ h h' => hne ?_
    simp only [Finset.mem_biUnion] at h h'
    obtain ⟨Q, hQ, sM, -, M, -, h⟩ := h
    obtain ⟨Q', hQ', sM', -, M', -, h'⟩ := h'
    split_ifs at h with hM <;> [skip; exact absurd h (Finset.notMem_empty δ)]
    split_ifs at h' with hM' <;> [skip; exact absurd h' (Finset.notMem_empty δ)]
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e', -, he'⟩ := Finset.mem_image.mp h'
    have hQQ : Q' = Q := congrArg Decomposition.pieces he'
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hQQ] at hQ hQ'
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hp'
    exact Prod.ext (hQ.symm.trans hQ') (by omega)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_biUnion]
  swap
  · intro Q _ Q' _ hne
    refine Finset.disjoint_left.mpr fun δ h h' => hne ?_
    simp only [Finset.mem_biUnion] at h h'
    obtain ⟨sM, -, M, -, h⟩ := h
    obtain ⟨sM', -, M', -, h'⟩ := h'
    split_ifs at h with hM <;> [skip; exact absurd h (Finset.notMem_empty δ)]
    split_ifs at h' with hM' <;> [skip; exact absurd h' (Finset.notMem_empty δ)]
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e', -, he'⟩ := Finset.mem_image.mp h'
    exact (congrArg Decomposition.pieces he').symm
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_biUnion]
  swap
  · intro sM _ sM' _ hne
    refine Finset.disjoint_left.mpr fun δ h h' => hne ?_
    simp only [Finset.mem_biUnion] at h h'
    obtain ⟨M, -, h⟩ := h
    obtain ⟨M', -, h'⟩ := h'
    split_ifs at h with hM <;> [skip; exact absurd h (Finset.notMem_empty δ)]
    split_ifs at h' with hM' <;> [skip; exact absurd h' (Finset.notMem_empty δ)]
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e', -, he'⟩ := Finset.mem_image.mp h'
    exact (congrArg Decomposition.legs he').symm
  refine Finset.sum_congr rfl fun sM _ => ?_
  rw [Finset.sum_biUnion]
  swap
  · intro M _ M' _ hne
    refine Finset.disjoint_left.mpr fun δ h h' => hne ?_
    beta_reduce at h h'
    split_ifs at h with hM <;> [skip; exact absurd h (Finset.notMem_empty δ)]
    split_ifs at h' with hM' <;> [skip; exact absurd h' (Finset.notMem_empty δ)]
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨e', -, he'⟩ := Finset.mem_image.mp h'
    injection he' with _ _ _ hMM
    exact hMM.symm
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hM : M.IsLegLinked
  · simp only [dif_pos hM]
    rw [Finset.sum_image, Finset.sum_filter, Fintype.sum_prod_type]
    · simp only [Fintype.sum_prod_type]
      rfl
    · intro e _ e' _ he
      injection he with _ _ _ _ h1 h2 h3
      exact Prod.ext h1 (Prod.ext h2 h3)
  · simp only [dif_neg hM, Finset.sum_empty]

end Jacobi.ThinRing

end
