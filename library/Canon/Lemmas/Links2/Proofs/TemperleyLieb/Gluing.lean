import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixReduction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Canon.Published2.TemperleyLieb.Gluing

/-!
# Matchings glued from two reductions

The proofs split a matching of two blocks of strands into two reductions: in each block some strands
are paired, and the kept ones run across in their order. A reduction is an official half-diagram
whose defects are the kept strands, and a matching consists of two reductions exactly if it is the
official gluing of the two half-diagrams.

## Main definitions and results

* `Published2.Links.TemperleyLieb.halfDiagram`: the half-diagram of a reduction.
* `Published2.Links.TemperleyLieb.glues_iff_isGluing`: the two ways of gluing agree.
-/

noncomputable section

open Canon Canon.PlanarMatching Sum

namespace Published2.Links.TemperleyLieb

variable {a b k : ℕ}

/-- The half-diagram of a reduction: its arcs join the paired strands, and its defects are the kept
strands. -/
def halfDiagram (R : BlockReduction a k) : _root_.TemperleyLieb.HalfDiagram a where
  pair := R.pair
  pair_pair := R.pair_involutive
  noncrossing i j hij hj := by
    have h1 := R.not_interleaved i j
    have h2 := R.not_interleaved (R.pair j) i
    have h3 : R.pair j ≠ R.pair i := fun h => hij.ne' (R.pair_involutive.injective h)
    have h4 : R.pair j ≠ i := fun h => hj.ne (by rw [← h, R.pair_involutive])
    rw [R.pair_involutive] at h2
    omega
  defect_exposed i j hij hj h := by
    obtain ⟨l, rfl⟩ := (R.pair_eq_self_iff j).1 h
    exact R.not_covered i l ⟨hij, hj⟩

/-- The defects of the half-diagram are the kept strands. -/
theorem coe_defects_halfDiagram (R : BlockReduction a k) :
    ((halfDiagram R).defects : Set (Fin a)) = Set.range R.kept := by
  ext i
  simp [_root_.TemperleyLieb.HalfDiagram.defects, halfDiagram, R.pair_eq_self_iff]

private theorem blockRow_eq_rightPlace : blockRow a b = rightPlace a b := by
  refine Equiv.ext fun x => Fin.ext ?_
  rcases x with i | j
  · rw [blockRow_inl_val, rightPlace_inl]
  · rw [blockRow_inr_val, rightPlace_inr]

private theorem isGluing_of_glues {R : BlockReduction a k} {S : BlockReduction b k}
    {D : PlanarMatching a b} (h : Glues R S (rightBend D)) :
    Published2.TemperleyLieb.IsGluing (halfDiagram S) (halfDiagram R) (matchingEquiv a b D) := by
  have key : ∀ x y, rowMap (rightBend D) (blockRow a b x) = blockRow a b y → D.partner x = y :=
    fun x y hxy => by
      rw [blockRow_eq_rightPlace, rowMap_rightBend] at hxy
      exact (rightPlace a b).injective hxy
  constructor
  · funext j
    change Sum.elim (fun _ => j) (fun j' => j') (D.partner (inr j)) = S.pair j
    by_cases hj : S.pair j = j
    · obtain ⟨l, rfl⟩ := (S.pair_eq_self_iff j).1 hj
      rw [key _ _ (h.rowMap_kept' l), hj]
      rfl
    · rw [key _ _ (h.rowMap_right j hj)]
      rfl
  · funext i
    change Sum.elim (fun _ => i) (fun i' => i') (D.partner (inl i)).swap = R.pair i
    by_cases hi : R.pair i = i
    · obtain ⟨l, rfl⟩ := (R.pair_eq_self_iff i).1 hi
      rw [key _ _ (h.rowMap_kept l), hi]
      rfl
    · rw [key _ _ (h.rowMap_left i hi)]
      rfl

private theorem eq_of_pair_eq {k' : ℕ} {R : BlockReduction a k} {R' : BlockReduction a k'}
    (h : R.pair = R'.pair) : k = k' ∧ HEq R R' := by
  have hr : Set.range R.kept = Set.range R'.kept := Set.ext fun i =>
    (R.pair_eq_self_iff i).symm.trans (h ▸ R'.pair_eq_self_iff i)
  have hk : k = k' := by
    have := congrArg Set.ncard hr
    rwa [Set.ncard_range_of_injective R.kept_strictMono.injective,
      Set.ncard_range_of_injective R'.kept_strictMono.injective, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at this
  subst hk
  exact ⟨rfl, heq_of_eq
    (BlockReduction.ext h ((R.kept_strictMono.range_inj R'.kept_strictMono).1 hr))⟩

/-- For all reductions of two blocks of strands to equally many strands and every planar matching,
the matching of the row in which the bottom points come first and the top points follow in reverse
order consists of the two reductions exactly if the diagram of the matching is the official gluing
of the two half-diagrams. -/
theorem glues_iff_isGluing (R : BlockReduction a k) (S : BlockReduction b k)
    (D : PlanarMatching a b) : Glues R S (rightBend D) ↔
      Published2.TemperleyLieb.IsGluing (halfDiagram S) (halfDiagram R) (matchingEquiv a b D) := by
  refine ⟨isGluing_of_glues, fun h => ?_⟩
  obtain ⟨k', R', S', h'⟩ := exists_reductions (rightBend D)
  have h'' := isGluing_of_glues h'
  obtain ⟨rfl, hR⟩ := eq_of_pair_eq (R := R') (R' := R) (h''.2.symm.trans h.2)
  obtain ⟨-, hS⟩ := eq_of_pair_eq (R := S') (R' := S) (h''.1.symm.trans h.1)
  rwa [eq_of_heq hR, eq_of_heq hS] at h'

end Published2.Links.TemperleyLieb
