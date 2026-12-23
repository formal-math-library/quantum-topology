/-
Contractions along a chord word and the tensor of a chord diagram.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.UniversalWeight
import Canon.LieSuper.DiagramTensor
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction

/-!
# Contractions along a chord word

A word in which every letter occurs twice is a chord diagram with numbered end points, that is a
Jacobi diagram with numbered legs and no trivalent vertices.  `Canon.FiniteType.contract` pairs a
multilinear form with the tensor of this diagram.  The tensor is the official one,
`LieSuperalgebraB.diagramTensor`.

## Main results

* `Published2.Links.SuperLie.contract_eq_sum_diagramTensor`: for every metrized Lie superalgebra.
* `Published2.Links.SuperLie.exists_isMetrized`: every super vector space with a suitable form is
  one, with zero bracket.
-/

noncomputable section

namespace Published2.Links.SuperLie

open Canon.FiniteType (SuperGrading contract contractInBasis IsChordWord)

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {α : Type*} [DecidableEq α] {m : ℕ}
  {w : Fin m → α}

/-- The chord diagram of a word: two places are joined if they carry the same letter. -/
def chordGraph (hw : IsChordWord w) : Jacobi.Diagram (Fin 0) (Fin m) :=
  have hp : ∀ i, (hw (hw i).choose).choose = i := fun i =>
    ((hw (hw i).choose).choose_spec.2 i
      ⟨(hw i).choose_spec.1.1.symm, (hw i).choose_spec.1.2.symm⟩).symm
  { pair := (Equiv.refl _).sumCongr ⟨fun i => (hw i).choose, fun i => (hw i).choose, hp, hp⟩
    pair_pair := by
      rintro (⟨v, -⟩ | i)
      · exact v.elim0
      · exact congrArg Sum.inr (hp i)
    pair_ne := by
      rintro (⟨v, -⟩ | i)
      · exact v.elim0
      · exact fun h => (hw i).choose_spec.1.1 (Sum.inr_injective h) }

omit [DecidableEq α] in
/-- Two places are joined in the chord diagram exactly if they are different and carry the same
letter. -/
theorem pair_chordGraph_iff (hw : IsChordWord w) (i j : Fin m) :
    (chordGraph hw).pair (Sum.inr i) = Sum.inr j ↔ j ≠ i ∧ w j = w i := by
  refine Sum.inr_injective.eq_iff.trans ⟨?_, fun h => ((hw i).choose_spec.2 j h).symm⟩
  rintro rfl
  exact (hw i).choose_spec.1

/-- **The contraction is the pairing with the tensor of the chord diagram.**  For every metrized Lie
superalgebra `g` of finite dimension, every word `w` in which each letter occurs twice and every
multilinear form `F`, the contraction of `F` along `w` is the sum, over the basis tensors of any
homogeneous basis, of the coefficient of the tensor of the chord diagram of `w` times the value of
`F`. -/
theorem contract_eq_sum_diagramTensor [FiniteDimensional K L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hw : IsChordWord w) (F : MultilinearMap K (fun _ : Fin m => L) K) :
    contract ⟨g.part, g.isCompl⟩ B w F =
      ∑ a : Fin m → ι, g.diagramTensor K B b m (Jacobi.Space.of K 0 (chordGraph hw)) a *
        F fun i => b.basis (a i) := by
  have hb : Canon.FiniteType.IsHomogeneousBasis ⟨g.part, g.isCompl⟩ b.basis b.degree := b.mem_part
  rw [← Canon.FiniteType.contractInBasis_eq_contract hb h.nondegenerate hw, contractInBasis]
  refine Finset.sum_congr rfl fun a _ => congrArg (· * _) ?_
  have hπ : ∀ i j, LieSuper.legPerm (chordGraph hw) i = j ↔ j ≠ i ∧ w j = w i := fun i j => by
    rw [← pair_chordGraph_iff hw i j, LieSuper.pair_inr_eq, Sum.inr_injective.eq_iff]
  have key := Jacobi.Diagram.edgeWeight_eq_crossSign_mul Fin.val_injective
    (LieSuper.legPerm (chordGraph hw)) (LieSuper.legPerm_legPerm _) (LieSuper.legPerm_ne _) b.degree
    (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j)
    (fun i j hij => LieSuperalgebraB.casimirMatrix_eq_zero h b.mem_part
      (h.isUnit_det_toMatrix b.basis) hij) a
  rw [LieSuperalgebraB.diagramTensor, dif_pos h, Jacobi.Space.lift_of,
    LieSuper.tensorCoeff_eq_edgeWeight, key, crossingSign_eq_crossSign K hπ,
    prod_chordEnds hπ fun x y => (LinearMap.BilinForm.toMatrix b.basis B)⁻¹ (a x) (a y)]
  rfl

/-- **Every super vector space with a suitable form is a metrized Lie superalgebra**, with zero
bracket.  So `contract_eq_sum_diagramTensor` covers every non-degenerate form for which the even and
the odd part are orthogonal and which is symmetric in the graded sense. -/
theorem exists_isMetrized (G : SuperGrading K L) {B : LinearMap.BilinForm K L}
    (hn : B.Nondegenerate) (he : ∀ x ∈ G.part 0, ∀ y ∈ G.part 1, B x y = 0 ∧ B y x = 0)
    (hs : ∀ (i j : ZMod 2) (x y : L), x ∈ G.part i → y ∈ G.part j →
      B x y = (-1 : K) ^ (i.val * j.val) * B y x) :
    ∃ g : LieSuperalgebraB K L, (⟨g.part, g.isCompl⟩ : SuperGrading K L) = G ∧ g.IsMetrized B :=
  ⟨{  part := G.part
      isCompl := G.isCompl
      bracket := 0
      bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
      bracket_skew := by simp
      jacobi := by simp }, rfl, ⟨hn, he, hs, fun x y z => by simp⟩⟩

end Published2.Links.SuperLie
