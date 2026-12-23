/-
The letters of the affine nodes and the torus generate the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.Coproduct
import Canon.Lemmas.GarsideBaxter.Loop.Lift
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree

/-!
# The generating weight pair of the Borel algebra

The generators `e_o` of the affine nodes, `e_0` along one path, and the monomials `k^μ` form a
weight pair; they generate the Borel algebra when any two paths give proportional `e_0`.

## Main statements

* `GarsideBaxter.Borel.isWeightPair_node`.
* `GarsideBaxter.Borel.adjoin_node_eq_top`.
* `GarsideBaxter.Borel.node_hom_ext`.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

open Transfer Presentation

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The letters of the affine nodes, `e_0` taken along the path `p`. -/
noncomputable def nodeLetter (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) :
    Option I → borel C q :=
  nodeE C q (eNought C q p)

/-- The weights of the letters of the affine nodes. -/
theorem nodeLetter_mem_adWeight (p : {p : List I × I // IsHighestRootPath C p.1 p.2})
    (o : Option I) :
    (nodeLetter (q := q) p o : QuantumLoop C q) ∈
      adWeight C (qPow C q) (loopK C q) (Loop.affineRoot C o) := by
  obtain ⟨⟨l, j⟩, hp⟩ := p
  cases o with
  | some i => simpa [nodeLetter, nodeE, Loop.affineRoot, QuantumAffine.Borel.e] using
      x_mem_adWeight (C := C) (q := q) 1 i 0
  | none =>
    simp only [nodeLetter, nodeE, eNought]
    rw [eZero, map_mul, toLoop_foldr_wOperator, kTheta_neg_one]
    have := mul_mem_adWeight (lowerWord_mem_adWeight (C := C) (q := q) l j)
      (torus_mem_adWeight (C := C) (q := q) (-pathSum l j))
    rw [add_zero] at this
    rw [Loop.affineRoot, ← hp.2]
    exact this

/-- The letters of the affine nodes and the torus form a weight pair. -/
theorem isWeightPair_node (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) :
    IsWeightPair (fun o μ => (pairQ C q μ (Loop.affineRoot C o) : ℂ)) (nodeLetter (q := q) p)
      (torus C q) where
  g_zero := torus_zero
  g_add μ ν := (torus_mul_torus μ ν).symm
  g_e μ o := Subtype.ext (torus_mul_of_mem (nodeLetter_mem_adWeight p o) μ)

/-- The letters of the affine nodes and the torus generate the Borel algebra. -/
theorem adjoin_node_eq_top (hpath : PathsProportional C q)
    (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) :
    Algebra.adjoin ℂ (Set.range (nodeLetter (q := q) p) ∪ Set.range (torus C q)) = ⊤ := by
  set S := Algebra.adjoin ℂ (Set.range (nodeLetter (q := q) p) ∪ Set.range (torus C q))
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨x, rfl⟩ := generatorHom_surjective C q b
  have hgen : ∀ a, generatorMap C q a ∈ S := by
    rintro (⟨s, i⟩ | i | p')
    · refine Algebra.subset_adjoin (Or.inr ⟨(s : ℤ) • Loop.affineRoot C (some i), ?_⟩)
      exact (nodeK_eq_torus s (some i)).symm
    · exact Algebra.subset_adjoin (Or.inl ⟨some i, rfl⟩)
    · obtain ⟨c, hc⟩ := hpath p.1.1 p.1.2 p'.1.1 p'.1.2 p.2 p'.2
      rw [show generatorMap C q (.inr (.inr p')) = c • nodeLetter p none from Subtype.ext hc]
      exact S.smul_mem (Algebra.subset_adjoin (Or.inl ⟨none, rfl⟩)) c
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact S.algebraMap_mem c
  | grade1 a => rw [generatorHom, FreeAlgebra.lift_ι_apply]; exact hgen a
  | mul a b ha hb => rw [map_mul]; exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)

/-- Algebra maps out of the Borel algebra are determined by the letters and the torus. -/
theorem node_hom_ext (hpath : PathsProportional C q)
    (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) {A : Type*} [Ring A] [Algebra ℂ A]
    {φ ψ : borel C q →ₐ[ℂ] A} (he : ∀ o, φ (nodeLetter p o) = ψ (nodeLetter p o))
    (hg : ∀ μ, φ (torus C q μ) = ψ (torus C q μ)) : φ = ψ :=
  Presentation.algHom_ext (adjoin_node_eq_top hpath p) he hg

end GarsideBaxter.Borel
