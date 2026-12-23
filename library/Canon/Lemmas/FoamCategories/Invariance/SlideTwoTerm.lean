/-
The two-term complex of a half slide without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Rickard.Terms
import Mathlib.Algebra.Homology.Double

/-!
# The two-term complex of a half slide

For neighbouring nodes `i`, `j` a thin strand `E_j` slides through the Rickard complex of `i`
into the crossing `E_j E_i ⟶ E_i E_j` (`FoamCat.killedCross`), seen as a complex in two
neighbouring degrees (`FoamCat.slideTwoTerm`).

## Main definitions

* `FoamCat.killedCross`, `FoamCat.slideTwoTerm`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ} (i j : Fin (m - 1)) (mu mu' : Fin m → ℤ)

/-- `E_i E_j` leads where `E_j E_i` does. -/
theorem wordAct_swap_pair (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu') :
    wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] mu = mu' := by
  rw [← hw]
  simp [act, add_assoc, add_comm (glRoot m i)]

/-- The crossing of neighbouring strands has degree one. -/
theorem gen_cross_mem_homogeneousPart_gl (hij : (glCartan m).cartan j i = -1) :
    (gen k (glRoot m) mu [] (Gen.cross j i) [] :
        PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen _ _))) ∈
      PreCell.homogeneousPart k (Gen.deg (glCartan m) (ReductiveDatum.gl m).coroot
        (leftDeg (glCartan m) (ReductiveDatum.gl m).coroot)) 1 := by
  refine mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) ?_
  simp [Gen.cross, Gen.deg, hij]
  rfl

variable (n) in
/-- The crossing of `E_j E_i` to `E_i E_j` without unbounded weights. -/
def killedCross (hij : (glCartan m).cartan j i = -1)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu') (t : ℤ) :
    killedWord (k := k) n [((1 : ℤˣ), j), (1, i)] mu mu' hw t ⟶
      killedWord n [((1 : ℤˣ), i), (1, j)] mu mu' (wordAct_swap_pair i j mu mu' hw) (t - 1) :=
  (toKilled (k := k) n mu mu').map
    (idemMap (B := CategorifiedGl.Diagrams k m)
      (cell (homMk _ hw) (homMk _ (wordAct_swap_pair i j mu mu' hw))
        (gen k (glRoot m) mu [] (Gen.cross j i) [])
        (gen_cross_mem_cells (k := k) (α := glRoot m) mu [] j i []))
      (Grading.mem_of_eq (sub_sub_cancel t 1).symm
        (show _ ∈ (U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
            (glCartan m) (fun a b => (ReductiveDatum.gl m).coroot_root a b) (fun a => glQ_self k a)
            (glQ_isWeightedHomogeneous k)).deg _ _ 1 from
          mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart_gl i j mu hij)))
      ((Category.id_comp _).trans (Category.comp_id _)))

variable (k n) in
/-- The crossing `E_j E_i{t} ⟶ E_i E_j{t - 1}` as a complex in the degrees `-t` and `1 - t`. -/
def slideTwoTerm (hij : (glCartan m).cartan j i = -1)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), j), (1, i)] mu = mu') (t : ℤ) :
    BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n mu') :=
  ⟨HomologicalComplex.double (killedCross n i j mu mu' hij hw t)
      (show (ComplexShape.up ℤ).Rel (-t) (1 - t) by simp; ring),
    (Set.finite_Icc (-t) (1 - t)).subset fun p hp => by
      by_contra hc
      refine hp (HomologicalComplex.isZero_double_X _ _ p ?_ ?_) <;>
        · rintro rfl
          simp at hc⟩

end FoamCat

end
