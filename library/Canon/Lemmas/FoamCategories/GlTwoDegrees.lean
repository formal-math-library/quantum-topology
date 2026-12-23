/-
The dot of categorified gl_2 has no degree but 2.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.Lemmas.FoamCategories.GlTwoModel

/-!
# The degree of the dot of categorified `gl_2`

The dot on `E 1_{(0,1)}` is homogeneous of degree `2` and is not zero, so it is homogeneous of
no other degree (`FoamCat.GlTwoModel.dot_notMem_deg`).
-/

open KacMoody CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.GlTwoModel

/-- The dot on `E 1_{(0,1)}` of categorified `gl_2` is homogeneous of no degree but `2`. -/
theorem dot_notMem_deg {k : Type} [CommRing k] [Nontrivial k] {n : ℤ} (hn : n ≠ 2) :
    U.dot k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] ∉
      (CategorifiedGl.grading k).deg
        (U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl)
        (U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl) n := by
  intro h
  refine dot_ne_smul_id (0 : k) ?_
  rw [zero_smul]
  have h2 : U.dot k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] ∈
      (CategorifiedGl.grading k).deg
        (U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl)
        (U.E k root coroot (glQ k 2) (glBubble k 2) 0 ![0, 1] (![0, 1] + root 0) rfl) 2 := by
    rw [U.dot_eq_cell]
    exact show _ ∈ (U.grading k root coroot (glQ k 2) (glBubble k 2) (QuantumGroup.glCartan 2)
        (fun a b => (QuantumGroup.ReductiveDatum.gl 2).coroot_root a b)
        (fun a => by simp [glQ]) (glQ_isWeightedHomogeneous k)).deg _ _ 2 from
      mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart (QuantumGroup.glCartan 2) coroot
        (leftDeg (QuantumGroup.glCartan 2) coroot) ![0, 1] [] 0 [])
  exact (((CategorifiedGl.grading k).isInternal _ _).addSubgroup_iSupIndep.pairwiseDisjoint
    hn).le_bot ⟨h, h2⟩

end FoamCat.GlTwoModel

end
