/-
The parts of Lee homology in the homological degrees, under a change of the numbering of the
degrees.
-/
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Khovanov.Rasmussen

/-!
# Lee homology by the height of the generators

The part of homological degree `i` of the Lee homology of an oriented diagram is formed by the
classes of the cycles that are combinations of generators of height `i + n₋`.  This file gives
the classes of the cycles of one height, or of one height up to a constant, as such a part, and
shows that for a diagram of a knot the parts are not carried to each other by a shift of the
degree, and that at most one of them is the whole homology.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- The classes of the cycles of Lee's complex that are combinations of generators `v` with
`|v| - c = h` form the part of Lee homology of homological degree `h + c - n₋`. -/
theorem map_span_height_sub_eq_leeHomologyDegree (D : PD) (o : D.Orientation) (c h : ℤ) :
    ((Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {x | x.height - c = h})).submoduleOf
        (LinearMap.ker (leeDifferential D))).map (Submodule.mkQ _) =
      leeHomologyDegree D o
        (h + c - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  have hs : {x : EnhancedState D | x.height - c = h} =
      {x | x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
        h + c - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    omega
  unfold leeHomologyDegree
  rw [hs]

/-- The classes of the cycles of Lee's complex that are combinations of generators of height
`h` form the part of Lee homology of homological degree `h - n₋`. -/
theorem map_span_height_eq_leeHomologyDegree (D : PD) (o : D.Orientation) (h : ℤ) :
    ((Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {x | x.height = h})).submoduleOf
        (LinearMap.ker (leeDifferential D))).map (Submodule.mkQ _) =
      leeHomologyDegree D o (h - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  have hs : {x : EnhancedState D | x.height = h} =
      {x | x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
        h - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    omega
  unfold leeHomologyDegree
  rw [hs]

/-- For a planar diagram of a knot the parts of Lee homology in the homological degrees are not
carried to each other by a shift of the degree: the homology is their direct sum and has
dimension `2`. -/
theorem not_forall_leeHomologyDegree_eq_add (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) {k : ℤ} (hk : k ≠ 0) :
    ¬ ∀ i, leeHomologyDegree D o i = leeHomologyDegree D o (i + k) := by
  intro h
  have hint := isInternal_leeHomologyDegree D o
  have hbot : ∀ i, leeHomologyDegree D o i = ⊥ := by
    intro i
    have hne : i ≠ i + k := by omega
    have h2 := hint.submodule_iSupIndep.pairwiseDisjoint hne
    have h3 : leeHomologyDegree D o i ⊓ leeHomologyDegree D o (i + k) = ⊥ := h2.eq_bot
    rwa [← h i, inf_idem] at h3
  have htop : ⨆ i, leeHomologyDegree D o i = ⊤ := hint.submodule_iSup_eq_top
  rw [iSup_congr hbot, iSup_bot] at htop
  have hfin := finrank_leeHomology_of_numComponents_eq_one hD h1
  have h0 : Module.finrank ℚ (LeeHomology D) = 0 := by
    rw [← finrank_top ℚ (LeeHomology D), ← htop, finrank_bot]
  omega

/-- For a planar diagram of a knot the Lee homology is not zero: its zero subspace is not the
whole space. -/
theorem bot_ne_top_leeHomology (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    (⊥ : Submodule ℚ (LeeHomology D)) ≠ ⊤ := by
  intro h
  have hfin := finrank_leeHomology_of_numComponents_eq_one hD h1
  have h0 : Module.finrank ℚ (LeeHomology D) = 0 := by
    rw [← finrank_top ℚ (LeeHomology D), ← h, finrank_bot]
  omega

/-- For a planar diagram of a knot at most one part of Lee homology in the homological degrees
is the whole homology. -/
theorem eq_of_leeHomologyDegree_eq_top (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) {i j : ℤ} (hi : leeHomologyDegree D o i = ⊤)
    (hj : leeHomologyDegree D o j = ⊤) : i = j := by
  by_contra hij
  have h2 := (isInternal_leeHomologyDegree D o).submodule_iSupIndep.pairwiseDisjoint hij
  have h3 : leeHomologyDegree D o i ⊓ leeHomologyDegree D o j = ⊥ := h2.eq_bot
  rw [hi, hj, inf_idem] at h3
  exact bot_ne_top_leeHomology hD h1 h3.symm

end KhovanovB
