/-
The gradings of the canonical generators of the Lee homology of a knot diagram.
-/
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Filtration.Eigenvector
import Canon.Lemmas.Khovanov.Rasmussen

/-!
# Gradings of Lee's canonical generators

For an oriented planar diagram `D` the change of the label of a circle lowers the `q`-filtration
of Lee homology by at most two.  For a planar diagram of a knot this gives:

* `KhovanovB.eq_zero_of_leeFlipH_eq_smul`: a class that the change of the label of a circle
  multiplies by a nonzero scalar and that lies in the term `s_min + 1` of the filtration is zero;
* `Khovanov.hasGrading_leeCanonical`: both canonical classes have the grading `s_min`;
* `KhovanovB.leeCoordEquiv_ne_zero_of_mem_leeFiltration`: a nonzero class in the term
  `s_min + 1` of the filtration (for example a class of grading `s_max`) has both canonical
  coordinates nonzero.

The file also records the general facts on the filtration of Lee homology used with them:
it is decreasing and of finite length, every nonzero class has a grading, and the gradings lie
between `s_min` and `s_max`.
-/

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD} (o : D.Orientation)

/-! ### The filtration of Lee homology -/

/-- The `q`-filtration of Lee's complex is decreasing. -/
theorem qFiltration_antitone : Antitone (qFiltration D o) := by
  rw [qFiltration_eq_degreeFiltration]
  exact degreeFiltration_antitone _ _

/-- The filtration of Lee homology is decreasing. -/
theorem leeFiltration_antitone : Antitone (leeFiltration D o) :=
  inducedFiltration_antitone _ _ (qFiltration_antitone o)

/-- The filtration of Lee homology has finite length. -/
theorem exists_leeFiltration_bounds :
    ∃ lo hi : ℤ, leeFiltration D o lo = ⊤ ∧ leeFiltration D o hi = ⊥ := by
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_degreeFiltration_bounds (Pi.basisFun ℚ (EnhancedState D))
    (fun x => x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
  exact ⟨lo, hi, inducedFiltration_eq_top _ _ hlo, inducedFiltration_eq_bot _ _ hhi⟩

/-- Every nonzero class of Lee homology has a grading. -/
theorem exists_hasGrading_leeFiltration {v : LeeHomology D} (hv : v ≠ 0) :
    ∃ i, HasGrading (leeFiltration D o) v i := by
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_leeFiltration_bounds o
  exact exists_hasGrading (leeFiltration_antitone o) hlo hhi hv

/-- `s_min` is a lower bound of the gradings of the nonzero classes of Lee homology. -/
theorem sMin_le_of_hasGrading {v : LeeHomology D} {i : ℤ}
    (h : HasGrading (leeFiltration D o) v i) : sMin D o ≤ i := by
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_leeFiltration_bounds o
  exact csInf_le ⟨lo, fun j hj => (gradings_subset_Ico (leeFiltration_antitone o) hlo hhi hj).1⟩
    ⟨v, h.ne_zero, h⟩

/-- `s_max` is an upper bound of the gradings of the nonzero classes of Lee homology. -/
theorem le_sMax_of_hasGrading {v : LeeHomology D} {i : ℤ}
    (h : HasGrading (leeFiltration D o) v i) : i ≤ sMax D o := by
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_leeFiltration_bounds o
  exact le_csSup ⟨hi, fun j hj =>
    (gradings_subset_Ico (leeFiltration_antitone o) hlo hhi hj).2.le⟩ ⟨v, h.ne_zero, h⟩

/-- Every class of Lee homology lies in the term `s_min` of the filtration. -/
theorem mem_leeFiltration_sMin (v : LeeHomology D) : v ∈ leeFiltration D o (sMin D o) := by
  by_cases hv : v = 0
  · rw [hv]
    exact Submodule.zero_mem _
  · obtain ⟨i, hi⟩ := exists_hasGrading_leeFiltration o hv
    exact leeFiltration_antitone o (sMin_le_of_hasGrading o hi) hi.1

/-- The filtration of Lee homology vanishes above `s_max`. -/
theorem leeFiltration_eq_bot_of_sMax_lt {n : ℤ} (hn : sMax D o < n) :
    leeFiltration D o n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  by_contra hv0
  obtain ⟨i, hi⟩ := exists_hasGrading_leeFiltration o hv0
  have h1 := (hi.mem_iff (leeFiltration_antitone o)).1 hv
  have h2 := le_sMax_of_hasGrading o hi
  omega

/-! ### The change of the label of a circle and the filtration -/

/-- The change of the label of the circle through an arc permutes the standard basis of Lee's
complex. -/
theorem basisPerm_flip (e : D.Edge) :
    basisPerm (Pi.basisFun ℚ (EnhancedState D)) (EnhancedState.flip e) = leeFlip e := by
  refine (Pi.basisFun ℚ (EnhancedState D)).ext fun i => ?_
  rw [basisPerm_basis]
  funext y
  rw [leeFlip_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply]
  by_cases hy : y = EnhancedState.flip e i
  · rw [if_pos hy, if_pos (by rw [hy, EnhancedState.flip_flip])]
  · rw [if_neg hy, if_neg (fun h' => hy (by rw [← h', EnhancedState.flip_flip]))]

/-- Changing the label of one circle changes the degree of an enhanced state by two, up or
down. -/
theorem qDegree_flip (e : D.Edge) (x : EnhancedState D) :
    (x.flip e).qDegree = x.qDegree + 2 ∨ (x.flip e).qDegree = x.qDegree - 2 := by
  rw [qDegree_eq_cube, qDegree_eq_cube]
  exact CubeDegree.qDegree_flip D.circleOf e (EnhancedState.equivSigma D x)

/-- On a planar diagram Lee's differential preserves the degree modulo four. -/
theorem leeDifferential_basis_mem_span (h : D.IsPlanar) (n m : ℤ) (i : EnhancedState D) :
    leeDifferential D (Pi.basisFun ℚ (EnhancedState D) i) ∈
      Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) ''
        {j | ((j.qDegree + n - m : ℤ) : ZMod 4) = ((i.qDegree + n - m : ℤ) : ZMod 4)}) := by
  have hrow : leeDifferential D (Pi.basisFun ℚ (EnhancedState D) i) =
      fun y => (leeIncidence D i y : ℚ) := by
    funext y
    rw [leeDifferential_apply]
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [hrow, (Pi.basisFun ℚ (EnhancedState D)).mem_span_image]
  intro j hj
  have hj' : (leeIncidence D i j : ℚ) ≠ 0 := by
    simpa [Finsupp.mem_support_iff] using hj
  have hj'' : CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (EnhancedState.equivSigma D i)
      (EnhancedState.equivSigma D j) ≠ 0 := by
    intro h0
    apply hj'
    unfold leeIncidence
    rw [cubeIncidence_eq_of_isPlanar h, h0, Int.cast_zero]
  have key := (CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective (mergeOrSplit_of_isPlanar h)
    leeMulCoeff leeComulCoeff (by decide) (by decide) hj'').2
  rw [← qDegree_eq_cube, ← qDegree_eq_cube] at key
  show ((j.qDegree + n - m : ℤ) : ZMod 4) = ((i.qDegree + n - m : ℤ) : ZMod 4)
  rcases key with hk | hk
  · rw [hk]
  · rw [hk]
    push_cast
    rw [show ((4 : ZMod 4)) = 0 from by decide]
    ring

/-! ### Knot diagrams -/

/-- Two odd integers are congruent modulo four, or differ by two modulo four. -/
theorem intCast_zmod_four_of_odd {u w : ℤ} (hu : Odd u) (hw : Odd w) :
    ((u : ℤ) : ZMod 4) = (w : ZMod 4) ∨ ((u : ℤ) : ZMod 4) = (w : ZMod 4) + 2 := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨l, rfl⟩ := hw
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases Int.even_or_odd (k - l) with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    have hk : k = l + 2 * m := by omega
    subst hk
    push_cast
    linear_combination (m : ZMod 4) * h4
  · right
    have hk : k = l + 2 * m + 1 := by omega
    subst hk
    push_cast
    linear_combination (m : ZMod 4) * h4

/-- **Eigenvectors of the change of a label have the least grading.**  Let `D` be an oriented
planar diagram with one component.  A class of Lee homology that the change of the label of the
circle through an arc multiplies by a nonzero scalar, and that lies in the term `s_min + 1` of
the filtration, is zero. -/
theorem eq_zero_of_leeFlipH_eq_smul (h : D.IsPlanar) (h1 : D.numComponentsB = 1) (e : D.Edge)
    {v : LeeHomology D} {σ : ℚ} (hσ : σ ≠ 0) (hv : leeFlipH h e v = σ • v)
    (hmem : v ∈ leeFiltration D o (sMin D o + 1)) : v = 0 := by
  obtain ⟨-, hmax, hodd, -⟩ := rasmussen_of_isPlanar o h h1
  have hτd : basisPerm (Pi.basisFun ℚ (EnhancedState D)) (EnhancedState.flip e) ∘ₗ
      leeDifferential D = leeDifferential D ∘ₗ
        basisPerm (Pi.basisFun ℚ (EnhancedState D)) (EnhancedState.flip e) := by
    rw [basisPerm_flip]
    exact leeFlip_comp_leeDifferential h e
  have hH : basisPermH (Pi.basisFun ℚ (EnhancedState D)) (leeDifferential D)
      (EnhancedState.flip e) hτd = leeFlipH h e :=
    homologyMap_congr hτd (leeFlip_comp_leeDifferential h e) (basisPerm_flip e)
  refine eq_zero_of_basisPermH_eq_smul (Pi.basisFun ℚ (EnhancedState D))
    (fun x => x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) (leeDifferential D)
    (fun i => leeDifferential_basis_mem_span h _ _ i) (EnhancedState.flip e) hτd
    (fun i => ?_) (a := sMin D o) (fun i => ?_) ?_ hσ (hH ▸ hv) hmem
  · rcases qDegree_flip e i with hq | hq
    · left
      rw [hq]
      ring
    · right
      rw [hq]
      ring
  · refine intCast_zmod_four_of_odd ?_ hodd
    have hq := CubeDegree.odd_qDegree_add h o h1 (EnhancedState.equivSigma D i)
    rw [← qDegree_eq_cube] at hq
    have he : i.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
        i.qDegree + (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by ring
    rw [he]
    exact hq
  · exact leeFiltration_eq_bot_of_sMax_lt o (by rw [hmax]; omega)

/-- A nonzero class of the Lee homology of a planar knot diagram that the change of the label of
a circle multiplies by a nonzero scalar has the grading `s_min`. -/
theorem hasGrading_sMin_of_leeFlipH_eq_smul (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (e : D.Edge) {v : LeeHomology D} (hv0 : v ≠ 0) {σ : ℚ} (hσ : σ ≠ 0)
    (hv : leeFlipH h e v = σ • v) : HasGrading (leeFiltration D o) v (sMin D o) :=
  ⟨mem_leeFiltration_sMin o v, fun hmem => hv0 (eq_zero_of_leeFlipH_eq_smul o h h1 e hσ hv hmem)⟩

/-- A canonical class is not zero. -/
theorem leeCanonical_ne_zero (h : D.IsPlanar) (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCanonical h x ≠ 0 := by
  intro h0
  have h2 := leeCoordEquiv_leeCanonical h x
  rw [h0, map_zero] at h2
  have h3 := congrFun h2 x
  rw [Pi.single_eq_same] at h3
  exact one_ne_zero h3.symm

/-- **The canonical classes of a knot diagram have the grading `s_min`.** -/
theorem hasGrading_leeCanonical (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    HasGrading (leeFiltration D o) (leeCanonical h x) (sMin D o) := by
  obtain ⟨e⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one h1
  exact hasGrading_sMin_of_leeFlipH_eq_smul o h h1 e (leeCanonical_ne_zero h x)
    (LeeCube.sg_ne_zero _) (leeFlipH_leeCanonical h e x)

/-- A planar diagram with one component has two alternating enhanced states. -/
theorem card_isAlternating_of_numComponents_eq_one (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    Fintype.card {x : EnhancedState D // x.IsAlternating} = 2 := by
  rw [← Module.finrank_fintype_fun_eq_card (R := ℚ), ← (leeCoordEquiv h).finrank_eq]
  exact finrank_leeHomology_of_numComponents_eq_one h h1

/-- **A class above `s_min` has both canonical coordinates nonzero.**  Let `D` be an oriented
planar diagram with one component.  A nonzero class of Lee homology in the term `s_min + 1` of
the filtration, for example a class of grading `s_max`, has a nonzero canonical coordinate at
each of the two alternating enhanced states. -/
theorem leeCoordEquiv_ne_zero_of_mem_leeFiltration (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    {v : LeeHomology D} (hv0 : v ≠ 0) (hmem : v ∈ leeFiltration D o (sMin D o + 1))
    (x : {x : EnhancedState D // x.IsAlternating}) : leeCoordEquiv h v x ≠ 0 := by
  intro hx0
  obtain ⟨x', -, hx'u⟩ := (Nat.card_eq_two_iff' x).1
    (by rw [Nat.card_eq_fintype_card]; exact card_isAlternating_of_numComponents_eq_one h h1)
  have hx' : ∀ y : {x : EnhancedState D // x.IsAlternating}, y ≠ x' → y = x := fun y hy => by
    by_contra hyx
    exact hy (hx'u y hyx)
  have hv : v = leeCoordEquiv h v x' • leeCanonical h x' := by
    conv_lhs => rw [eq_sum_leeCanonical h v]
    refine Finset.sum_eq_single x' (fun y _ hy => ?_) (fun hy => absurd (Finset.mem_univ _) hy)
    rw [hx' y hy, hx0, zero_smul]
  obtain ⟨e⟩ := CubeDegree.nonempty_edge_of_numComponents_eq_one h1
  refine hv0 (eq_zero_of_leeFlipH_eq_smul o h h1 e
    (σ := LeeCube.sg (x'.1.label (D.circleOf x'.1.state e))) (LeeCube.sg_ne_zero _) ?_ hmem)
  conv_lhs => rw [hv]
  rw [map_smul, leeFlipH_leeCanonical, smul_comm, ← hv]

end KhovanovB
