import Canon.Topology.Knot.Khovanov.OrientedComplex
import Canon.Lemmas.Khovanov.InternalDegree
import Canon.Lemmas.Khovanov.RaisedCircleCube

/-!
# The quantum grading of the cube of an oriented diagram

In each homological degree the groups `C^{i,j}(D)` form an internal direct-sum decomposition
of the chain group, and for the crossingless circle the only nonzero ones are `C^{0,±1}`.

## Main statements

* `Khovanov.PlaneDiagram.KhovanovCube.isInternal_qGrading`
* `Khovanov.PlaneDiagram.KhovanovCube.qGrading_raisedCircle_eq_bot`
-/

open scoped TensorProduct DirectSum

namespace Khovanov.PlaneDiagram.KhovanovCube

set_option maxSynthPendingDepth 3

variable {D : PlaneDiagram} {R : Type} [CommRing R] (K : D.KhovanovCube R)

/-- The component at a vertex `J` of an element of `C^{i,j}` has internal degree
`j - i - n₊ + n₋`. -/
theorem component_mem_tensorGrading {i j : ℤ} {v : ChainGroup R K.cube.res (offset D) i}
    (hv : v ∈ K.qGrading i j) (J : Vertex D.crossingFinset (offset D) i) :
    DirectSum.component R _ _ J v ∈ tensorGrading R _
      (j + -(i + (Finset.univ.filter fun x => D.crossingUnit x = 1).card -
        (Finset.univ.filter fun x => D.crossingUnit x = -1).card)) := by
  suffices K.qGrading i j ≤ (tensorGrading R _
      (j + -(i + (Finset.univ.filter fun x => D.crossingUnit x = 1).card -
        (Finset.univ.filter fun x => D.crossingUnit x = -1).card))).comap
      (DirectSum.component R _ _ J) from this hv
  refine iSup_le fun J' => Submodule.map_le_iff_le_comap.2 fun x hx => ?_
  simp only [Submodule.mem_comap]
  by_cases h : J' = J
  · subst h
    rwa [DirectSum.component.lof_self]
  · rw [DirectSum.component.of, dif_neg h]
    exact zero_mem _

/-- The groups `C^{i,j}(D)` of all quantum degrees `j` decompose the chain group in degree `i`
as an internal direct sum. -/
theorem isInternal_qGrading (i : ℤ) : DirectSum.IsInternal fun j => K.qGrading i j := by
  have hint := fun J : Vertex D.crossingFinset (offset D) i =>
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (tensorGrading_isInternal R (ConnectedComponents (K.cube.res J.1)))
  set c : ℤ := -(i + (Finset.univ.filter fun x => D.crossingUnit x = 1).card -
    (Finset.univ.filter fun x => D.crossingUnit x = -1).card)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun j => Submodule.disjoint_def.2 fun v hv hv' => ?_, ?_⟩
  · refine DirectSum.ext_component R fun J => ?_
    rw [map_zero]
    refine Submodule.disjoint_def.1 ((hint J).1 (j + c)) _
      (component_mem_tensorGrading K hv J) ?_
    have : (⨆ k, ⨆ _ : k ≠ j, K.qGrading i k) ≤
        (⨆ k, ⨆ _ : k ≠ j + c, tensorGrading R _ k).comap (DirectSum.component R _ _ J) := by
      refine iSup₂_le fun k hk w hw => ?_
      exact Submodule.mem_iSup_of_mem (k + c)
        (Submodule.mem_iSup_of_mem (by simpa using hk) (component_mem_tensorGrading K hw J))
    exact this hv'
  · rw [eq_top_iff]
    rintro v -
    induction v using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add v w hv hw => exact add_mem hv hw
    | of J x =>
      have hx : x ∈ ⨆ k, tensorGrading R (ConnectedComponents (K.cube.res J.1)) k := by
        rw [(hint J).2]; trivial
      rw [← DirectSum.lof_eq_of R]
      refine Submodule.iSup_induction _ (motive := fun y => DirectSum.lof R _ _ J y ∈
        ⨆ j, K.qGrading i j) hx (fun k y hy => ?_) ?_ fun y z hy hz => ?_
      · refine Submodule.mem_iSup_of_mem (k - c) (Submodule.mem_iSup_of_mem J
          (Submodule.mem_map_of_mem ?_))
        simpa [c] using hy
      · rw [map_zero]; exact zero_mem _
      · rw [map_add]; exact add_mem hy hz

/-- The crossingless circle has `C^{i,j} = 0` unless `i = 0` and `j = ±1`. -/
theorem qGrading_raisedCircle_eq_bot (K : raisedCircle.KhovanovCube R) {i j : ℤ}
    (h : ¬(i = 0 ∧ (j = 1 ∨ j = -1))) : K.qGrading i j = ⊥ := by
  have : IsEmpty raisedCircle.crossingFinset := ⟨fun x => by
    obtain ⟨_, _, _, _, hs, ht, hne⟩ := (Set.Finite.mem_toFinset _).1 x.2
    exact hne (Prod.ext (hs.trans ht.symm) rfl)⟩
  refine iSup_eq_bot.2 fun J => ?_
  have hi : i = 0 := by
    have := J.2
    simp [Finset.univ_eq_empty] at this
    omega
  subst hi
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, tensorGrading_eq_span_monomials,
    Submodule.span_le]
  rintro _ ⟨s, hs, -⟩
  exfalso
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 (card_components_raisedCircle K.cube J.1)
  rw [Fintype.sum_eq_single c fun d hd => absurd (hc d) hd] at hs
  simp [Finset.univ_eq_empty] at hs
  rcases Int.units_eq_one_or (s c) with hsc | hsc <;> simp [hsc] at hs <;> omega

end Khovanov.PlaneDiagram.KhovanovCube
