/-
Instanton homology of a complex with two generators whose degrees differ by four.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology

/-!
# Complexes with two generators four degrees apart

If the differential has degree `-1` and the generators are two, in degrees that differ by four
modulo eight, the differential vanishes, and the homology is `ℤ` in these two degrees and zero in
the others. For the degrees `0` and `4` of spectral flows these are `1` and `5` in Floer's grading.

## Main results

* `InstantonFloer.Closed.Poincare.gradedHomology_two_generators`: the groups.
* `InstantonFloer.Closed.Poincare.gradedHomology_floer_degrees`: in Floer's grading.
-/

open scoped Manifold ContDiff
open Set FarTopology.InstantonClosed

noncomputable section

namespace InstantonFloer.Closed.Poincare

/-- The chains of each degree are the homology if the differential is zero on them and on those of
the next degree. -/
theorem nonempty_degreeHomology_equiv_of_eq_zero {C : Type*} [AddCommGroup C] {D : C →ₗ[ℤ] C}
    {deg : ZMod 8 → Submodule ℤ C} {j : ZMod 8} (hD : D = 0) :
    Nonempty (degreeHomology D deg j ≃+ deg j) := by
  have hker : deg j ⊓ LinearMap.ker D = deg j := by simp [hD]
  have hb : ((deg (j + 1)).map D).toAddSubgroup.addSubgroupOf
      (deg j ⊓ LinearMap.ker D).toAddSubgroup = ⊥ := by
    ext x
    have h0 : (deg (j + 1)).map D = ⊥ := by rw [hD, Submodule.map_zero]
    rw [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup, h0,
      Submodule.mem_bot, AddSubgroup.mem_bot, Subtype.ext_iff]
    rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hb).trans (QuotientAddGroup.quotientBot.trans
    (LinearEquiv.ofEq _ _ hker).toAddEquiv)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {d : OrientationData P π}

/-- **Two generators four degrees apart.** The groups are `ℤ` in their degrees and zero in the
others. -/
theorem gradedHomology_two_generators {a b : IrreducibleCriticalClass P π} (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) {i : ZMod 8} (ha : HasDegree a i) (hb : HasDegree b (i + 4))
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) (j : ZMod 8) :
    ((j = i ∨ j = i + 4) → Nonempty (gradedHomology d j ≃+ ℤ)) ∧
      (¬(j = i ∨ j = i + 4) → Subsingleton (gradedHomology d j)) := by
  classical
  obtain ⟨dg, hdg, hpart⟩ := exists_degreePart_eq fun c =>
    (hall c).elim (fun h => ⟨i, h ▸ ha⟩) fun h => ⟨i + 4, h ▸ hb⟩
  have hval : dg a = i ∧ dg b = i + 4 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨B, hB, hBi⟩ := (hdg a).1
      exact ha.2 B hB _ hBi
    · obtain ⟨B, hB, hBi⟩ := (hdg b).1
      exact hb.2 B hB _ hBi
  have hempty : ∀ k, ¬(k = i ∨ k = i + 4) → gradedPart dg k = ⊥ := fun k hk => by
    have : {c | dg c = k} = (∅ : Set (IrreducibleCriticalClass P π)) :=
      eq_empty_of_forall_notMem fun c hc => hk <| by
        rcases hall c with rfl | rfl
        · exact Or.inl (hc.symm.trans hval.1)
        · exact Or.inr (hc.symm.trans hval.2)
    rw [gradedPart, this, Finsupp.supported_empty]
  rw [hpart d] at hd
  have hD : differential d = 0 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.zero_apply, ← sum_component dg x, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i ∨ k = i + 4
    · have hk' : ¬(k - 1 = i ∨ k - 1 = i + 4) := by
        have key : ∀ u v : ZMod 8, u = v ∨ u = v + 4 → ¬(u - 1 = v ∨ u - 1 = v + 4) := by decide
        exact key k i hk
      have h := hd (k - 1) ⟨_, by simpa using component_mem dg k x, rfl⟩
      rwa [hempty _ hk', Submodule.mem_bot] at h
    · have h := component_mem dg k x
      rw [hempty k hk, Submodule.mem_bot] at h
      rw [h, map_zero]
  obtain ⟨E⟩ := nonempty_degreeHomology_equiv_of_eq_zero (deg := degreePart d) (j := j) hD
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, {x | dg x = j} = {c} := by
      have h4 : ∀ v : ZMod 8, v ≠ v + 4 := by decide
      rcases hj with rfl | rfl
      · refine ⟨a, Set.ext fun x => ?_⟩
        rcases hall x with rfl | rfl
        · simp [hval.1]
        · simp [hval.2, hab.symm, (h4 _).symm]
      · refine ⟨b, Set.ext fun x => ?_⟩
        rcases hall x with rfl | rfl
        · simp [hval.1, hab, h4 i]
        · simp [hval.2]
    refine ⟨E.trans (((LinearEquiv.ofEq _ _ ?_).trans
      ((Finsupp.supportedEquivFinsupp ({c} : Set (IrreducibleCriticalClass P π))).trans
        (Finsupp.uniqueLinearEquiv ℤ ℤ ⟨c, rfl⟩))).toAddEquiv)⟩
    rw [hpart d, gradedPart, hc]
  · have : Subsingleton (degreePart d j) := by
      rw [hpart d, hempty j hj]
      infer_instance
    exact E.injective.subsingleton

/-- **In Floer's grading** two generators of the gradings `0` and `4` give `ℤ` in the degrees `1`
and `5` and zero in the others. -/
theorem gradedHomology_floer_degrees {a b : IrreducibleCriticalClass P π} (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) (ha : HasDegree a 0) (hb : HasDegree b 4)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) (j : ZMod 8) :
    ((j = 1 ∨ j = 5) → Nonempty (gradedHomology d (j + 3) ≃+ ℤ)) ∧
      (¬(j = 1 ∨ j = 5) → Subsingleton (gradedHomology d (j + 3))) := by
  have key : ∀ u : ZMod 8, (u = 1 ∨ u = 5) ↔ (u + 3 = 0 ∨ u + 3 = 0 + 4) := by decide
  rw [key j]
  exact gradedHomology_two_generators hab hall ha (by simpa using hb) hd (j + 3)

end InstantonFloer.Closed.Poincare

end
