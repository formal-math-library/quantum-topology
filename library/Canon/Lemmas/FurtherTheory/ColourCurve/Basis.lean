/-
The classes which stand for meridians are a basis of the homology of a Lagrangian cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport

/-!
# A basis of the homology of a Lagrangian cobordism

The first homology of a Lagrangian cobordism `M` from `F_g` to `F_f` is the direct sum of the
images of `A_f` and `B_g`.

## Main results

* `FurtherTheory.ColourCurve.linearIndependent_meridianClass`, `span_meridianClass`.
-/

open FiniteTypeFoundations Windings HandleTwist

noncomputable section

namespace FurtherTheory.ColourCurve

variable {g f : ℕ} {M : Cobordism g f}

/-- The classes are independent. -/
theorem linearIndependent_meridianClass (hM : M.IsLagrangian) :
    LinearIndependent ℤ M.meridianClass := by
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  exact Fintype.linearIndependent_iff.2 fun n hn => hTM.meridianClass_independent hT n
    ((Finset.sum_congr rfl fun a _ => (int_smul_eq_zsmul _ (n a) _).symm).trans hn)

/-- The classes span. -/
theorem span_meridianClass (hM : M.IsLagrangian) :
    Submodule.span ℤ (Set.range M.meridianClass) = ⊤ := by
  have hbot : ∀ c ∈ surfaceLagrangian f, firstHomologyMap M.bottom c ∈
      Submodule.span ℤ (Set.range M.meridianClass) := fun c hc => by
    have e : c = ∑ i, winding (angleMap i) c • loopClassInt (alphaLoop i) :=
      sub_eq_zero.1 (eq_zero_of_windings (fun k => by simp [core_alphaLoop])
        fun k => by simp [along_alphaLoop, mem_surfaceLagrangian_iff.1 hc k])
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (Sum.inr i))) _
  rw [← top_le_iff, ← hM.1, sup_le_iff]
  refine ⟨Submodule.map_le_iff_le_comap.2 hbot, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := add_sum_betaLoop_mem x
  obtain ⟨c, hc, e⟩ := hM.2 (Submodule.mem_map_of_mem hx)
  have := hbot c hc
  rw [e, map_add, map_sum] at this
  refine (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun i _ => ?_)).1 this
  rw [map_zsmul]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (Sum.inl i))) _

end FurtherTheory.ColourCurve

end
