/-
The Poincaré sphere as a small example of closed instanton theory with a generator.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.GaugeAnalysis.FiniteGroupNondegenerate
import Canon.Lemmas.GaugeAnalysis.QuotientFlat
import Canon.Lemmas.HomologySphere.HomeoClass

/-!
# The Poincaré sphere with constant cylinder functions

On the orbit space of the binary icosahedral group, in the descended quaternion frame, every
element of the family of constant cylinder functions is small, all its critical points are
non-degenerate, and the form `(i, j, k)` gives an irreducible critical class.

## Main results

* `GaugeAnalysis.exists_binaryIcosahedral_example`: the frame with these properties.
-/

open scoped Manifold ContDiff Quaternion
open Metric Manifold3 InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The binary icosahedral group is not commutative: it would have a non-trivial homomorphism to a
commutative group, itself. -/
theorem exists_not_commute_binaryIcosahedral : ∃ g ∈ Quaternion.binaryIcosahedral,
    ∃ h ∈ Quaternion.binaryIcosahedral, g * h ≠ h * g := by
  by_contra hall
  push Not at hall
  let : CommGroup Quaternion.binaryIcosahedral :=
    { (inferInstance : Group Quaternion.binaryIcosahedral) with
      mul_comm := fun g h => Subtype.ext (hall g g.2 h h.2) }
  exact Quaternion.binaryIcosahedral_s_ne_one (congrArg Subtype.val
    (Quaternion.binaryIcosahedral_map_eq_one (MonoidHom.id _)
      ⟨_, Quaternion.s_mem_binaryIcosahedral⟩))

/-- **The Poincaré sphere has a frame in which every constant cylinder function is small, has only
non-degenerate critical points and has an irreducible one.** -/
theorem exists_binaryIcosahedral_example
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.binaryIcosahedral) ∧
      ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral),
        ∀ π : (loopFreeFamily e).Element,
          IsSmall (loopFreeFamily e) π ∧
            (∀ A ∈ criticalSet (loopFreeFamily e) π, IsNondegenerate (loopFreeFamily e) π A) ∧
            Nonempty (IrreducibleCriticalClass (loopFreeFamily e) π) := by
  have hM : IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.binaryIcosahedral) :=
    HomologySphere.isIntegralHomologySphere_poincare
  obtain ⟨e, he⟩ := exists_orientedFrame_sphereQuotient Quaternion.binaryIcosahedral
  refine ⟨hM, e, fun π => ⟨isSmall_loopFreeFamily hM π, fun A hA => ?_, ?_⟩⟩
  · obtain ⟨x₀⟩ : Nonempty (SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
    have := SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
    exact isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA
  · have hirr : IsIrreducible e (unitForm (SphereQuotient Quaternion.binaryIcosahedral)) :=
      (isIrreducible_unitForm_iff he).2 exists_not_commute_binaryIcosahedral
    exact ⟨IrreducibleCriticalClass.mk ⟨_,
      criticalSet_loopFreeFamily π ▸ unitForm_mem_criticalSet_zero he (loopFreeFamily e), hirr⟩⟩

end GaugeAnalysis

end
