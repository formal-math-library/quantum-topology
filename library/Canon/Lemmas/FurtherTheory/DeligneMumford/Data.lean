/-
The classes of the Deligne–Mumford spaces and those of their intersection data.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral
import Canon.Lemmas.FurtherTheory.DeligneMumford.IntersectionData

/-!
# Cotangent line classes and push-forwards by the intersection data

The integrals, push-forwards and cotangent line classes of the Deligne–Mumford spaces are those of
their intersection data.

## Main results

* `FurtherTheory.DeligneMumford.isPushforward_iff`.
* `FurtherTheory.DeligneMumford.psiClass_data`, `psi_pow_eq_zero`.
-/

open ModuliIntersectionData AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- The push-forward is the class with the defining property. -/
theorem isPushforward_iff {X : Type 1} [TopologicalSpace X] {f : C(X, Moduli g n)}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} {α : ComplexCohomology X}
    {β : ComplexCohomology (Moduli g n)} :
    IsPushforward f I (integral g n) α β ↔ β = pushforward f I α := by
  have h := (existsUnique_pushforward f I).choose_spec.1 α
  refine ⟨fun hβ => ?_, fun hβ => hβ ▸ h⟩
  exact (existsUnique_dual (existsUnique_integral g n).choose_spec.1
    ((I.comp (LinearMap.mulLeft ℂ α)).comp (ComplexCohomology.pullback f).toLinearMap)).unique hβ h

/-- The classes `ψ_i` of the data. -/
theorem psiClass_data (i : Fin n) : data.psiClass (g := g) i = psi i :=
  psiClass_data_eq (isPushforward_iff.2 rfl)

/-- The class `ψ_i` has degree two. -/
theorem exists_of_two_eq_psi (i : Fin n) :
    ∃ c : singularCohomologyB ℂ (Moduli g n) ℂ 2, psi i = ComplexCohomology.of 2 c :=
  ⟨_, (psiClass_data i).symm⟩

/-- The class `ψ_i` commutes with every class. -/
theorem commute_psi (i : Fin n) (x : ComplexCohomology (Moduli g n)) : Commute (psi i) x := by
  obtain ⟨c, hc⟩ := exists_of_two_eq_psi (g := g) i
  rw [hc, ComplexCohomology.of, DirectSum.lof_eq_of]
  exact commute_of_even ℂ even_two _ x

/-- The powers of `ψ_i` above the dimension vanish. -/
theorem psi_pow_eq_zero (i : Fin n) {k : ℕ} (hk : 3 * g + n - 3 < k) :
    psi (g := g) i ^ k = 0 := by
  obtain ⟨c, hc⟩ := IsPureDegree.pow (exists_of_two_eq_psi (g := g) i) k
  rw [hc, eq_zero_of_degree_lt (by omega) c, map_zero]

end FurtherTheory.DeligneMumford
