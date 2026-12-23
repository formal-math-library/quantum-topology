/-
Gauge transformations as symmetries of closed three-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detecting

/-!
# Gauge transformations as symmetries

All slice terms commute with gauge transformations.  So these are free symmetries of a slice with
data, and there are enough slice terms which commute with them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.IsInner.keeps`: slice terms.
* `FurtherProofs.Orbifold.SliceDatum.exists_symmetries_refl`: the trivial symmetry.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries.detects_of_isInner`: there are enough slice terms.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap_one_apply)

namespace FurtherProofs.Orbifold

variable {Γ : Type*}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

/-- **Slice terms** commute with gauge transformations. -/
theorem QuaternionBundle.IsTurn.IsInner.keeps {X : Type*} [TopologicalSpace X] [OrbifoldSpace J X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] {T : MetricFrame J X 3} {F : QuaternionBundle T}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : F.IsTurn F U b}
    (hi : h.IsInner) (S : SliceTerm F) : h.Keeps S.toFun := fun A hA x => by
  obtain ⟨v, hv, hvU⟩ := hi
  rw [← h.gaugeTransform_eq_carry hv hvU hA]
  refine PiLp.ext fun i => ?_
  rw [S.toFun_gaugeTransform hA hv, formMap_one_apply]
  exact (hvU x _).symm

/-- **The trivial symmetry** of a slice. -/
theorem SliceDatum.exists_symmetries_refl (N : SliceDatum J) (Γ : Type*) :
    ∃ u : N.Symmetries Γ, ∀ g, (u.isTurn g).IsInner ∧ ∀ x, u.turn g x = .refl ℝ ℍ[ℝ] := by
  have h1 : ∀ (x : N.Slice) q, ((1 : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) x).symm q = 1⁻¹ * q * 1 := by
    simp [LinearIsometryEquiv.symm_apply_eq]
  have h2 := N.bundle.isBundleMap_of_mem_gaugeGroup (one_mem N.bundle.gaugeGroup) h1
  have h3 : N.bundle.IsTurn N.bundle 1 (N.bundle.gaugeTransform 1 0) :=
    ⟨h2, 0, fun x => by simp [QuaternionBundle.gaugeTransform_one]⟩
  have h4 : h3.IsInner := ⟨1, one_mem _, h1⟩
  exact ⟨⟨fun _ => 1, _, fun _ => h3, fun _ => ⟨h4.keeps _, fun _ _ => h4⟩⟩,
    fun _ => ⟨h4, fun _ => rfl⟩⟩

end

/-- There are enough slice terms which commute with **gauge transformations**. -/
theorem SliceDatum.Symmetries.detects_of_isInner {N : SliceDatum (𝓡 3)}
    (u : N.Symmetries Γ) (h : ∀ g, (u.isTurn g).IsInner)
    (hN : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) : u.Detects :=
  hN.imp fun _ h1 => ⟨h1.1, fun S _ g => (h g).keeps S, fun a ha h0 _ => h1.2 a ha h0⟩

end FurtherProofs.Orbifold
