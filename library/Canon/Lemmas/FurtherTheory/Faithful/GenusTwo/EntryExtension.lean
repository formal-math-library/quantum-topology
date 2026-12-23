/-
Continuous extensions of functions on the moduli space that are smooth in the matrix entries.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Mathlib.Topology.ExtendFrom

/-!
# Extensions of smooth functions of the matrix entries

Let a function on the moduli space, defined off a nowhere dense set that depends on parameters, be
near every class the restriction of a smooth function of the parameters and the matrix entries.
Then its continuous extension is smooth.

## Main result

* `FurtherTheory.Faithful.eventually_extendFrom_eq`
-/

open FlatConnection QuantumRep.SUn Filter Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {g n : ℕ} {d : ZMod n} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous extension of a function that is off `D` the restriction of a smooth function. -/
theorem eventually_extendFrom_eq {D : T → Set (SpecialUnitaryModuli g n d)} {z : T}
    (hD : ∀ᶠ z in 𝓝 z, Dense (D z)ᶜ) {f : T → SpecialUnitaryModuli g n d → V}
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    {Φ : T × (Fin g × Fin 2 → Fin n → Fin n → ℂ) → V} (hΦ : ContDiffAt ℝ ∞ Φ (z, entries ρ))
    (hf : ∀ᶠ y : T × centralHolonomyVariety g _ (specialUnitaryCentre n d) in 𝓝 (z, ρ),
      Quotient.mk'' y.2 ∉ D y.1 → f y.1 (Quotient.mk'' y.2) = Φ (y.1, entries y.2)) :
    ∀ᶠ y : T × centralHolonomyVariety g _ (specialUnitaryCentre n d) in 𝓝 (z, ρ),
      extendFrom (D y.1)ᶜ (f y.1) (Quotient.mk'' y.2) = Φ (y.1, entries y.2) := by
  have h1 : ContinuousAt (fun y : T × centralHolonomyVariety g _ (specialUnitaryCentre n d) =>
      (y.1, entries y.2)) (z, ρ) :=
    (continuous_fst.prodMk (continuous_entries.comp continuous_snd)).continuousAt
  filter_upwards [hf.eventually_nhds, continuous_fst.continuousAt.eventually hD,
    h1.eventually ((hΦ.of_le (m := 1) (by simp)).eventually (by simp))] with y hy hyD hyΦ
  refine extendFrom_eq (hyD _) ?_
  rw [nhdsWithin, ← isOpenQuotientMap_mk.map_nhds_eq, ← map_inf_principal_preimage,
    tendsto_map'_iff]
  have h2 : Tendsto (fun ρ => Φ (y.1, entries ρ)) (𝓝 y.2) (𝓝 (Φ (y.1, entries y.2))) :=
    ContinuousAt.comp (g := Φ) (f := fun ρ => (y.1, entries ρ)) hyΦ.continuousAt
      (continuous_const.prodMk continuous_entries).continuousAt
  have h3 := (Continuous.prodMk_right y.1).continuousAt.eventually hy
  refine (h2.mono_left inf_le_left).congr' ?_
  filter_upwards [h3.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with ρ h4 h5
  exact (h4 h5).symm

end FurtherTheory.Faithful

end
