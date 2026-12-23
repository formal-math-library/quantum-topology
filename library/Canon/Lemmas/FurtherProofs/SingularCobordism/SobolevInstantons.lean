/-
The moduli spaces of instantons of class `L²_k` over a cobordism of links are those of smooth ones.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.DecayingInstantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeRegularity

/-!
# Instantons of class `L²_k` over a cobordism and smooth instantons

The moduli space of instantons over a cobordism of links is the set of gauge classes of the
solutions of class `L²_k` of the perturbed equation of anti-self-duality between two critical
connections.  For `k ≥ 3` it is the set of gauge classes of the smooth solutions between them.

## Main results

* `SingularInstanton.CobordismData.image_sobolevSolutions`: the moduli spaces are equal.
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {k : ℕ}

/-- **The moduli space of instantons over a cobordism.**  For tame perturbations, between critical
connections and for `k ≥ 3`, the gauge classes of the solutions of class `L²_k` are those of the
solutions of `SingularInstanton.CobordismData.IsInstanton`, and two of these are in one class if and
only if a smooth gauge transformation carries one to the other. -/
theorem image_sobolevSolutions (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) (hk : 3 ≤ k) :
    sobolevGaugeOrbit c.complement '' c.sobolevSolutions β₁ β₀ k =
        sobolevGaugeOrbit c.complement '' {A | c.IsInstanton β₁ β₀ A} ∧
      ∀ A A', c.IsInstanton β₁ β₀ A → c.IsInstanton β₁ β₀ A' →
        (sobolevGaugeOrbit c.complement A = sobolevGaugeOrbit c.complement A' ↔
          A' ∈ cobordismGaugeOrbit c.complement A) := by
  have h {A A' : PairPath} := sobolevGaugeOrbit_eq_iff (A := A) (A' := A') c.isOpen_complement
    fun _ _ hx => hx.1
  refine ⟨Set.Subset.antisymm ?_ ?_, fun A A' hA hA' =>
    h.trans (hA.mem_sobolevGaugeOrbit_iff hA' hβ₁ hβ₀ hβ₁ hβ₀)⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨A', h1, h2⟩ :=
      c.exists_isInstanton_of_mem_sobolevSolutions hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ hk hA
    exact ⟨A', h2, (h.2 h1).symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨A', h1, h2⟩ := IsInstanton.exists_mem_sobolevSolutions hA hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀
    exact ⟨A', h2 k hk, (h.2 (cobordismGaugeOrbit_subset_sobolevGaugeOrbit _ _ h1)).symm⟩

end SingularInstanton.CobordismData
