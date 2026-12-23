/-
The theta series of an automorphic form of a subgroup, on the tiling of the whole group.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.SkinningPairing
import Canon.Lemmas.Kleinian.Skinning.Tiling

/-!
# The theta series over a tiling

For a tiling of `U` by a group and an open `U' ⊆ U` invariant under a subgroup `H`, with the
fundamental set of `H` cut out of coset translates, the extension by zero of a form of `H`
integrable on that set is data for the coset series.

## Main results

* `Kleinian.Skinning.automorphicData_indicator`: the data.
* `Kleinian.Skinning.inter_iUnion_image_ae_eq`: the translates cover the fundamental set.
-/

open MeasureTheory Set Filter Topology
open Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.Skinning

variable {Γ : Type*} [Group Γ] [Countable Γ] {T : Γ → ℂ → ℂ} {U F U' : Set ℂ}
  (h : IsTiling T U F) {H : Subgroup Γ} (hopen : IsOpen U') (hsub : U' ⊆ U)
  (hinv : ∀ a ∈ H, MapsTo (T a) U' U') {R : Set Γ}
  (hR : Subgroup.IsComplement (H : Set Γ) R) {φ : ℂ → ℂ}
  (hφ : ∀ a ∈ H, ∀ z ∈ U', pullback (T a) φ z = φ z)
  (hint : IntegrableOn φ (U' ∩ ⋃ t ∈ R, T t '' F))
include h hopen hsub hinv hR hφ hint

/-- **The data of the coset series**: the form extended by zero. -/
theorem automorphicData_indicator :
    AutomorphicData T U H (fun t : R => (t : Γ)) (U' ∩ ⋃ t ∈ R, T t '' F) (U'.indicator φ) := by
  have hD := isTiling_subgroup h H hopen hsub hinv hR
  refine ⟨h.isHolomorphicAction, hR, hD.measurableSet, inter_subset_left.trans hsub,
    hD.isWandering, fun k hk z hz => ?_, ?_, ?_⟩
  · by_cases hz' : z ∈ U'
    · rw [pullback, indicator_of_mem (hinv k hk hz'), indicator_of_mem hz']
      exact hφ k hk z hz'
    · have : T k z ∉ U' := fun hk' => hz' (by
        simpa [h.isHolomorphicAction.inv_apply_apply k hz] using hinv k⁻¹ (inv_mem hk) hk')
      simp [pullback, indicator_of_notMem this, indicator_of_notMem hz']
  · filter_upwards [hD.cover] with z hz _ h0
    exact hz (mem_of_indicator_ne_zero h0)
  · exact hint.congr_fun (fun z hz => (indicator_of_mem hz.1 φ).symm) hD.measurableSet

omit [Countable Γ] hopen hsub hinv hR hφ hint in
/-- The translates of the tiling cover the fundamental set of the subgroup. -/
theorem inter_iUnion_image_ae_eq {D : Set ℂ} (hD : D ⊆ U) :
    (D ∩ ⋃ g, T g '' F : Set ℂ) =ᵐ[volume] D :=
  inter_iUnion_ae_eq hD h.cover

end Kleinian.Skinning
