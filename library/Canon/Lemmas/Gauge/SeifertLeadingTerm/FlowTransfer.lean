/-
The spectral flow of a fibre class from that of one connection.
-/
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Lemmas.Gauge.TwistedSignature.FlowTransfer

/-!
# The flow of a fibre class

Two flat irreducible connections with the same fibre data are gauge equivalent, so their spectral
flows agree modulo four. A congruence for the flow of one of them therefore holds for all, and
for every metric that does not change the class modulo four of this one.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.flow_modEq_of_representative`: the transfer.
* `Manifold3.SeifertBlocks.IsPresentation.flow_modEq_flowValue`: the values of all fibre classes.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Gauge Gauge.SeifertLeadingTerm

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks.IsPresentation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
  {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- **From one representative to all.** If the flow of one connection with the fibre data `d` for
some metric is `v` modulo four and its class modulo four is the same for `g`, then the flow of
every connection with these data for `g` is `v` modulo four. -/
theorem flow_modEq_of_representative (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {A₀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} {d : ℕ × (Fin 3 → ℕ)}
    (hA₀ : A₀.IsFlat) (hi₀ : A₀.IsIrreducible) (hd₀ : B.HasFibreData A₀ d)
    (hA : A.IsFlat) (hd : B.HasFibreData A d) {v : ℤ} {j₀ j : ZMod 8}
    (hj : IsSpectralFlow g o A₀ j)
    (hmetric : ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) j =
      ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) j₀)
    (hv : (j₀.val : ℤ) ≡ v [ZMOD 4]) {i : ZMod 8} (hi : IsSpectralFlow g o A i) :
    (i.val : ℤ) ≡ v [ZMOD 4] :=
  (Gauge.val_modEq_of_castHom_eq (((hj.castHom_eq_of_gaugeEquivalent_closed
    (P.gaugeEquivalent hβ hA₀ hi₀ hA hd₀ hd) hi)).trans hmetric)).trans hv

/-- **The values of all fibre classes.** Let each class have one connection whose flow for one
metric is its value modulo four, and let the class modulo four of a flat irreducible connection be
the same for all metrics. Then every flat irreducible connection has that value for every
metric. -/
theorem flow_modEq_flowValue (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hmetric : ∀ (g₀ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x))
      (A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)), A.IsFlat →
      A.IsIrreducible → ∀ j₀ j : ZMod 8, IsSpectralFlow g₀ o A j₀ → IsSpectralFlow g o A j →
      ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) j =
        ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) j₀)
    (hvalue : ∀ d ∈ classes (fun i => (β i).toNat) (fun i => -α i),
      ∃ (g₀ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x))
        (A₀ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (j₀ : ZMod 8),
        A₀.IsFlat ∧ A₀.IsIrreducible ∧ B.HasFibreData A₀ d ∧ IsSpectralFlow g₀ o A₀ j₀ ∧
          (j₀.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4])
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hAd : B.HasFibreData A d) {i : ZMod 8} (hi : IsSpectralFlow g o A i) :
    (i.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4] := by
  obtain ⟨g₀, A₀, j₀, hA₀, hi₀, hd₀, hj₀, hv⟩ := hvalue d hd
  obtain ⟨j, hj⟩ := exists_isSpectralFlow_closed g o A₀
  exact P.flow_modEq_of_representative hβ g hA₀ hi₀ hd₀ hA hAd hj
    (hmetric g₀ A₀ hA₀ hi₀ j₀ j hj₀ hj) hv hi

end Manifold3.SeifertBlocks.IsPresentation

end
