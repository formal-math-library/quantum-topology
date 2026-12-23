/-
Flat systems of critical points in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.FlatSystem

/-!
# Flat systems in another frame

If the critical points of a slice term are flat and regular, then so are those of the term with the
same function in another frame.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsFlatSystem.moved`: the system in the other frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons matForm)

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] {G κ : Type*} [Group G] [Finite G]
  [MulAction G N] {q : G → ℍ[ℝ]} {S : SliceTerm e.isFrame q} {x : κ → Form N} {m m' : κ → ℝ} {c : ℝ}

/-- **The flat system in another frame**, with levels which differ by a constant. -/
theorem IsFlatSystem.moved (hS : S.IsFlatSystem x m) (ht : IsTwist e.toFun q)
    (ht' : IsTwist f.toFun q) (hm : ∀ k, m' k = m k + c) :
    (S.moved ht ht').IsFlatSystem (fun k => matForm (e.transition f) (x k)) m' := by
  have hc : ∀ k, chernSimons f (matForm (e.transition f) (x k)) = chernSimons e (x k) := fun k =>
    chernSimons_matForm e f fun i => ⟨((hS.isCritical k).1 i).1, ((hS.isCritical k).1 i).2.1⟩
  have hT : ∀ {A : Form N}, IsConnection (𝓡 3) q A →
      IsConnection (𝓡 3) q (matForm (f.transition e) A) := fun hA =>
    hA.matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  refine ⟨hS.isHolonomyGradient.moved ht ht', fun k => isCritical_moved_iff.2 (hS.isCritical k),
    fun k => ?_, fun k => (hS.isRegular k).moved hS.isHolonomyGradient (hS.isCritical k) ht ht',
    fun A hA => exists_gaugeTransform_eq_of_moved hS.exists_gaugeTransform_eq hA,
    fun k l h => hS.eq_of_isGaugeEquivalent k l ?_, ?_, fun k l n h => ?_, fun k l h => ?_,
    fun k g => ?_⟩
  · rw [moved_toFun_matForm, hS.toFun_eq_zero, matForm_zero_right]
  · obtain ⟨u, hu, h⟩ := h
    rw [gaugeTransform_matForm_transition] at h
    refine ⟨u, hu, ?_⟩
    rw [← matForm_transition_symm e f (gaugeTransform _ u _), h, matForm_transition_symm]
  · obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
    refine ⟨β, fun A hA => ?_⟩
    rw [← matForm_transition_symm f e A, moved_function]
    exact hβ _ (hT hA)
  · rw [moved_function, moved_function, hc, hc] at h
    rw [hc, hc, hm, hm]
    linarith [hS.one_le k l n h]
  · rw [moved_function, moved_function] at h
    rw [hm, hm, hS.level_eq k l h]
  · obtain ⟨u, hu, h⟩ := hS.isGaugeEquivalent_conj k g
    refine ⟨u, hu, (gaugeTransform_matForm_transition u _).trans (h ▸ funext₂ fun i y => ?_)⟩
    simp only [matForm, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

end FurtherProofs.PropertyP.SliceTerm
