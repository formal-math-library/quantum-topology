/-
Gradient lines of little energy are slow and near a critical point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Conditions
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietTimes

/-!
# Quiet gradient lines are near a critical point

If the twisted critical points of a perturbed Chern-Simons function are nondegenerate and fall into
finitely many classes, a twisted gradient line is slow and near one of them at every time around
which it has little energy.

## Main results

* `FurtherProofs.PropertyP.IsRegularSystem.isQuietNear`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField)

noncomputable section

namespace FurtherProofs.PropertyP.IsRegularSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {G κ : Type*} [Group G] [Finite G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x : κ → Form M}

/-- **Quiet gradient lines are slow and near a critical point.** -/
theorem isQuietNear (h : IsRegularSystem P π q x) (ht : IsTwist e.toFun q) :
    IsQuietNear P π q x := by
  intro δ hδ
  obtain ⟨ε₁, hε₁, C, hC, h₁⟩ := exists_slow_of_energy P π
  obtain ⟨K, hK, hKb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨ε₂, hε₂, h₂⟩ := h.exists_near_of_energy ht 2 (ρ := δ / (K + 1)) (by positivity)
  refine ⟨min (min ε₁ (δ ^ 2 / C)) ε₂, by positivity, fun A hA hA' t hflow hE => ?_⟩
  have hflow' := fun s hs => hflow s (Ioo_subset_Icc_self hs)
  refine ⟨fun i y => ?_, ?_⟩
  · rw [← hflow t ⟨by linarith, by linarith⟩]
    refine le_of_sq_le_sq ((h₁ A hA (fun t => (hA' t).closed) t _ hflow'
      ((min_le_left _ _).trans (min_le_left _ _)) hE t (by norm_num) i y).trans ?_) hδ.le
    calc C * min (min ε₁ (δ ^ 2 / C)) ε₂ ≤ C * (δ ^ 2 / C) :=
          mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hC.le
      _ = δ ^ 2 := by field_simp
  · obtain ⟨j, u, hu, hj⟩ := h₂ A ⟨hA', hA⟩ t hflow' (hE.trans (min_le_right _ _))
    refine ⟨j, u, hu, fun a y =>
      (hKb _ ?_ y).trans ((mul_le_mul_of_nonneg_left (hj a) hK).trans ?_)⟩
    · exact ((hA' t).gaugeTransform ht e.isFrame hu a).1.sub (h.isConnection j a).1
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end FurtherProofs.PropertyP.IsRegularSystem
