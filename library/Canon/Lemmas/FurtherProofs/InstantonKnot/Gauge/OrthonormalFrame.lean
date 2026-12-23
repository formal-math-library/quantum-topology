/-
Global orthonormal frames.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented

/-!
# Global orthonormal frames

An oriented manifold with a global frame has a global frame which is orthonormal for a given metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isOriented_ofFrame_iff`: positive frames.
* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.exists_isIsometry_ofFrame`: orthonormal
  frames.
-/

open scoped Manifold ContDiff
open Set Manifold Module

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {o : Manifold.Orientation I M} {T : MetricFrame I M n}
  {e : Fin n → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- The frames of another metric are positive, too. -/
theorem IsOriented.stretch (hT : T.IsOriented o) (G : T.Stretch) : (T.stretch G).IsOriented o := by
  obtain ⟨rfl, h⟩ := hT
  exact ⟨rfl, fun x => frameSign_sum_smul (h x) (G.det_pos x)⟩

/-- A global frame is positive if the bases in it are. -/
theorem isOriented_ofFrame_iff (hn : finrank ℝ E = n) : (ofFrame he).IsOriented o ↔
    ∀ x, ((he.toBasisAt (mem_univ x)).reindex (finCongr hn.symm)).orientation = o.toFun x := by
  subst hn
  refine ⟨fun ⟨_, h⟩ x => ?_, fun h => ⟨rfl, fun x => ?_⟩⟩
  · obtain ⟨b, hb, hbo⟩ := exists_basis_of_frameSign_eq_one (h x)
    rw [← hbo]
    refine congrArg _ (DFunLike.coe_injective (hb.trans (funext fun i => ?_)).symm)
    simp
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (frameSign_basis_of_eq (h x))
    simp

include he in
/-- **Orthonormal frames.**  An oriented manifold with a global frame has one which is orthonormal
for a given metric. -/
theorem IsOriented.exists_isIsometry_ofFrame (hT : T.IsOriented o) (h : (ofFrame he).IsOriented o) :
    ∃ (f : Fin n → (x : M) → TangentSpace I x) (hf : IsLocalFrameOn I E ∞ f univ),
      (ofFrame hf).IsOriented o ∧ T.IsIsometry (ofFrame hf) (.refl M) := by
  obtain ⟨G, -, hG⟩ := exists_isIsometry_stretch (φ := fun _ => 1)
    (hT.isPositive h (j := .refl M) contMDiffOn_id contMDiffOn_id fun x _ => o.preservesAt_id x)
    contMDiff_const (fun _ => zero_le_one) (fun _ => le_rfl) (subset_univ _)
  have hf : IsLocalFrameOn I E ∞ ((ofFrame he).stretch G).frame univ :=
    (((ofFrame he).stretch G).isLocalFrameOn ()).congr fun i x _ => by
      show ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • _ = _
      simp [Matrix.one_apply]
  exact ⟨_, hf, h.stretch G, contMDiffOn_id, contMDiffOn_id, fun x _ =>
    (hG isOpen_univ fun _ _ => rfl).exists_turn x ⟨trivial, trivial⟩⟩

end FurtherProofs.InstantonKnot.MetricFrame
