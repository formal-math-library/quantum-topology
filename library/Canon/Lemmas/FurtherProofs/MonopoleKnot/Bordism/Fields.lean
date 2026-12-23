/-
The vector fields of spin-c structures on necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Patches
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Slices

/-!
# The vector field on a neck

A spin-c structure on a neck is that of a vector field on the slice, which is unique up to homology.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_hasField`: the field exists.
* `FurtherProofs.MonopoleKnot.SpincBundle.HasField.homologous`: it is unique.
* `FurtherProofs.MonopoleKnot.SpincBundle.HasField.of_restrOpen`: it is determined on a part.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Y : FramedSlice} {c : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O : Set ℝ}
  {v w : (y : Y.Slice) → TangentSpace (𝓡 3) y}

/-- **A spin-c structure on a neck** is that of a vector field. -/
theorem SpincBundle.exists_hasField (S : SpincBundle T) (hO : O.OrdConnected)
    (hc : c.source = O ×ˢ univ) (h : Y.metric.cylinder.IsIdentification T c) :
    ∃ v, S.HasField c v := by
  obtain ⟨v, hv, h0, g, hg⟩ := exists_isIso_cylinderSpinors Y.isLocalFrameOn
    (contMDiffOn_univ.1 (Y.isLocalFrameOn.contMDiffOn 0))
    (fun y => (Y.isLocalFrameOn.linearIndependent (mem_univ y)).ne_zero 0) hO hc ⟨h.1, h.2, h.3⟩ S
  exact ⟨v, hv, h0, g, hg⟩

namespace SpincBundle.HasField

/-- The field is unique up to homology. -/
theorem homologous (hv : S.HasField c v) (hw : S.HasField c w) (hO : O.Nonempty)
    (hc : c.source = O ×ˢ univ) : SmoothEulerStructure.Homologous (𝓡 3) v w := by
  obtain ⟨hvs, hv0, g, hg⟩ := hv
  obtain ⟨hws, hw0, f, hf⟩ := hw
  have y : Y.Slice := Classical.arbitrary _
  have hO' : IsOpen O := by
    have h1 := c.open_source.preimage (Continuous.prodMk_left (X := ℝ) y)
    rw [hc] at h1
    simpa using h1
  refine (exists_isIso_cylinderSpinors_iff Y.isLocalFrameOn hvs hv0 hws hw0 hO' hO).1
    ⟨_, (hf.trans hg.symm).of_eqOnSource ⟨hc.symm.trans c.self_trans_symm.1.symm, fun x hx =>
      (c.left_inv (hc.ge hx)).symm⟩⟩

/-- Homologous fields belong to one structure. -/
theorem of_homologous (hv : S.HasField c v)
    (hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) Y.Slice)) (h0 : ∀ y, w y ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) v w) : S.HasField c w := by
  obtain ⟨hvs, hv0, g, hg⟩ := hv
  obtain ⟨f, hf⟩ := (exists_isIso_cylinderSpinors_iff Y.isLocalFrameOn hvs hv0 hw h0 isOpen_univ
    univ_nonempty).2 h
  exact ⟨hw, h0, _, (hf.trans hg).of_eqOnSource ⟨by simp, fun _ _ => rfl⟩⟩

/-- The field on a part of a neck is that on the neck. -/
theorem of_restrOpen (hO : O.OrdConnected) (hc : c.source = O ×ˢ univ)
    (h : Y.metric.cylinder.IsIdentification T c) {s : Set ℝ} (hs : IsOpen s)
    (hsO : (s ∩ O).Nonempty)
    (hv : S.HasField (c.restrOpen (Prod.fst ⁻¹' s) (hs.preimage continuous_fst)) v) :
    S.HasField c v := by
  obtain ⟨hvs, hv0, g, hg⟩ := hv
  obtain ⟨f, hf⟩ := SpincBundle.exists_isIso_cylinder
    (T := (sliceCover Y.isLocalFrameOn hvs hv0).toMetricFrame) ⟨h.1, h.2, h.3⟩ hO hc hs hsO hg
  exact ⟨hvs, hv0, f, hf⟩

end SpincBundle.HasField

end FurtherProofs.MonopoleKnot
