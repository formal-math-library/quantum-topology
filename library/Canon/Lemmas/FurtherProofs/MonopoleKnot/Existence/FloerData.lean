/-
Data of monopole Floer homology, and its groups, exist.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Admissible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Generic

/-!
# Data of monopole Floer homology exist

Monopole Floer homology is defined for each spin-c structure whose first Chern class is not torsion.

## Main results

* `FurtherProofs.MonopoleKnot.exists_floerData_of_exact`: data with the critical points of an
  exact perturbation.
* `FurtherProofs.MonopoleKnot.exists_isCheckHomology`: the groups.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Data exist** with the critical points of an exact perturbation, if these are irreducible and
non-degenerate. -/
theorem exists_floerData_of_exact {K : FramedSlice} {o : Manifold.Orientation (𝓡 3) K.Slice}
    (ho : ∀ y, ((K.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    {v : (y : K.Slice) → TangentSpace (𝓡 3) y}
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) K.Slice))) (h0 : ∀ y, v y ≠ 0) {θ : K.Slice → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ y, ‖θ y‖ = 1)
    (hd : IsTuraevClass.degree o K.isLocalFrameOn θ v ≠ 0) {ξ : K.Slice → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) :
    letI : MeasurableSpace K.Slice := borel K.Slice
    haveI : BorelSpace K.Slice := ⟨rfl⟩
    (∀ c, IsCriticalPoint K.isLocalFrameOn v (exactPerturbation K.isLocalFrameOn ξ) c →
      c.radius ≠ 0 ∧
        IsNondegenerate K.isLocalFrameOn v (exactPerturbation K.isLocalFrameOn ξ) c) →
    ∃ N : K.FloerData, N.field = v ∧ Nonempty (N.CriticalClass ≃
      CriticalClass K.isLocalFrameOn v (exactPerturbation K.isLocalFrameOn ξ)) := by
  borelize K.Slice
  intro hc
  have hf := not_hasFlatConnection K.isLocalFrameOn ho hv h0 hθ hθ1 hd
  let D : K.Datum := ⟨v, hv, h0, _, isTame_exactPerturbation hξ⟩
  obtain ⟨q, hq, hq', hqc⟩ := D.toSliceDatum.exists_isAdmissiblePerturbation_of_forall hf hξ hc
  let D' : K.Datum := ⟨v, hv, h0, q, hq⟩
  obtain ⟨d⟩ := nonempty_orientationData D'.toSliceDatum.contMDiff_field
    D'.toSliceDatum.field_ne_zero D'.toSliceDatum.isTame hq'.1
  let N : K.FloerData := ⟨D', hq', hq'.2.2 hf, d⟩
  exact ⟨N, rfl, ⟨N.classEquiv.trans
    (Quot.congr (Equiv.subtypeEquivRight hqc) fun _ _ => Iff.rfl)⟩⟩

/-- **The groups exist.** -/
theorem exists_isCheckHomology {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {θ : Y → ℂ} {k : ℤ} (hk : k ≠ 0) (h : HasChernValue o s θ k) :
    ∃ V : ModuleCat.{0} ℤ[X], IsCheckHomology o s V := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨e, he, u, q, hq, hf⟩ := exists_isFloerDatum hk h
  obtain ⟨hu, hs⟩ := hq.2.1
  obtain ⟨d⟩ := nonempty_orientationData hq.2.2.1 hu.2.1 hq.2.2.2.1 hq.2.2.2.2.1
  let N : (FramedSlice.mk Y e he).FloerData :=
    ⟨⟨u, hq.2.2.1, hu.2.1, q, hq.2.2.2.1⟩, hq.2.2.2.2, hq.2.2.2.2.2.2 hf, d⟩
  obtain ⟨σ, hσ⟩ := N.isRegular.exists_isGenericSection rfl N.isIrreducible (Classical.arbitrary Y)
  exact ⟨_, inferInstance, e, he, u, q, hq, d, _, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩

end FurtherProofs.MonopoleKnot
