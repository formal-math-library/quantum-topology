/-
Nice diagrams by isotopies, for a sphere as boundary.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.NiceSystem
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.SurfaceSystem

/-!
# Nice diagrams by isotopies

Fingers of the β-circles of a diagram with sphere boundary are isotopies with compact support off
the puncture.  So an isotopy of the surface that fixes a neighbourhood of the puncture carries the
β-circles to those of a nice system.

## Main results

* `FurtherProofs.BorderedSphere.exists_isotopy_isNice`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer
open Canon.Floer.Heegaard
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FurtherProofs.BorderedSphere

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] surfaceFrame pointed

variable {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)

/-- The systems of curves reached from the circles of the diagram by an isotopy of the β-circles
that fixes a neighbourhood of the puncture. -/
def IsReached (c : CurveSystem (pointed H).surface
    ((pointed H).genus + (pointed H).numBasepoints - 1) (pointed H).numBasepoints) : Prop :=
  (∃ P, (pointed H).IsCurveChange c P) ∧ c.alpha = (pointed H).curves.alpha ∧
    c.base = (pointed H).curves.base ∧
    ∃ N ∈ 𝓝 H.puncture, ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) N,
      ∀ j, c.beta j = A.map 1 '' range (H.beta j)

/-- A finger leads from a system to another one. -/
theorem IsReached.exists_isFingered {c : CurveSystem (pointed H).surface
      ((pointed H).genus + (pointed H).numBasepoints - 1) (pointed H).numBasepoints}
    (hc : IsReached H c) (χ : c.FingerChart (pointed H).orientation) :
    ∃ d, IsReached H d ∧ χ.IsFingered d := by
  obtain ⟨⟨P, hP⟩, ha, hb, N, hN, A, hA⟩ := hc
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩ := hP
  obtain ⟨d, P', f, ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩, -, hf, hiso, hdb⟩ :=
    PointedHeegaardDiagram.exists_fingerMove { pointed H with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := ht
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ } χ
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hKc, hout⟩ := hiso
  refine ⟨d, ⟨⟨P', hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩, hf.alpha_eq.trans ha,
    hf.base_eq.trans hb, ?_⟩, hf⟩
  have hp : H.puncture ∈ Kᶜ := fun h => by
    have := χ.base_notMem (0 : Fin 1)
    rw [hb] at this
    exact this (hKc h)
  let B : AmbientIsotopy 𝓘(ℝ, ℂ) (M := H.Surface) Kᶜ :=
    { map := fun x => (surfaceFrame H).toComplexDiffeomorph (Φ x)
      contMDiff_map := (surfaceFrame H).contMDiff_dom_complex hΦ
      contMDiff_symm := (surfaceFrame H).contMDiff_dom_complex hΦ'
      map_zero := h0
      map_eq_self := fun x z hz => hout x z hz }
  obtain ⟨D, hD⟩ := (A.restrict (P := N ∩ Kᶜ) inter_subset_left).exists_trans inter_subset_right B
  refine ⟨N ∩ Kᶜ, inter_mem hN (hK.isClosed.isOpen_compl.mem_nhds hp), D, fun j => ?_⟩
  rw [hdb, hA, ← image_comp]
  exact image_congr fun x _ => ((hD x).1).symm

/-- **An isotopy to a nice system.** -/
theorem exists_isotopy_isNice : ∃ c, IsReached H c ∧ c.IsNice (pointed H).orientation :=
  exists_isNice_of_fingers (fun _ hc => hc.1) (fun _ hc χ => hc.exists_isFingered H χ)
    ⟨⟨_, (pointed H).isCurveChange_self⟩, rfl, rfl, univ, univ_mem, .refl, fun j => by
      exact (image_id _).symm⟩

end FurtherProofs.BorderedSphere

end
