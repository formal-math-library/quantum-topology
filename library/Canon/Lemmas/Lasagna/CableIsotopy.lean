/-
The cables of a framed link up to isotopy.
-/
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer

/-!
# Cables of isotopic framed links

The cables of a framed link are made of parallels in a tube that frames it.  The tube is no choice:
isotopic links with the same framing numbers have isotopic cables, by one isotopy for all numbers of
copies.

## Main results

* `Lasagna.exists_isotopicRefl_cable`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The cables are those of the framed link.**  If two links in the 3-sphere are isotopic and
tubes of them that preserve orientation give their components the same framing numbers, then one
isotopy of the sphere carries every cable of the first to that of the second, with orientations and
framings. -/
theorem exists_isotopicRefl_cable (h : L.IsotopicB L') {T : Knot.Tube L} {T' : Knot.Tube L'}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = (T'.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ ∀ k, (cable T k).IsMappedTo Ξ (cable T' k) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.exists_diffeomorph_family_sphere
  have hi : Manifold.IsSmoothlyIsotopicRefl (Ψ 1) :=
    .of_family (Ψ := Ψ) hΨ (fun x => by rw [hΨ0]; rfl) fun _ => rfl
  have ho := Export.SphereGluing.preserves_of_isotopicRefl hi (Manifold.sphereOrientation 3)
  let T₁ : Knot.Tube L' := (T.mapDiffeo (Ψ 1)).copy L' fun i t => (hΨ1 i t).symm
  obtain ⟨Ξ, hΞ, hΞT⟩ := Export.SphereGluing.exists_isotopicRefl_tube T₁ T'
    (Knot.Tube.PreservesOrientation.mapDiffeo hT ho) hT' fun i =>
      (Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (Ψ 1) ho fun _ => rfl).trans (hf i)
  exact ⟨(Ψ 1).trans Ξ, hi.trans hΞ, isMappedTo_cable hΞT⟩

end Lasagna

end
