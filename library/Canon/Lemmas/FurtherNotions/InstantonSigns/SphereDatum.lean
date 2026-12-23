/-
The three-sphere with a tame perturbation as an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Tame perturbations over an orbifold

The three-sphere with a metric of cone angle `π` along a link is a closed orbifold, and the singular
connections are the connections of a bundle over it.  A tame perturbation is a function of these
connections with a gradient.

## Main result

* `SingularInstanton.IsTame.exists_sliceDatum`.
-/

open scoped Manifold Quaternion
open Set

namespace SingularInstanton

open FurtherProofs.Orbifold OrbifoldSpace

/-- Without a perturbation the conditions on tame perturbations hold. -/
theorem IsTame.zero {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} (hf : IsTame V G A₀ f) :
    IsTame V G A₀ fun _ => 0 := by
  obtain ⟨h, F, C, hC, -⟩ := hf
  exact ⟨h, F, C, hC, 0, by simp [perturbationSequences], fun _ _ => by simp⟩

set_option maxSynthPendingDepth 3 in
/-- **The three-sphere with a tame perturbation** is a closed orbifold with a bundle and a slice
term.  The term without a perturbation and the complex structure of a vector field are defined over
it, too. -/
theorem IsTame.exists_sliceDatum {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {M : Form}
    {f : Form → ℝ} (hf : IsTame Γ.complement G M f) (hG : IsOrbifoldMetric Γ G)
    (hM : IsSingularModel Γ M) (J : TangentField Γ.link) :
    ∃ (N : SliceDatum (𝓡 3)) (R : Gram) (r : N.Slice → ℍ[ℝ]) (v : N.UnitForm)
        (S : SliceTerm N.bundle), CompactSpace (Cover (𝓡 3) N.Slice) ∧
      IsSphere Γ.complement G M R N.bundle r ∧ IsTermOf Γ.complement R r G M f N.term ∧
        IsTermOf Γ.complement R r G M (fun _ => 0) S ∧
          ∀ x, r x ∈ Γ.complement → v.toFun x = -readField G R r (unitField G J.toFun) x := by
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hM
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨P, -, hP⟩ := h.exists_sliceTerm_of_isTame (fun _ => mem_regular_coneSphere hζ) hf
  obtain ⟨S, -, hS⟩ := h.exists_sliceTerm_of_isTame (fun _ => mem_regular_coneSphere hζ) hf.zero
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := P }
  have hN : IsSphere Γ.complement G M R N.bundle fun x : N.Slice => x.1 := h
  obtain ⟨v, -, hv, -⟩ := SliceDatum.exists_unitForm_readField (N := N) (j := .refl _) hζ
    (fun _ => ⟨.refl _, contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩) hN J
  exact ⟨N, R, fun x => x.1, v ⟨1, by simp⟩, S, inferInstanceAs
    (CompactSpace (Cover (𝓡 3) (ConeSphere ζ))), hN, h.isTermOf hP, h.isTermOf hS, hv⟩

end SingularInstanton
