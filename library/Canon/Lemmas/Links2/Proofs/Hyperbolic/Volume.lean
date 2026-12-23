/-
The hyperbolic volume of a space: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot

/-!
# Hyperbolic volumes

`Canon.HasHyperbolicVolume X v` says that a group of isometries of hyperbolic 3-space which
uniformises `X` has a fundamental domain of measure `v`.  The official
`Hyperbolic.CompleteStructure.volume` is the volume of a complete hyperbolic structure on `X`, and
`Hyperbolic.volume X` is the infimum of these volumes.

## Main results

* `Published2.Links.HyperbolicVolume.hasHyperbolicVolume_iff`: a space has the hyperbolic volume `v`
  exactly when a complete hyperbolic structure on it has the volume `v`, for every space.
* `Published2.Links.HyperbolicVolume.hasHyperbolicVolume_iff_volume_eq`: on an orientable
  3-manifold this says that `Hyperbolic.volume X` is `v`.
-/

open Hyperbolic

namespace Published2.Links.HyperbolicVolume

variable {X : Type*} [TopologicalSpace X] {v : ℝ}

/-- **The two notions of hyperbolic volume agree.**  A topological space has the hyperbolic volume
`v`, measured on a fundamental domain, if and only if `v` is nonnegative and is the volume of a
complete hyperbolic structure on the space. -/
theorem hasHyperbolicVolume_iff : Canon.HasHyperbolicVolume X v ↔
    0 ≤ v ∧ ∃ S : CompleteStructure X, S.volume = ENNReal.ofReal v := by
  refine ⟨fun h => ⟨h.1, CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume h⟩, ?_⟩
  rintro ⟨hv, S, hS⟩
  have h := S.hasHyperbolicVolume (hS ▸ ENNReal.ofReal_lt_top)
  rwa [hS, ENNReal.toReal_ofReal hv] at h

/-- On an orientable 3-manifold the hyperbolic volumes in the sense of fundamental domains are the
finite values of the official `Hyperbolic.volume`: there is at most one. -/
theorem hasHyperbolicVolume_iff_volume_eq (hX : Canon.IsOrientableManifold 3 X) :
    Canon.HasHyperbolicVolume X v ↔ 0 ≤ v ∧ Hyperbolic.volume X = ENNReal.ofReal v := by
  refine ⟨fun h => ⟨h.1, volume_eq_ofReal_of_hasHyperbolicVolume hX h⟩, ?_⟩
  rintro ⟨hv, h⟩
  obtain ⟨S, hS⟩ : ∃ S : CompleteStructure X, S.volume < ⊤ :=
    iInf_lt_iff.1 (h.trans_lt ENNReal.ofReal_lt_top)
  have hS' := S.hasHyperbolicVolume hS
  rwa [← toReal_volume_of_hasHyperbolicVolume hX hS', h, ENNReal.toReal_ofReal hv] at hS'

end Published2.Links.HyperbolicVolume
