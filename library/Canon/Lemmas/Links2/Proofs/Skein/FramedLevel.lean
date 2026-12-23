import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Basic
import Canon.Published2.FramedConfiguration

/-!
# Levels of a ribbon graph as configurations of framed points

A level of a ribbon graph is a family of points of the plane with vectors. It satisfies
`Canon.Skein.RibbonLevel.IsLevel` exactly when it is a configuration of framed points of the plane
in the sense of `Published2.FramedConfiguration.space`.

## Main results

* `Published2.Links.FramedLevel.isLevel_iff_mem_space`
-/

open scoped Manifold

namespace Published2.Links.FramedLevel

/-- A family of points of the plane `ℝ × ℝ` with vectors, for any set of indices, has pairwise
distinct points and non-zero vectors, in the sense of `Canon.Skein.RibbonLevel.IsLevel`, exactly
when the corresponding family of tangent vectors lies in the configuration space
`Published2.FramedConfiguration.space` of framed points of the plane. -/
theorem isLevel_iff_mem_space {ι : Type*} (c : Canon.Skein.RibbonLevel.Level ι) :
    Canon.Skein.RibbonLevel.IsLevel c ↔
      (fun i => ⟨(c i).1, (c i).2⟩ : ι → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈
        FramedConfiguration.space 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ι :=
  Iff.rfl

end Published2.Links.FramedLevel
