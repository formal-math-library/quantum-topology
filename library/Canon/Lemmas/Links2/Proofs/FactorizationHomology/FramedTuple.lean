import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Framings
import Canon.Published2.FramedConfiguration

/-!
# Tuples of framed points of the plane

The proof of excision for factorization homology moves tuples of `r` distinct points of the plane
with a framing at each, a non-zero complex number.  They form the official ordered configuration
space of framed points of the plane.

## Main definition

* `Published2.Links.FactorizationHomology.framedTupleHomeomorph`
-/

open scoped Manifold
open _root_.FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- **Tuples of framed points.**  The space `FactorizationHomology.Bridge.FramedTuple r` is, for
every `r`, the official space of configurations of `r` framed points of the plane: the framing of a
point is the tangent vector at this point with the same coordinate. -/
def framedTupleHomeomorph (r : ℕ) :
    FramedTuple r ≃ₜ FramedConfiguration.space 𝓘(ℝ, ℂ) ℂ (Fin r) where
  toFun x := ⟨fun i => ⟨x.1.1 i, x.2.1 i⟩, x.1.2, x.2.2⟩
  invFun y := (⟨fun i => (y.1 i).proj, y.2.1⟩, ⟨fun i => (y.1 i).snd, y.2.2⟩)
  continuous_toFun := (continuous_pi fun i =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
  continuous_invFun := by
    have h (i : Fin r) : Continuous fun y : FramedConfiguration.space 𝓘(ℝ, ℂ) ℂ (Fin r) =>
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ) (y.1 i) :=
      (Homeomorph.continuous _).comp ((continuous_apply i).comp continuous_subtype_val)
    exact ((continuous_pi fun i => continuous_fst.comp (h i)).subtype_mk _).prodMk
      ((continuous_pi fun i => continuous_snd.comp (h i)).subtype_mk _)

end Published2.Links.FactorizationHomology
