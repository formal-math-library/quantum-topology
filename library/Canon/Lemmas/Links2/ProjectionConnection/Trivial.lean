import Canon.Published2.ProjectionConnection

/-!
# Trivial bundles as direct summands

## Main definitions

* `Published2.ProjectionConnection.Summand.ofTrivial`: a trivial bundle as a direct summand of
  another one, for smooth families of linear maps of the fibres.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ProjectionConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A trivial bundle as a direct summand of another one, for a smooth family `J` of linear maps of
the fibres and a smooth family `L` of left inverses. -/
def Summand.ofTrivial (J : M → F →L[ℝ] W) (L : M → W →L[ℝ] F) (h : ∀ x v, L x (J x v) = v)
    (hJ : ContMDiff I 𝓘(ℝ, F →L[ℝ] W) ∞ J) (hL : ContMDiff I 𝓘(ℝ, W →L[ℝ] F) ∞ L) :
    Summand I F (Trivial M F) W where
  incl := J
  proj := L
  proj_incl := h
  contMDiff_incl := by
    have h2 : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ fun v : TotalSpace F (Trivial M F) => v.2 :=
      fun v => ((contMDiffAt_totalSpace (f := id)).1 contMDiffAt_id).2
    exact (hJ.comp (Bundle.contMDiff_proj _)).clm_apply h2
  contMDiff_proj p := contMDiffAt_totalSpace.2
    ⟨contMDiffAt_fst, (hL.comp contMDiff_fst).clm_apply contMDiff_snd p⟩

end Published2.ProjectionConnection
