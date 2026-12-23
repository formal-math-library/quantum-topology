import Canon.Bridge.Proofs.PL.Basic
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Step
import Canon.PL.Map.Witnesses.HalfSpace
import Canon.Published2.PLStructure.Compatible

/-!
# Compatible triangulations

`Canon.IsCompatibleOn K f L g U` says that over the set `U` the change from the triangulation `f` to
the triangulation `g` is piecewise affine.  It writes the change with an inverse of `g` that has an
arbitrary constant value outside the image of `g`.  The official
`Published2.PLStructure.IsCompatibleOver` also asks that over `U` the image of `f` lies in that of
`g`.

## Main results

* `Published2.Links.PiecewiseLinear.isCompatibleOver_iff`: the difference between the two.
* `Published2.Links.PiecewiseLinear.isCompatibleOn_iff`: they agree if `g` is onto.
-/

open Canon Function Geometry Set
open scoped Manifold

namespace Published2.Links.PiecewiseLinear

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {f : E → M}
  {L : SimplicialComplex ℝ F} {g : F → M} {U : Set M}

/-- A map on a subset of a finite-dimensional space is officially piecewise linear exactly when it
is piecewise affine in the sense of the proofs. -/
theorem isPLMap_iff_isPiecewiseAffineOn {h : E → F} {s : Set E} :
    PL.IsPLMap 𝓘(ℝ, F) (fun x : s => h x) ↔ IsPiecewiseAffineOn h s := by
  rw [PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt, PL.isPLMap_model_iff,
    continuousOn_iff_continuous_domRestrict]
  rfl

/-- **Compatible triangulations.**  Let the complexes lie in a finite-dimensional and in any normed
space, and let `g` be injective on the polyhedron of `L`.  Then `f` and `g` are officially
compatible over `U` exactly when they are so in the sense of the proofs and every point of `U` in
the image of `f` is in the image of `g`. -/
theorem isCompatibleOver_iff (hg : InjOn g L.space) :
    PLStructure.IsCompatibleOver K (fun x => f x) L (fun y => g y) U ↔
      IsCompatibleOn K f L g U ∧ f '' K.space ∩ U ⊆ g '' L.space := by
  have hs : {x : E | ∃ _ : x ∈ K.space, f x ∈ U} = K.space ∩ f ⁻¹' U :=
    Set.ext fun x => exists_prop
  rw [IsCompatibleOn, ← hs, ← isPLMap_iff_isPiecewiseAffineOn]
  constructor
  · rintro ⟨h, hh, hgh⟩
    refine ⟨?_, ?_⟩
    · convert hh with x
      obtain ⟨hx, he⟩ := hgh x
      exact (congrArg (invFunOn g L.space) he.symm).trans (hg.leftInvOn_invFunOn hx)
    · rintro _ ⟨⟨x, hx, rfl⟩, hU⟩
      obtain ⟨hy, he⟩ := hgh ⟨x, hx, hU⟩
      exact ⟨_, hy, he⟩
  · rintro ⟨h, hsub⟩
    refine ⟨_, h, fun x => ?_⟩
    have hx : f x ∈ g '' L.space := hsub ⟨⟨x, x.2.fst, rfl⟩, x.2.snd⟩
    exact ⟨invFunOn_mem hx, invFunOn_eq hx⟩

/-- If `g` is a triangulation of the whole space `M`, the two notions agree over every set. -/
theorem isCompatibleOn_iff (hg : BijOn g L.space univ) : IsCompatibleOn K f L g U ↔
    PLStructure.IsCompatibleOver K (fun x => f x) L (fun y => g y) U := by
  rw [isCompatibleOver_iff hg.injOn, and_iff_left]
  exact fun x _ => hg.surjOn (mem_univ x)

end Published2.Links.PiecewiseLinear
