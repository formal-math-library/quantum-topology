/-
The frames of open subsets of an oriented manifold.
-/
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding

/-!
# The frames of open subsets

Let `U ⊆ V` be open subsets of an oriented manifold.  The oriented frame bundle of `U` is an open
part of that of `V`: the frames at the points of `U`.

## Main definitions

* `FurtherNotions.SpinSurface.inclFrames h`: the inclusion of the frames of `U` in those of `V`.

## Main results

* `FurtherNotions.SpinSurface.isOpenEmbedding_inclFrames`, `FurtherNotions.SpinSurface.range_inclFrames`
* `FurtherNotions.SpinSurface.isPullback_inclusion`: a spin structure of `U` is the restriction of
  one of `V` when it is the composite with the map of the frames.
-/

open Set Topology Module Manifold TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {U V : Opens M}

omit [IsManifold I 1 M] in
/-- The differential of the inclusion of open subsets is the identity of the model space. -/
theorem mfderiv_inclusion (h : U ≤ V) (x : U) :
    mfderiv I I (fun x : U => (⟨x, h x.2⟩ : V)) x = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (fun x : U => (⟨x, h x.2⟩ : V)) x :=
    (contMDiff_inclusion (n := 1) h).mdifferentiableAt one_ne_zero
  have hv : MDifferentiableAt I I (Subtype.val : V → M) ⟨x, h x.2⟩ :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp x hv hd
  rw [mfderiv_opens_subtype_val] at h1
  exact h1.symm.trans (mfderiv_opens_subtype_val U x)

/-- The inclusion of open subsets preserves orientation. -/
theorem preserves_inclusion (h : U ≤ V) :
    (o.restrictOpens U).Preserves (o.restrictOpens V) (fun x : U => (⟨x, h x.2⟩ : V)) := by
  rw [Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_inclusion]
    rfl
  · exact Orientation.map_refl_apply (V := E) (o.toFun (x : M))

/-- The inclusion of the frames of the open subset `U` in the frames of the larger one `V`. -/
abbrev inclFrames (h : U ≤ V) :
    C(OrientedFrameBundle (o.restrictOpens U), OrientedFrameBundle (o.restrictOpens V)) :=
  push (preserves_inclusion h) (contMDiff_inclusion h)

/-- The included frames are the frames at the points of `U`. -/
theorem range_inclFrames (h : U ≤ V) :
    range (inclFrames (o := o) h) = {p | ((proj p : V) : M) ∈ U} := by
  refine (range_push (preserves_inclusion h) (contMDiff_inclusion h)).trans (Set.ext fun p => ?_)
  refine ⟨?_, fun hp => ⟨(⟨((proj p : V) : M), hp⟩ : U), rfl⟩⟩
  rintro ⟨x, hx⟩
  have h1 : (x : M) = (proj p : V) := congrArg Subtype.val hx
  show ((proj p : V) : M) ∈ U
  exact h1 ▸ x.2

/-- The frames of an open subset are an open part of the frames. -/
theorem isOpenEmbedding_inclFrames [FiniteDimensional ℝ E] (h : U ≤ V) :
    IsOpenEmbedding (inclFrames (o := o) h) := by
  have he : IsOpenEmbedding fun x : U => (⟨x, h x.2⟩ : V) :=
    IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal
      U.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨isEmbedding_push (preserves_inclusion h) (contMDiff_inclusion h) he.isEmbedding, ?_⟩
  rw [range_inclFrames]
  exact U.isOpen.preimage (continuous_subtype_val.comp proj.continuous)

/-- A spin structure of `U` is the restriction of a spin structure of `V` if it takes the value of
the latter on the included frames. -/
theorem isPullback_inclusion [ConnectedSpace U] [ConnectedSpace V] (h : U ≤ V)
    {q : OrientedFrameBundle (o.restrictOpens U)} {s : SpinStructureB (o.restrictOpens U) q}
    {t : SpinStructureB (o.restrictOpens V) (inclFrames h q)}
    (hst : t.1.comp (FundamentalGroup.map (inclFrames h) q) = s.1) :
    GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) s (fun x : U => (⟨x, h x.2⟩ : V)) t := by
  intro γ
  refine ⟨(inclFrames h).comp γ, fun z => ⟨rfl, fun i => rfl⟩, fun g g' hg hg' => ?_⟩
  exact (DFunLike.congr_fun hst g).symm.trans ((hg.map (inclFrames h)).map_eq t.1 hg')

end FurtherNotions.SpinSurface

end
