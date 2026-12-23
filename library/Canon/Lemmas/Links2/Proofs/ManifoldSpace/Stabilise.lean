import Canon.CobordismProgram.Submanifolds.Proofs.Stabilise
import Canon.Lemmas.Analysis.StarProjection
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Structure
import Canon.Published2.ManifoldSpace.Stabilise

/-!
# Stabilisation of spaces of submanifolds

A linear isometry of Euclidean spaces and a map of the values of two kinds of fields carry the
submanifolds of one space with a field to those of the other.  The proofs and the official notion do
this in the same way.  For the inclusion of `ℝ^N` in `ℝ^(N + 1)` this is the stabilisation.

## Main definition

* `Published2.Links.ManifoldSpace.mapValuePlane`: the map of planes with a value.

## Main results

* `Published2.Links.ManifoldSpace.member_pushforward`: linear isometries.
* `Published2.Links.ManifoldSpace.pushforward_confined`: the stabilisation of confined submanifolds.
* `Published2.Links.ManifoldSpace.stabilise_confined`: the stabilisation of the submanifolds of
  `ℝ^k × (-1, 1)^(N - k)`.
-/

open CategoryTheory CobordismProgram.Submanifolds HigherBord Set
open Published2.ManifoldSpace

noncomputable section

namespace Published2.Links.ManifoldSpace

section Isometry

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] {D : FieldKind E}
  {D' : FieldKind E'} {d : ℕ} (f : E →ₗᵢ[ℝ] E') {j : D.Value → D'.Value} (hjc : Continuous j)
  (hj : ∀ W y, D.IsAdmissible W y → D'.IsAdmissible (W.map f.toLinearMap) (j y))

/-- The map of planes with a value that is given by a linear isometry `f` of the planes and a map
`j` of the values. -/
def mapValuePlane : C(ValuePlane D d, ValuePlane D' d) where
  toFun y := ⟨(⟨_, StarProjection.isStarProjection_map f y.1.1.2.1,
    (StarProjection.finrank_range_map f _).trans y.1.1.2.2⟩, j y.1.2),
      (congrArg (D'.IsAdmissible · (j y.1.2)) (StarProjection.range_map f _)).mpr (hj _ _ y.2)⟩
  continuous_toFun := by
    have h : Continuous fun y : ValuePlane D d => y.1 := continuous_subtype_val
    exact ((((StarProjection.continuous_map f).comp
      (continuous_subtype_val.comp h.fst)).subtype_mk _).prodMk (hjc.comp h.snd)).subtype_mk _

theorem planeOf_mapValuePlane (y : ValuePlane D d) :
    planeOf (mapValuePlane f hjc hj y) = (planeOf y).map f.toLinearMap :=
  StarProjection.range_map f _

/-- The graph of a member that the proofs carry along a linear isometry is the image of its
graph. -/
theorem graph_pushMember {P : Type} [TopologicalSpace P] {v : P → Member D}
    (hv : IsFamily D d univ v) {r : E' →L[ℝ] E} (hr : ∀ e, r (f e) = e) (s : P) :
    graph d (pushMember f.toContinuousLinearMap r j (v s)) =
      Prod.map f (mapValuePlane f hjc hj) '' graph d (v s) := by
  have hr' : ∀ e, r (f.toContinuousLinearMap e) = e := hr
  have hT {e : E} (he : e ∈ carrier (v s)) :
      tangentSpace (carrier (pushMember f.toContinuousLinearMap r j (v s))) (f e) =
        (tangentSpace (carrier (v s)) e).map f.toLinearMap := by
    rw [carrier_pushMember hr']
    exact (isFamily_iff.1 hv).1.tangentSpace_image (f := f.toContinuousLinearMap) f.injective he
  ext ⟨e, y⟩
  constructor
  · rintro ⟨hy, hp⟩
    have he : e ∈ carrier (pushMember f.toContinuousLinearMap r j (v s)) :=
      Option.isSome_iff_exists.2 ⟨_, hy⟩
    rw [carrier_pushMember hr'] at he
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨⟨e, z⟩, hz, rfl⟩ := (fst_image_graph hv s).ge he
    refine ⟨(e, z), hz, Prod.ext rfl (Subtype.ext (Prod.ext
      (RealGrassmannian.eq_of_toSubmodule_eq ?_) (Option.some_injective _ ?_)))⟩
    · refine (planeOf_mapValuePlane f hjc hj z).trans (Eq.trans ?_ hp.symm)
      exact (congrArg _ hz.2).trans (hT he).symm
    · exact ((pushMember_apply_incl hr' _ _).trans (congrArg (Option.map j) hz.1)).symm.trans hy
  · rintro ⟨⟨e, z⟩, hz, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have he : e ∈ carrier (v s) := Option.isSome_iff_exists.2 ⟨_, hz.1⟩
    refine ⟨?_, (planeOf_mapValuePlane f hjc hj z).trans ((congrArg _ hz.2).trans (hT he).symm)⟩
    exact (pushMember_apply_incl hr' _ _).trans (congrArg (Option.map j) hz.1)

/-- **Linear isometries.**  Let `W` be the official family of a family `v` of the proofs.  The
official map for a linear isometry `f` takes `W` to the official family of the one that the proofs
obtain by carrying the members of `v` along `f`. -/
theorem member_pushforward {P : TopCat.{0}ᵒᵖ} {v : P.unop → Member D} (hv : IsFamily D d univ v)
    (W : (structuredFamilies ⊤ d univ planeOf).obj P) (h : ∀ s, W.member s = graph d (v s))
    {r : E' →L[ℝ] E} (hr : ∀ e, r (f e) = e) (s : P.unop) :
    StructuredFamily.member ((pushforward ⊤ d (f := f.toContinuousLinearMap) f.injective
      (mapValuePlane f hjc hj) (planeOf_mapValuePlane f hjc hj)).app P W) s =
        graph d (pushMember f.toContinuousLinearMap r j (v s)) :=
  (congrArg _ (h s)).trans (graph_pushMember f hjc hj hv hr s).symm

end Isometry

variable {N d k : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))}
  {D' : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} {j : D.Value → D'.Value} (hjc : Continuous j)
  (hj : ∀ W y, D.IsAdmissible W y → D'.IsAdmissible (W.map (inclSucc N).toLinearMap) (j y))

/-- The inclusion of `ℝ^N` in `ℝ^(N + 1)` of the proofs is the official one. -/
theorem inclSucc_eq (N : ℕ) :
    inclSucc N = (EuclideanSpace.stageInclusion N).toContinuousLinearMap := by
  ext e i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [inclSucc_last]
    exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
  · rw [inclSucc_castSucc]
    exact (Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _).symm

include hj in
theorem isAdmissible_map_stageInclusion (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (y : D.Value)
    (h : D.IsAdmissible W y) :
    D'.IsAdmissible (W.map (EuclideanSpace.stageInclusion N).toLinearMap) (j y) := by
  have h' := hj W y h
  rwa [inclSucc_eq] at h'

/-- **Stabilisation of all confined submanifolds.**  Let `x` be a simplex of the space of confined
submanifolds of the proofs, and `W` its official family.  The official map for the inclusion of
`ℝ^N` in `ℝ^(N + 1)` takes `W` to the official family of the stabilisation of `x` in the proofs. -/
theorem pushforward_confined {l : SimplexCategoryᵒᵖ} (x : (confinedSpace D d k).obj l)
    (W : (structuredFamilies ⊤ d univ planeOf).obj (SimplexCategory.toTop₀.op.obj l))
    (h : ∀ s, W.member s = graph d (x.1 s)) (s) :
    StructuredFamily.member ((pushforward ⊤ d
      (f := (EuclideanSpace.stageInclusion N).toContinuousLinearMap)
      (EuclideanSpace.stageInclusion N).injective
      (mapValuePlane (EuclideanSpace.stageInclusion N) hjc (isAdmissible_map_stageInclusion hj))
      (planeOf_mapValuePlane _ _ _)).app _ W) s =
        graph d (((confinedStabilise d k j hjc hj).app l x).1 s) := by
  refine (member_pushforward _ hjc (isAdmissible_map_stageInclusion hj) x.2.1 W h
    (r := projSucc N) (fun e => ?_) s).trans ?_
  · exact (congrArg (fun ι : _ →L[ℝ] _ => projSucc N (ι e)) (inclSucc_eq N)).symm.trans
      (projSucc_inclSucc e)
  · rw [← inclSucc_eq]
    rfl

/-- **Stabilisation in `ℝ^k × (-1, 1)^(N - k)`.**  Let `x` be a simplex of the space of confined
submanifolds of the proofs of which the members lie in this set, and `W` its official family.  The
official stabilisation of `W` is the stabilisation of `x` in the proofs. -/
theorem stabilise_confined {l : SimplexCategoryᵒᵖ} (x : (confinedSpace D d k).obj l)
    (W : (confined ⊤ d k (planeOf : ValuePlane D d → _)).toFunctor.obj
      (SimplexCategory.toTop₀.op.obj l)) (h : ∀ s, W.1.member s = graph d (x.1 s)) (s) :
    StructuredFamily.member ((stabilise ⊤ d k
      (mapValuePlane (EuclideanSpace.stageInclusion N) hjc (isAdmissible_map_stageInclusion hj))
      (planeOf_mapValuePlane _ _ _)).app _ W).1 s =
        graph d (((confinedStabilise d k j hjc hj).app l x).1 s) :=
  pushforward_confined hjc hj x W.1 h s

end Published2.Links.ManifoldSpace
