import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.GluedPair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Chern

/-!
# Chern classes of deformed pairs

A pair of the target read on a piece, isotopic to a pair of the piece off finitely many points
and a part of the boundary, has the first Chern class of that pair there: rational classes of
degree two are detected off finitely many interior points and the boundary.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.IsDeformedTo.map_isRationalImage_eq`: the rational
  images. -/

open scoped Manifold ContDiff

open Set AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {Z X : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z] [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oZ : Manifold.Orientation (𝓡∂ 4) Z} {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Z → X}
  {S : AlmostComplexPair oZ} {S' : AlmostComplexPair oX}

omit [CompactSpace Z] in
/-- Finitely many points and the boundary are straight at interior points. -/
theorem isStraightAt_finite_union_boundary {P : Set Z} (hP : P.Finite) {p : Z}
    (hp : (𝓡∂ 4).IsInteriorPoint p) : IsStraightAt (P ∪ (𝓡∂ 4).boundary Z) p := by
  have hb : IsClosed ((𝓡∂ 4).boundary Z) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := Z) (n := ∞) (by simp)
  refine isStraightAt_of_graph (i := 0) hp (O := (P \ {p} ∪ (𝓡∂ 4).boundary Z)ᶜ)
    (G := ⟨fun t => Function.update (fun j => extChartAt (𝓡∂ 4) p p j) 0 t,
      continuous_const.update 0 continuous_id⟩)
    ((hP.subset sdiff_subset).isClosed.union hb).isOpen_compl
    (fun h => h.elim (fun h => h.2 rfl)
      fun h => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hp h) ?_ ?_
  · intro x hx _ k
    obtain rfl : x = p := by
      by_contra hne
      exact hx.2 (hx.1.elim (fun h => Or.inl ⟨h, hne⟩) Or.inr)
    exact congrFun (Function.update_eq_self 0 _).symm k
  · exact fun k => congrFun (Function.update_eq_self 0 _).symm k

/-- **A pair deformed into another off finitely many points and a part of the boundary has its
first Chern class**, rationally. -/
theorem IsDeformedTo.map_isRationalImage_eq (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (ho : oZ.Preserves oX j) {B : Set Z} (hB : B ⊆ (𝓡∂ 4).boundary Z)
    (hd : IsDeformedTo j S S' ((S.punctures : Set Z) ∪ B)ᶜ)
    {c : relativeCohomology ℤ Z ℤ (∅ : Set Z) 2} {c' : relativeCohomology ℤ X ℤ (∅ : Set X) 2}
    (hc : S.IsChernClass c) (hc' : S'.IsChernClass c')
    {d : relativeCohomology ℚ Z ℚ (∅ : Set Z) 2} {d' : relativeCohomology ℚ X ℚ (∅ : Set X) 2}
    (hd₁ : IsRationalImage c d) (hd' : IsRationalImage c' d') :
    relativeCohomology.map ℚ ℚ 2 (⟨j, hj.continuous⟩ : C(Z, X))
      (mapsTo_empty _ (∅ : Set X)) d' = d := by
  obtain ⟨H, hH, hH0, hP', hH1⟩ := hd
  let K : Set Z := (S.punctures : Set Z) ∪ (𝓡∂ 4).boundary Z
  have hK : IsClosed K := S.punctures.finite_toSet.isClosed.union
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (M := Z) (n := ∞) (by simp))
  have hsub : Kᶜ ⊆ ((S.punctures : Set Z) ∪ B)ᶜ :=
    compl_subset_compl.2 (union_subset_union_right _ hB)
  have hh : ∀ x ∈ Kᶜ, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x := fun x hx =>
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho x).isLocalDiffeomorphAt
      (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => hx (Or.inr hb))
      (Filter.Eventually.of_forall fun y => hj y)
  let f : C(↥Kᶜ, X) := (⟨j, hj.continuous⟩ : C(Z, X)).comp (subsetInclusion Kᶜ)
  have e := AlmostComplexPair.map_isRationalImage_eq (S := S) (S' := S') hK.isOpen_compl hh
    (fun x hx hp => hx (Or.inl hp)) (fun x hx => hP' x (hsub hx)) (hH.mono_set hsub)
    (fun x hx => hH0 x (hsub hx)) (fun x hx => hH1 x (hsub hx)) (f := f) (fun _ => rfl)
    hc hc' hd₁ hd'
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply] at e
  rw [← sub_eq_zero]
  apply relativeCohomology.forget_injective_of_eq_empty ℚ ℚ (rfl : (∅ : Set Z) = ∅) 2
  rw [map_zero]
  refine eq_zero_of_map_compl_eq_zero hK
    (fun p _ hp => isStraightAt_finite_union_boundary S.punctures.finite_toSet hp) ?_
  rw [map_sub, map_sub, relativeCohomology.forget_map, e, sub_self]

end FurtherProofs.DInvariant.FloerAnalysis

end
