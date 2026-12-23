/-
Half the first Chern class of a spin-c structure, without a frame.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.FurtherNotions.DirectionClass.PlaneBundle
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass
import Canon.Manifold.Orientation.ModelChange

/-!
# Half the first Chern class

Let `M` be a closed oriented three-manifold, and let `S` be the `Spin^c` structure of a vector field
`u` without zeros.  The planes complementary to `u` are a complex line bundle, the determinant line
of `S`, and its first Chern class is that of `S`.

## Main results

* `SeibergWitten.isHalfChernClass_iff`: an element of `H₁(M) / Torsion` is half the first Chern
  class of `S` exactly when twice it is the Poincaré dual of the first Chern class.
-/

open AlgebraicTopology Manifold Module Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]

/-- A closed oriented three-manifold with charts in the half-space has a positive frame. -/
theorem exists_positive_frame_of_boundaryless (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  let Φ := (OverEuclidean.diffeomorph 3 M ∞).symm
  have : T2Space (OverEuclidean 3 M) := Φ.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace (OverEuclidean 3 M) := Φ.toHomeomorph.symm.compactSpace
  let o' : Manifold.Orientation (𝓡 3) (OverEuclidean 3 M) :=
    o.comap Φ (Φ.contMDiff.of_le (by simp)) fun x =>
      (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  obtain ⟨E⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o'
  have he := isLocalFrameOn_pushFrame Φ E.isFrame
  exact ⟨_, he, fun y => orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    Φ (Orientation.preserves_comap o _ _ _) E.isFrame he E.positive y⟩

/-- **Half the first Chern class.**  Let `S` be the `Spin^c` structure of a smooth vector field `u`
without zeros on a closed oriented three-manifold `M`.  An element `x` of `H₁(M) / Torsion` is half
the first Chern class of `S` exactly when `2 x` is the Poincaré dual of the first Chern class of
`S`, that of the planes complementary to `u`. -/
theorem isHalfChernClass_iff [Nonempty M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {u : (x : M) → TangentSpace (𝓡∂ 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (hus : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {x : ((singularHomologyB ℤ 1).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion ((singularHomologyB ℤ 1).obj (TopCat.of M))} :
    IsHalfChernClass o (.mk u hu) x ↔ ∃ c y, IsFirstChernClass o u c ∧
      IsCapProduct c (cycleClass ℤ (singularChainComplexB ℤ M) 3
        ((singularChainLinearEquivFinsupp ℤ M 3).symm z)) y ∧ 2 • x = QuotientAddGroup.mk y := by
  obtain ⟨e, he, ho⟩ := exists_positive_frame_of_boundaryless o
  have key {c y} (hc : IsFirstChernClass o u c) (hy : IsCapProduct c (cycleClass ℤ
      (singularChainComplexB ℤ M) 3 ((singularChainLinearEquivFinsupp ℤ M 3).symm z)) y) :
      IsHalfChernClass o (.mk u hu) x ↔ 2 • x = QuotientAddGroup.mk y := by
    obtain ⟨V, _, _, _, _, _, _, J, hJ, hV, hc⟩ := hc
    exact FurtherNotions.DirectionClass.isHalfChernClass_iff_isChernClass he ho hus hu hu.2.1
      (finrank_self ℂ) hJ hV hc hz hy x
  refine ⟨fun h => ?_, fun ⟨c, y, hc, hy, h⟩ => (key hc hy).2 h⟩
  obtain ⟨μ, hμ⟩ := FurtherNotions.DirectionClass.exists_isSphereGenerator
  have hc := (isFirstChernClass_iff he ho
    (n := FurtherNotions.DirectionClass.directionMap he hus.continuous hu.2.1)
    (fun x => PlaneField.exists_eq_smul_direction he (hu.2.1 x)) hμ).2 rfl
  obtain ⟨y, hy⟩ := FurtherNotions.DirectionClass.exists_isCapProduct (p := 1) (q := 2) _
    (show singularChainBoundary M 3 z = 0 from hz.boundary_eq_zero)
  exact ⟨_, y, hc, hy, (key hc hy).1 h⟩

end SeibergWitten
