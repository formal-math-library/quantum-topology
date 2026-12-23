/-
Orientation-preserving embeddings of open subsets of the 3-sphere, topological and smooth.
-/
import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Duals
import Canon.Bridge.Proofs.Knot.SphereOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Models.TangentOrientationChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field

/-!
# Orientation-preserving embeddings in the 3-sphere

`OrientedManifoldCat.Embedding` is the notion of an orientation-preserving embedding of oriented
smooth manifolds of one dimension, `Canon.IsOrientationPreservingEmbedding` that of a topological
embedding of an open subset of the 3-sphere in the 3-sphere, through the local degree in the
stereographic chart. For maps that are local diffeomorphisms they agree: the embeddings of the
first kind of an open subset of the sphere, oriented as a part of the sphere, are the local
diffeomorphisms that are embeddings of the second kind.

## Main definitions

* `Published3.Links.SphereEmbedding.sphere`: the oriented 3-sphere.
* `Published3.Links.SphereEmbedding.openPart`: an open subset of it.

## Main results

* `Published3.Links.SphereEmbedding.exists_embedding_iff`
-/

noncomputable section

open Set Topology Module Filter Manifold
open scoped Manifold ContDiff

namespace Published3.Links.SphereEmbedding

section Tangent

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 1 N] {m : ℕ}

/-- An orientation read in charts, as a tangent orientation whose frames have length `m`, the
dimension of the model space. -/
def tangentOrientation (h : finrank ℝ E = m) (o : Manifold.Orientation I M) :
    TangentOrientation I M m :=
  h ▸ TangentOrientation.ofChartOrientation o

/-- A map with invertible derivatives preserves two tangent orientations exactly when it preserves
the orientations read in charts. -/
theorem isPreservedBy_tangentOrientation_iff (h : finrank ℝ E = m) (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I N) {f : M → N}
    (hf : ∀ x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x), ∀ v, A v = mfderiv I I f x v) :
    (tangentOrientation h o).IsPreservedBy (tangentOrientation h o') f ↔ o.Preserves o' f := by
  subst h
  exact ⟨fun hp => (TangentOrientation.preserves_toChartOrientation_iff
    (TangentOrientation.ofChartOrientation o) (TangentOrientation.ofChartOrientation o') f).2
      ⟨hp, hf⟩, fun hp => ((TangentOrientation.preserves_toChartOrientation_iff
    (TangentOrientation.ofChartOrientation o) (TangentOrientation.ofChartOrientation o') f).1
      hp).1⟩

end Tangent

/-- The 3-sphere with its standard orientation, as an oriented manifold. -/
def sphere : OrientedManifoldCat.{0} 3 :=
  ⟨⟨Canon.SphereThree⟩,
    tangentOrientation finrank_euclideanSpace_fin (Manifold.sphereOrientation 3)⟩

/-- An open subset of the 3-sphere with the orientation of the sphere, as an oriented manifold. -/
def openPart (U : TopologicalSpace.Opens Canon.SphereThree) : OrientedManifoldCat.{0} 3 :=
  ⟨⟨U⟩, tangentOrientation finrank_euclideanSpace_fin
    ((Manifold.sphereOrientation 3).restrictOpens U)⟩

/-- A map of `ℝ³` that is continuously differentiable at a point, with an injective derivative
there, preserves the standard orientation at the point exactly when it has local degree one. -/
theorem euclidean_preservesAt_iff {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffAt ℝ 1 g p)
    (hi : Function.Injective (fderiv ℝ g p)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) g p ↔
      Canon.IsOrientationPreservingAt g p := by
  have hdet : LinearMap.det (fderiv ℝ g p).toLinearMap ≠ 0 := fun h0 =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hi)
  have hb : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ g p (EuclideanSpace.single j (1 : ℝ))) =
        LinearMap.det (fderiv ℝ g p).toLinearMap := by
    have h1 := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (fderiv ℝ g p).toLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [Module.Basis.det_self, mul_one] at h1
    rw [← h1]
    congr 1
    funext j
    simp
  let e := (fderiv ℝ g p).toContinuousLinearEquivOfDetNeZero hdet
  have he : HasFDerivAt g (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
    simpa [e] using (hg.differentiableAt one_ne_zero).hasFDerivAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hb,
    Canon.isOrientationPreservingAt_iff_det_pos he
      ((hg.eventually (by simp)).mono fun x hx => hx.continuousAt)]
  simp [e]

/-- Stereographic projection from the north pole preserves the standard orientations. -/
theorem preservesAt_ofSphereThree {q : Canon.SphereThree} (hq : q ≠ Canon.SphereThree.northPole) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.euclidean 3)
      Canon.ofSphereThree q := by
  have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := Canon.ofSphereThree)
    (o'' := Manifold.Orientation.euclidean 3)
    (Knot.toSphereThree_eq_stereoInv ▸ Knot.preserves_stereoInv (Canon.ofSphereThree q) :
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
        Canon.toSphereThree (Canon.ofSphereThree q))
    ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (Canon.ofSphereThree_toSphereThree y).symm))
  rw [Canon.toSphereThree_ofSphereThree hq] at h
  exact h ((Canon.contMDiffOn_ofSphereThree.contMDiffAt
    (isOpen_compl_singleton.mem_nhds hq)).mdifferentiableAt (by simp))
    (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))

/-- A local diffeomorphism of the sphere near a point preserves its orientation there exactly when
its expression in the stereographic chart preserves the orientation of `ℝ³`, if neither the point
nor its image is the north pole. -/
theorem preservesAt_iff_chart {F : Canon.SphereThree → Canon.SphereThree} {q : Canon.SphereThree}
    (hF : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F q) (hq : q ≠ Canon.SphereThree.northPole)
    (hFq : F q ≠ Canon.SphereThree.northPole) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) F q ↔
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p))) (Canon.ofSphereThree q) := by
  have hσ : ∀ y, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      Canon.toSphereThree y := Knot.toSphereThree_eq_stereoInv ▸ Knot.preserves_stereoInv
  have hσd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) Canon.toSphereThree y := fun y =>
    Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp)
  have hτd : ∀ {z}, z ≠ Canon.SphereThree.northPole →
      MDifferentiableAt (𝓡 3) (𝓡 3) Canon.ofSphereThree z := fun hz =>
    (Canon.contMDiffOn_ofSphereThree.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt (𝓡 3) (𝓡 3) F q := hF.mdifferentiableAt (by simp)
  have hσq : Canon.toSphereThree (Canon.ofSphereThree q) = q := Canon.toSphereThree_ofSphereThree hq
  have hFσd : MDifferentiableAt (𝓡 3) (𝓡 3) (F ∘ Canon.toSphereThree) (Canon.ofSphereThree q) :=
    MDifferentiableAt.comp _ (by rwa [hσq]) (hσd _)
  constructor
  · intro h
    refine Manifold.Orientation.PreservesAt.comp (g := Canon.ofSphereThree)
      (f := F ∘ Canon.toSphereThree) (o' := Manifold.sphereOrientation 3) ?_
      (Manifold.Orientation.PreservesAt.comp (by rwa [hσq]) (hσ _) (by rwa [hσq]) (hσd _)) ?_ hFσd
    · exact preservesAt_ofSphereThree (by rwa [Function.comp_apply, hσq])
    · exact hτd (by rwa [Function.comp_apply, hσq])
  · intro h
    have hgd : MDifferentiableAt (𝓡 3) (𝓡 3)
        (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p))) (Canon.ofSphereThree q) :=
      MDifferentiableAt.comp (g := Canon.ofSphereThree) (f := F ∘ Canon.toSphereThree) _
        (hτd (by rwa [Function.comp_apply, hσq])) hFσd
    have h1 := (Manifold.Orientation.PreservesAt.comp (hσ _) h (hσd _) hgd).comp
      (preservesAt_ofSphereThree hq) (MDifferentiableAt.comp _ (hσd _) hgd) (hτd hq)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hq,
      hF.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hFq)] with z hz hFz
    simp only [Function.comp_apply]
    rw [Canon.toSphereThree_ofSphereThree hz, Canon.toSphereThree_ofSphereThree hFz]

/-- The expression in the stereographic chart of a map of the sphere with an injective derivative at
a point has an injective derivative at the corresponding point of `ℝ³`. -/
theorem injective_fderiv_chart {F : Canon.SphereThree → Canon.SphereThree}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (Canon.toSphereThree p))
    (hi : Function.Injective (mfderiv (𝓡 3) (𝓡 3) F (Canon.toSphereThree p)))
    (hN : F (Canon.toSphereThree p) ≠ Canon.SphereThree.northPole) :
    Function.Injective (fderiv ℝ (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p))) p) := by
  obtain ⟨A, hA, -⟩ : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
    Canon.toSphereThree p := Knot.toSphereThree_eq_stereoInv ▸ Knot.preserves_stereoInv p
  obtain ⟨B, hB, -⟩ := preservesAt_ofSphereThree hN
  have hσd : MDifferentiableAt (𝓡 3) (𝓡 3) Canon.toSphereThree p :=
    Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp)
  have hτd : MDifferentiableAt (𝓡 3) (𝓡 3) Canon.ofSphereThree (F (Canon.toSphereThree p)) :=
    (Canon.contMDiffOn_ofSphereThree.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hN)).mdifferentiableAt (by simp)
  have h : mfderiv (𝓡 3) (𝓡 3) (Canon.ofSphereThree ∘ F ∘ Canon.toSphereThree) p =
      (mfderiv (𝓡 3) (𝓡 3) Canon.ofSphereThree (F (Canon.toSphereThree p))).comp
        ((mfderiv (𝓡 3) (𝓡 3) F (Canon.toSphereThree p)).comp
          (mfderiv (𝓡 3) (𝓡 3) Canon.toSphereThree p)) := by
    rw [mfderiv_comp p (g := Canon.ofSphereThree) (f := F ∘ Canon.toSphereThree) hτd
      (hF.comp p hσd), mfderiv_comp p hF hσd]
    rfl
  rw [mfderiv_eq_fderiv] at h
  have hv : ∀ v, fderiv ℝ (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p))) p v =
      B (mfderiv (𝓡 3) (𝓡 3) F (Canon.toSphereThree p) (A v)) := fun v =>
    (DFunLike.congr_fun h v).trans ((hB _).trans (congrArg _ (congrArg _ (hA v)))).symm
  intro v w hvw
  rw [hv, hv] at hvw
  exact A.injective (hi (B.injective hvw))

/-- A local diffeomorphism of an open subset of the sphere to the sphere preserves the orientation
of the sphere at a point exactly when it has local degree one there in the stereographic chart, if
neither the point nor its image is the north pole. -/
theorem preservesAt_iff_isOrientationPreservingAt {U : TopologicalSpace.Opens Canon.SphereThree}
    {f : U → Canon.SphereThree} {x : U} (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hx : (x : Canon.SphereThree) ≠ Canon.SphereThree.northPole)
    (hfx : f x ≠ Canon.SphereThree.northPole) :
    ((Manifold.sphereOrientation 3).restrictOpens U).PreservesAt (Manifold.sphereOrientation 3)
        f x ↔
      Canon.IsOrientationPreservingAt (Canon.chartExpression (U := (U : Set Canon.SphereThree)) f)
        (Canon.ofSphereThree x) := by
  classical
  let F : Canon.SphereThree → Canon.SphereThree := fun q =>
    if h : q ∈ U then f ⟨q, h⟩ else Canon.SphereThree.northPole
  have hFv : F ∘ (Subtype.val : U → Canon.SphereThree) = f := funext fun y => dif_pos y.2
  have hFx : F x = f x := congrFun hFv x
  have hFs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x :=
    contMDiffAt_subtype_iff.1 (show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (F ∘ Subtype.val) x from
      hFv.symm ▸ hf.contMDiffAt)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → Canon.SphereThree) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hj := (Manifold.sphereOrientation 3).restrictOpens_preserves U x
  have h1 : ((Manifold.sphereOrientation 3).restrictOpens U).PreservesAt
      (Manifold.sphereOrientation 3) f x ↔
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) F x := by
    constructor
    · intro h
      exact hj.of_comp_right (hFv.symm ▸ h) (hFs.mdifferentiableAt (by simp)) hval
    · intro h
      exact hFv ▸ Manifold.Orientation.PreservesAt.comp h hj (hFs.mdifferentiableAt (by simp)) hval
  have hσx : Canon.toSphereThree (Canon.ofSphereThree x) = x := Canon.toSphereThree_ofSphereThree hx
  have he : Canon.chartExpression (U := (U : Set Canon.SphereThree)) f =ᶠ[𝓝 (Canon.ofSphereThree x)]
      fun p => Canon.ofSphereThree (F (Canon.toSphereThree p)) := by
    filter_upwards [(U.isOpen.preimage Canon.continuous_toSphereThree).mem_nhds
      (show Canon.toSphereThree (Canon.ofSphereThree x) ∈ (U : Set _) by rw [hσx]; exact x.2)]
      with p hp
    rw [Canon.chartExpression, dif_pos (show Canon.toSphereThree p ∈ (U : Set _) from hp)]
    exact congrArg Canon.ofSphereThree (congrFun hFv ⟨Canon.toSphereThree p, hp⟩).symm
  have hg : ContDiffAt ℝ ∞ (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p)))
      (Canon.ofSphereThree x) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := Canon.ofSphereThree)
      (f := F ∘ Canon.toSphereThree) _ (Canon.contMDiffOn_ofSphereThree.contMDiffAt
        (isOpen_compl_singleton.mem_nhds ?_)) (ContMDiffAt.comp _ ?_
          Canon.contMDiff_toSphereThree.contMDiffAt))
    · rwa [Function.comp_apply, hσx, hFx]
    · rwa [hσx]
  have hFi : Function.Injective (mfderiv (𝓡 3) (𝓡 3) F x) := by
    have h2 := mfderiv_comp x (hFs.mdifferentiableAt (by simp)) hval
    rw [hFv, Manifold.mfderiv_opens_subtype_val] at h2
    have h3 := (hf.mfderivToContinuousLinearEquiv (by simp)).injective
    intro v w hvw
    refine h3 ?_
    have h4 : ∀ u, mfderiv (𝓡 3) (𝓡 3) f x u = mfderiv (𝓡 3) (𝓡 3) F x u := fun u =>
      DFunLike.congr_fun h2 u
    exact (h4 v).trans (hvw.trans (h4 w).symm)
  have hgi : Function.Injective (fderiv ℝ
      (fun p => Canon.ofSphereThree (F (Canon.toSphereThree p))) (Canon.ofSphereThree x)) := by
    refine injective_fderiv_chart ?_ ?_ ?_ <;> rw [hσx]
    · exact hFs.mdifferentiableAt (by simp)
    · exact hFi
    · rwa [hFx]
  rw [h1, preservesAt_iff_chart hFs hx (by rwa [hFx]),
    euclidean_preservesAt_iff (hg.of_le (by simp)) hgi]
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

/-- An open subset of the 3-sphere has no isolated points. -/
theorem neBot_nhdsNE (U : TopologicalSpace.Opens Canon.SphereThree) (x : U) : NeBot (𝓝[≠] x) := by
  refine ⟨fun h => ?_⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have h1 : IsOpen (e '' {x}) := e.isOpen_image_of_subset_source
    ((isOpen_singleton_iff_punctured_nhds x).2 h) (singleton_subset_iff.2 (mem_chart_source _ x))
  rw [image_singleton, isOpen_singleton_iff_punctured_nhds] at h1
  exact (Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 3)) (e x)).ne h1

/-- The smooth orientation-preserving embeddings of an open subset of the 3-sphere in the 3-sphere
are the local diffeomorphisms that are open embeddings of local degree one in the stereographic
chart. -/
theorem exists_embedding_iff (U : TopologicalSpace.Opens Canon.SphereThree)
    (f : U → Canon.SphereThree) :
    (∃ φ : OrientedManifoldCat.Embedding (openPart U) sphere, φ.toFun = f) ↔
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
        Canon.IsOrientationPreservingEmbedding (U := (U : Set Canon.SphereThree)) f := by
  have hA : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f → ∀ x, ∃ A : TangentSpace (𝓡 3) x ≃ₗ[ℝ]
      TangentSpace (𝓡 3) (f x), ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) f x v := fun hf x =>
    ⟨((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, fun v => rfl⟩
  constructor
  · rintro ⟨φ, rfl⟩
    have hφ := φ.isLocalDiffeomorph
    refine ⟨hφ, U.isOpen, φ.isOpenEmbedding, fun p hp hN => ?_⟩
    have h := (isPreservedBy_tangentOrientation_iff finrank_euclideanSpace_fin _ _ (hA hφ)).1
      φ.isPreservedBy ⟨Canon.toSphereThree p, hp⟩
    have h1 := (preservesAt_iff_isOrientationPreservingAt (hφ _)
      (Canon.toSphereThree_ne_northPole p) hN).1 h
    rwa [Canon.ofSphereThree_toSphereThree] at h1
  · rintro ⟨hf, -, he, ho⟩
    refine ⟨⟨⟨f, he, hf⟩, (isPreservedBy_tangentOrientation_iff finrank_euclideanSpace_fin _ _
      (hA hf)).2 fun x => ?_⟩, rfl⟩
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hf x)
      (closure_mono (s := {y : U | (y : Canon.SphereThree) ≠ Canon.SphereThree.northPole ∧
        f y ≠ Canon.SphereThree.northPole}) (fun y hy => ?_) ?_)
    · refine (preservesAt_iff_isOrientationPreservingAt (hf y) hy.1 hy.2).2 (ho _ ?_ ?_)
      · rw [Canon.toSphereThree_ofSphereThree hy.1]
        exact y.2
      · simp only [Canon.toSphereThree_ofSphereThree hy.1]
        exact hy.2
    · have := neBot_nhdsNE U
      have hfin : ({y : U | (y : Canon.SphereThree) = Canon.SphereThree.northPole} ∪
          {y : U | f y = Canon.SphereThree.northPole}).Finite :=
        (Set.Subsingleton.finite fun y hy z hz => Subtype.ext (hy.trans hz.symm)).union
          (Set.Subsingleton.finite fun y hy z hz => he.injective (hy.trans hz.symm))
      refine closure_mono ?_ (dense_univ.sdiff_finite hfin x)
      rintro y ⟨-, hy⟩
      exact ⟨fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩

end Published3.Links.SphereEmbedding
