/-
The index of a vector field on a manifold is invariant under local diffeomorphisms.
-/
import Canon.Lemmas.Links2.VectorField.IndexInvariance
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The index of a vector field on a manifold

The index of a vector field on a manifold at an isolated zero does not change when the field is
pulled back along a local diffeomorphism.  In particular it can be read in any chart.

## Main results

* `Published2.VectorField.index_mpullback`
* `Published2.VectorField.index_eq_of_isLocalDiffeomorphAt`: the index in a local parametrisation.
-/

noncomputable section

namespace Published2.VectorField

open Topology Set
open scoped Manifold ContDiff

variable {n : ℕ} {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {q : EuclideanSpace ℝ (Fin n)} {k : ℤ}

/-- The index depends only on the vector field near the point. -/
theorem HasIndexAt.congr (h : HasIndexAt v q k) (hvu : v =ᶠ[𝓝 q] u) : HasIndexAt u q k := by
  obtain ⟨U, hU, hv, h0⟩ := h.exists_mem_nhds
  exact h.of_homotopy (K := fun z => v z.2) (Filter.inter_mem hU hvu)
    (hv.comp continuousOn_snd fun z hz => hz.2.1) (fun _ _ => rfl) (fun y hy => hy.2)
    fun _ _ y hy => h0 y hy.1

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {f : M → N} {p : M} {m : WithTop ℕ∞}

omit [I.Boundaryless] [J.Boundaryless] [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The pullback of a vector field depends only on the map near the point. -/
theorem mpullback_congr {g g' : M → N} {W : ∀ y : N, TangentSpace J y} (h : g =ᶠ[𝓝 p] g') :
    VectorField.mpullback I J g W p = VectorField.mpullback I J g' W p := by
  have h1 : (mfderiv I J g p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      mfderiv I J g' p := h.mfderiv_eq
  have h2 : (W (g p) : EuclideanSpace ℝ (Fin n)) = W (g' p) :=
    congrArg (fun y => (W y : EuclideanSpace ℝ (Fin n))) h.self_of_nhds
  exact congrArg₂ (fun (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) w =>
    A.inverse w) h1 h2

/-- The pullback of a vector field along a local diffeomorphism, read in charts. -/
theorem pullback_eventuallyEq (hf : IsLocalDiffeomorphAt I J m f p) (hm : m ≠ 0)
    (W : ∀ y : N, TangentSpace J y) :
    VectorField.pullback ℝ (extChartAt J (f p) ∘ f ∘ (extChartAt I p).symm)
        (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J (extChartAt J (f p)).symm W
          (range J)) =ᶠ[𝓝 (extChartAt I p p)]
      VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I p).symm
        (VectorField.mpullback I J f W) (range I) := by
  have hfp := hf.contMDiffAt.continuousAt
  obtain ⟨Φ, hp, hΦ⟩ := hf
  have hc := continuousAt_extChartAt_symm (I := I) p
  have h1 : ∀ᶠ y in 𝓝 (extChartAt I p p), y ∈ (extChartAt I p).target :=
    extChartAt_target_mem_nhds p
  have h2 : ∀ᶠ y in 𝓝 (extChartAt I p p), (extChartAt I p).symm y ∈ Φ.source :=
    hc.eventually (Φ.open_source.mem_nhds (by rwa [extChartAt_to_inv]))
  have h3 : ∀ᶠ y in 𝓝 (extChartAt I p p),
      f ((extChartAt I p).symm y) ∈ (extChartAt J (f p)).source := by
    refine (ContinuousAt.comp (g := f) ?_ hc).eventually (extChartAt_source_mem_nhds' ?_)
    · rwa [extChartAt_to_inv]
    · rw [Function.comp_apply, extChartAt_to_inv]
      exact mem_extChartAt_source _
  filter_upwards [h1, h2, eventually_eventually_nhds.2 h3] with y hy1 hy2 hy3
  have hfy : IsLocalDiffeomorphAt I J m f ((extChartAt I p).symm y) := ⟨Φ, hy2, hΦ⟩
  have hi1 := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy1
  have hi3 := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := f p)
    ((extChartAt J (f p)).map_source hy3.self_of_nhds)
  have hi2 : (mfderiv I J f ((extChartAt I p).symm y)).IsInvertible :=
    ⟨_, hfy.mfderivToContinuousLinearEquiv_coe hm⟩
  rw [I.range_eq_univ, mfderivWithin_univ] at hi1
  rw [J.range_eq_univ, mfderivWithin_univ] at hi3
  rw [I.range_eq_univ, J.range_eq_univ, VectorField.mpullbackWithin_univ,
    VectorField.mpullbackWithin_univ]
  have hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I p).symm y :=
    mdifferentiableAt_of_isInvertible_mfderiv hi1
  have hfd : MDifferentiableAt I J f ((extChartAt I p).symm y) :=
    mdifferentiableAt_of_isInvertible_mfderiv hi2
  have hψ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt J (f p))
      (f ((extChartAt I p).symm y)) := mdifferentiableAt_extChartAt (by
        rw [← extChartAt_source J]
        exact hy3.self_of_nhds)
  have e1 := VectorField.mpullbackWithin_comp_of_left (V := W) (t := univ)
    hφ.mdifferentiableWithinAt (mapsTo_univ _ univ) (uniqueMDiffWithinAt_univ _)
    (by rwa [mfderivWithin_univ])
  have e2 := VectorField.mpullbackWithin_comp_of_left (V := W) (t := univ)
    (f := extChartAt J (f p) ∘ f ∘ (extChartAt I p).symm) (x₀ := y)
    (hψ.comp y (hfd.comp y hφ)).mdifferentiableWithinAt (mapsTo_univ _ univ)
    (uniqueMDiffWithinAt_univ _) (by rwa [mfderivWithin_univ])
  simp only [VectorField.mpullbackWithin_univ] at e1 e2
  rw [← e1]
  exact (congrFun VectorField.mpullback_eq_pullback.symm y).trans (e2.symm.trans
    (mpullback_congr (hy3.mono fun z hz => (extChartAt J (f p)).left_inv hz)))

/-- An index in a chart gives an index of the pullback along a local diffeomorphism. -/
theorem hasIndexAt_mpullback (hf : IsLocalDiffeomorphAt I J m f p) (hm : m ≠ 0)
    {W : ∀ y : N, TangentSpace J y}
    (h : HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
      (extChartAt J (f p)).symm W (range J)) (extChartAt J (f p) (f p)) k) :
    HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I p).symm
      (VectorField.mpullback I J f W) (range I)) (extChartAt I p p) k := by
  refine HasIndexAt.congr ?_ (pullback_eventuallyEq hf hm W)
  have e : (extChartAt J (f p) ∘ f ∘ (extChartAt I p).symm) (extChartAt I p p) =
      extChartAt J (f p) (f p) := by simp
  have hφ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I 1 (extChartAt I p).symm
      (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds p)
  have hi1 := isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target (I := I) p)
  rw [I.range_eq_univ, mfderivWithin_univ] at hi1
  have hm1 : 1 ≤ m := ENat.one_le_iff_ne_zero_withTop.2 hm
  have hF : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
      (extChartAt J (f p) ∘ f ∘ (extChartAt I p).symm) (extChartAt I p p) := by
    refine ContMDiffAt.comp (I' := J) _ ?_ (ContMDiffAt.comp (I' := I) _ ?_ hφ)
    · rw [Function.comp_apply, extChartAt_to_inv]
      exact contMDiffAt_extChartAt
    · rw [extChartAt_to_inv]
      exact hf.contMDiffAt.of_le hm1
  refine HasIndexAt.pullback (contMDiffAt_iff_contDiffAt.1 hF) ?_ (e ▸ h)
  have hi2 : (mfderiv I J f ((extChartAt I p).symm (extChartAt I p p))).IsInvertible := by
    rw [extChartAt_to_inv]
    exact ⟨_, hf.mfderivToContinuousLinearEquiv_coe hm⟩
  have hi3 : (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt J (f p))
      ((f ∘ (extChartAt I p).symm) (extChartAt I p p))).IsInvertible := by
    rw [Function.comp_apply, extChartAt_to_inv]
    exact isInvertible_mfderiv_extChartAt (mem_extChartAt_source (f p))
  have hd1 := mdifferentiableAt_of_isInvertible_mfderiv hi1
  have hd2 := mdifferentiableAt_of_isInvertible_mfderiv hi2
  rw [← mfderiv_eq_fderiv, mfderiv_comp (I' := J) _ (mdifferentiableAt_of_isInvertible_mfderiv hi3)
    (hd2.comp _ hd1), mfderiv_comp (I' := I) _ hd2 hd1]
  exact hi3.comp (hi2.comp hi1)

omit [I.Boundaryless] [J.Boundaryless] [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The pullback along a local diffeomorphism and then along its local inverse gives the vector
field back, near the point. -/
theorem mpullback_localInverse (hf : IsLocalDiffeomorphAt I J m f p) (hm : m ≠ 0)
    (W : ∀ y : N, TangentSpace J y) : ∀ᶠ y in 𝓝 (f p),
      VectorField.mpullback J I hf.localInverse (VectorField.mpullback I J f W) y = W y := by
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  have h1 : IsLocalDiffeomorphAt I J m f (hf.localInverse y) :=
    ⟨hf.choose, hf.choose.symm.map_source hy, hf.choose_spec.2⟩
  have e1 := VectorField.mpullbackWithin_comp_of_left (V := W) (t := univ) (x₀ := y)
    (hf.localInverse.mdifferentiableAt hm hy).mdifferentiableWithinAt (mapsTo_univ _ univ)
    (uniqueMDiffWithinAt_univ _) (g := f) (by
      rw [mfderivWithin_univ]
      exact ⟨_, h1.mfderivToContinuousLinearEquiv_coe hm⟩)
  simp only [VectorField.mpullbackWithin_univ] at e1
  refine e1.symm.trans ((mpullback_congr (g' := id) ?_).trans (congrFun VectorField.mpullback_id y))
  exact Filter.eventuallyEq_of_mem (hf.localInverse.open_source.mem_nhds hy)
    hf.localInverse_eqOn_right

/-- The index of a vector field is invariant under local diffeomorphisms. -/
theorem index_mpullback (hf : IsLocalDiffeomorphAt I J m f p) (hm : m ≠ 0)
    (W : ∀ y : N, TangentSpace J y) :
    index I (VectorField.mpullback I J f W) p = index J W (f p) := by
  by_cases h : ∃ k, HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
    (extChartAt J (f p)).symm W (range J)) (extChartAt J (f p) (f p)) k
  · obtain ⟨k, hk⟩ := h
    rw [index_eq_of_hasIndexAt hk, index_eq_of_hasIndexAt (hasIndexAt_mpullback hf hm hk)]
  · rw [index, dif_neg, index, dif_neg h]
    rintro ⟨k, hk⟩
    refine h ⟨k, ?_⟩
    have h1 := hf.localInverse_isLocalDiffeomorphAt
    have h2 : hf.localInverse (f p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
    have h3 := hasIndexAt_mpullback (W := VectorField.mpullback I J f W) (k := k) h1 hm (by
      rw [h2]
      exact hk)
    have h4 : Filter.Tendsto (extChartAt J (f p)).symm (𝓝 (extChartAt J (f p) (f p)))
        (𝓝 (f p)) := by
      have h := (continuousAt_extChartAt_symm (I := J) (f p)).tendsto
      rwa [extChartAt_to_inv] at h
    refine h3.congr ((h4.eventually (mpullback_localInverse hf hm W)).mono fun z hz => ?_)
    exact congrArg (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J (extChartAt J (f p)).symm
      (range J) z).inverse hz

omit [J.Boundaryless] in
/-- A vector field which is continuous near a point is continuous in the chart. -/
theorem eventually_continuousAt_chart {V : ∀ x : M, TangentSpace I x}
    (hV : ∀ᶠ x in 𝓝 p, ContinuousAt (fun x => (⟨x, V x⟩ : TangentBundle I M)) x) :
    ∀ᶠ y in 𝓝 (extChartAt I p p), ContinuousAt (VectorField.mpullbackWithin
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (extChartAt I p).symm V (range I)) y := by
  have h1 : Filter.Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := I) p).tendsto
    rwa [extChartAt_to_inv] at h
  obtain ⟨U, hU, hUo, hp⟩ := eventually_nhds_iff.1 hV
  have hVU : ContMDiffOn I I.tangent 0 (fun x => (⟨x, V x⟩ : TangentBundle I M)) U :=
    contMDiffOn_zero_iff.2 fun x hx => (hU x hx).continuousWithinAt
  filter_upwards [h1.eventually (hUo.mem_nhds hp),
    eventually_mem_nhds_iff.2 (extChartAt_target_mem_nhds (I := I) p)] with y hy hy'
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I) (mem_of_mem_nhds hy')
  rw [I.range_eq_univ, mfderivWithin_univ] at hi
  have h2 := ContMDiffAt.mpullback_vectorField_preimage (m := 0) (n := 1)
    (hVU.contMDiffAt (hUo.mem_nhds hy)) ((contMDiffOn_extChartAt_symm p).contMDiffAt hy') hi
      (by simp)
  rw [I.range_eq_univ, VectorField.mpullbackWithin_univ]
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 h2).continuousAt

/-- The index of a vector field on a manifold can be read in every local parametrisation. -/
theorem index_eq_of_isLocalDiffeomorphAt {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I m f q) (hm : m ≠ 0)
    {V : ∀ x : M, TangentSpace I x}
    (h : HasIndexAt (VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I f V) q k) :
    index I V (f q) = k :=
  (index_mpullback hf hm V).symm.trans (index_eq h)

end Published2.VectorField

end
