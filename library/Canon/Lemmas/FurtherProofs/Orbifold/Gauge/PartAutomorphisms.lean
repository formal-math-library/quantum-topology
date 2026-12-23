/-
Automorphisms of bundles over parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap

/-!
# Automorphisms over parts of an orbifold

An identification of two bundles over parts of two orbifolds may carry an automorphism of the one
to an automorphism of the other at the regular points.  Then it does so at all points, and both move
the reference connections by the same one-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.apply_eq_of_regular`: the automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.shift_eq_of_regular`: the one-forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {b' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F.IsBundleMap F (.refl X) U (fun _ => 1) b)
  (h' : F'.IsBundleMap F' (.refl X') U' (fun _ => 1) b')
  (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
  (hU : ∀ y ∈ j.source, lift y ∈ (regular : Set (Cover I' X')) → U (j y) = U' y) {x : X'}
  (hx : x ∈ j.source)
include h h' hj hU hx

omit [T2Space X] in
/-- **Automorphisms which correspond** at the regular points do so everywhere. -/
theorem IsBundleMap.apply_eq_of_regular : U (j x) = U' x := by
  obtain ⟨d, hd⟩ := hj x hx
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift (x := j x) trivial
  obtain ⟨e', W', C', c', he'⟩ := h'.exists_lift (x := x) trivial
  have hk := T.cover.mem_source_index (lift (j x))
  have hl := T'.cover.mem_source_index (lift x)
  set k := T.cover.index (lift (j x))
  set l := T'.cover.index (lift x)
  obtain ⟨A, hA, hA'⟩ := hd.exists_transition hk hl
  let f (y : Cover I' X') : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (F.cover.readMap F.cover e W k k (d y)).comp (A y)
  let g (y : Cover I' X') : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (A y).comp (F'.cover.readMap F'.cover e' W' l l y)
  have hf : ContinuousAt f (lift x) := by
    have h1 := he.isBundleMap.isCovered k k _ he.lift_mem_source (he.apply_lift.symm ▸ hk) hk
    have h2 : ContinuousAt (F.cover.readMap F.cover e W k k) (d (lift x)) :=
      hd.apply_lift.symm ▸ h1.continuousAt
    exact (h2.comp (d.continuousAt hd.lift_mem_source)).clm_comp hA.self_of_nhds.continuousAt
  have hg : ContinuousAt g (lift x) := by
    have h2 := he'.isBundleMap.isCovered l l _ he'.lift_mem_source (he'.apply_lift.symm ▸ hl) hl
    exact hA.self_of_nhds.continuousAt.clm_comp h2.continuousAt
  have key : ∀ᶠ y in 𝓝[insert (lift x) regular] (lift x : Cover I' X'), ∀ q,
      f y (F'.cover.turn l y q) = F.cover.turn k (d y) (U (j (proj y)) q) ∧
        g y (F'.cover.turn l y q) = F.cover.turn k (d y) (U' (proj y) q) := by
    have h1 : Tendsto d (𝓝 (lift x)) (𝓝 (lift (j x))) := hd.tendsto_lift
    filter_upwards [hA', self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (d.open_source.mem_nhds hd.lift_mem_source), mem_nhdsWithin_of_mem_nhds
      (e'.open_source.mem_nhds he'.lift_mem_source),
      nhdsWithin_le_nhds (h1.eventually (e.open_source.mem_nhds he.lift_mem_source)),
      nhdsWithin_le_nhds (h1.eventually (he.toIsLift.eventuallyEq_id he.derivMatrix_eq)),
      nhdsWithin_le_nhds (he'.toIsLift.eventuallyEq_id he'.derivMatrix_eq)]
      with y h2 hy h3 h4 h5 h6 h7 q
    have h8 : d y ∈ insert (lift (j x)) regular :=
      hy.imp (fun h => (congrArg d h).trans hd.apply_lift) (hd.mem_regular_iff h3).2
    have h9 := (he.apply_eq h5 h8).1
    have h10 := (he'.apply_eq h4 hy).1
    rw [hd.proj_apply h3] at h9
    simp only [f, g, ← h2, ContinuousLinearMap.comp_apply, InstantonKnot.MetricBundle.readMap,
      InstantonKnot.MetricBundle.transition_apply]
    simp [h6, h7, h9, h10]
  have h3 := OrbifoldSpace.eq_of_eventually_regular hf hg ?_
  · refine LinearIsometryEquiv.ext fun q => ?_
    have h4 := key.self_of_nhdsWithin (mem_insert _ _) q
    rw [h3] at h4
    have h5 := (F.cover.turn k _).injective (h4.1.symm.trans h4.2)
    rwa [proj_lift] at h5
  · filter_upwards [eventually_nhdsWithin_iff.1 key, d.open_source.mem_nhds hd.lift_mem_source]
      with y h4 h5 hr
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨q, rfl⟩ := (F'.cover.turn l y).surjective p
    rw [(h4 (.inr hr) q).1, (h4 (.inr hr) q).2,
      hU _ (hd.proj_mem_source h5) (lift_mem_regular_iff.2 hr)]

/-- **Automorphisms which correspond** move the reference connections by the same one-form. -/
theorem IsBundleMap.shift_eq_of_regular : b (j x) = b' x := by
  -- the regular points
  have key {y : X'} (hy : y ∈ j.source) (hr : lift y ∈ (regular : Set (Cover I' X'))) :
      b (j y) = b' y := by
    obtain ⟨B, c, h1, h2⟩ := exists_isBundleMap (F' := F') (F := F) (U := fun _ => .refl ℝ ℍ[ℝ])
      hj.toIsIdentification.isPositive (fun _ _ _ => rfl) hj.isCovered
    obtain ⟨h3, h4⟩ := h2 univ isOpen_univ (hj.restrOpen isOpen_univ) (fun _ _ => rfl) y
      ⟨hy, mem_univ y⟩
    have h5 := h1.trans h
    have h6 := h'.trans h1
    rw [OpenPartialHomeomorph.trans_refl] at h5
    rw [OpenPartialHomeomorph.refl_trans] at h6
    have h7 := (h5.eq_of_regular hy h6 hr fun z hz hz' => congrArg _ (hU z hz hz')).2
    simpa [h3, h4] using h7
  have h1 := OrbifoldSpace.eq_of_eventually_regular
    ((hj.forms.isSmoothAt_comp_iff hx).2 (h.isSmoothAt_shift trivial)).continuousAt
    (h'.isSmoothAt_shift (x := x) trivial).continuousAt ?_
  · simpa only [Function.comp_apply, proj_lift] using (F'.forms.cover.turn _ _).injective h1
  · filter_upwards [continuous_proj.continuousAt.eventually ((proj_lift (I := I') x).symm ▸
      j.open_source.mem_nhds hx)] with y hy hr
    exact congrArg _ (key hy (lift_mem_regular_iff.2 hr))

end FurtherProofs.Orbifold.QuaternionBundle
