/-
Odd tori along isomorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.GivenLift
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.BundleMap

/-!
# Odd tori and isomorphisms

A bundle over an orbifold may be odd over a torus in the manifold over it.  Then each bundle which
is isomorphic to it near the torus is odd over the image of the torus in the regular part.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.isOddTorus`
-/

open scoped ContDiff Quaternion Topology
open Set Function

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit [I.Boundaryless] [I'.Boundaryless] in
/-- Near a regular point the map leads from the manifold to the regular part. -/
private theorem exists_toRegular {u : Cover I' X'}
    (h : OrbifoldSpace.IsLocalDiffeomorphAt I' I j (proj u)) (hu : proj u ∈ j.source)
    {x : RegularPart I X} (hx : x.val = j (proj u)) :
    ∃ i : OpenPartialHomeomorph (Cover I' X') (RegularPart I X), u ∈ i.source ∧
      ContMDiffOn I' I ∞ i i.source ∧
        ∀ y ∈ i.source, proj y ∈ j.source ∧ (i y).val = j (proj y) := by
  obtain ⟨s, hs, hxs, hsx⟩ := exists_isSheet (proj_lift (I := I) x.val)
  obtain ⟨g, hg, hgu, hgs, -, hgp⟩ := h.exists_lift (w := s x) ((hs x hxs).trans hx)
  refine ⟨(g.trans s.symm).restrOpen _ (j.open_source.preimage continuous_proj),
    ⟨⟨hg, (congrArg (· ∈ s.target) hgu).mpr (s.map_source hxs)⟩, hu⟩,
    (hs.contMDiffOn_symm.comp' hgs).mono inter_subset_left, fun y hy => ⟨hy.2, ?_⟩⟩
  refine ((hs _ (s.map_target hy.1.2)).symm.trans (congrArg proj (s.right_inv hy.1.2))).trans
    (hgp y hy.1.1).1

/-- **Odd tori are carried by isomorphisms** to the regular part. -/
theorem MetricBundle.IsCovered.isOddTorus (hc : F'.IsCovered F.toMetricBundle j U)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) {φ' : ℝ × ℝ → Cover I' X'}
    (hφ' : F'.onCover.IsOddTorus φ') (hs : ∀ z, proj (φ' z) ∈ j.source)
    {φ : ℝ × ℝ → RegularPart I X} (hφ : ∀ z, (φ z).val = j (proj (φ' z))) :
    F.onRegular.IsOddTorus φ := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hpq⟩ := hφ'.exists_frame
  have h1 (z : ℝ × ℝ) : ∃ i : OpenPartialHomeomorph (Cover I' X') (RegularPart I X),
      φ' z ∈ i.source ∧ ContMDiffOn I' I ∞ i i.source ∧ φ =ᶠ[𝓝 z] i ∘ φ' ∧
        F'.onCover.IsCovered F.onRegular.toMetricBundle i fun y => U (proj y) := by
    obtain ⟨e, W, he⟩ := hc _ (hs z)
    obtain ⟨i, hi, his, hip⟩ := exists_toRegular ⟨j, e, he.toIsLift, .rfl⟩ (hs z) (hφ z)
    refine ⟨i, hi, his, ?_, InstantonKnot.MetricBundle.isCovered_of_forall fun f y hy hf => ?_⟩
    · filter_upwards [(i.open_source.preimage hφ'.contMDiff.continuous).mem_nhds hi] with y hy
      exact Subtype.ext ((hφ y).trans (hip _ hy).2.symm)
    · have h2 : F.IsSmoothAt (extend val f 0) (i y).val := F.isBelow_onRegular.isSmoothAt_comp_iff.1
        (by rwa [extend_comp isOpenEmbedding_val.injective])
      rw [(hip y hy).2] at h2
      have h3 := F'.toMetricBundle.isBelow_cover.isSmoothAt_comp_iff.2
        (hc.isFibreMap.isSmoothAt (hip y hy).1 h2)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [i.open_source.mem_nhds hy] with w hw
      refine congrArg (U (proj w)).symm ?_
      rw [← (hip w hw).2]
      exact (congrFun (extend_comp isOpenEmbedding_val.injective f 0) (i w)).symm
  have h2 {y z : ℝ × ℝ} (h : φ' y = φ' z) : φ y = φ z :=
    Subtype.ext ((hφ y).trans (h ▸ (hφ z).symm))
  refine ⟨fun z => ?_, fun z => h2 (hφ'.apply_add_left z), fun z => h2 (hφ'.apply_add_right z),
    fun z => (V z).trans (U (proj (φ' z))), p, q, ⟨fun z u v => ?_, fun {z k} u hk => ?_⟩,
    ⟨hp, fun z => ⟨(hp' z).1, fun u => ?_⟩⟩, ⟨hq, fun z => ⟨(hq' z).1, fun u => ?_⟩⟩, hpq⟩
  · obtain ⟨i, hi, his, hφi, -⟩ := h1 z
    exact ((his.contMDiffAt (i.open_source.mem_nhds hi)).comp z
      (hφ'.contMDiff z)).congr_of_eventuallyEq hφi
  · simp [hV.map_mul, hU]
  · obtain ⟨i, hi, -, hφi, hc⟩ := h1 z
    rw [hφi.self_of_nhds] at hk
    have hl := T'.cover.mem_source_index (φ' z)
    refine (((hc k _ (φ' z) hi hk hl).comp z (hφ'.contMDiff z)).contDiffAt.clm_apply
      (hV.contDiffAt u hl)).congr_of_eventuallyEq ?_
    filter_upwards [hφi] with y hy
    simp [hy, InstantonKnot.MetricBundle.readMap]
  · simp [(hp' z).2, hφ'.apply_add_left]
  · simp [(hq' z).2, hφ'.apply_add_right]

end FurtherProofs.Orbifold
