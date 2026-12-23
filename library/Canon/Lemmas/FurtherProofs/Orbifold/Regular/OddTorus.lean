/-
Odd tori in the regular part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Window

/-!
# Odd tori in the regular part

An open part of an orbifold is given as a manifold, with a torus over which the bundle is odd.  A
partial homeomorphism of orbifolds along which the bundles agree carries it to an odd torus in the
regular part of the other orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.exists_isOddTorus`
-/

open Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FurtherProofs.Orbifold.MetricBundle.IsWindow

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  [IsManifold J ∞ N] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {S : InstantonKnot.MetricFrame J N n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {G : InstantonKnot.QuaternionBundle S} {e : N → X} {j : OpenPartialHomeomorph X X'}

/-- The window is a part of the regular part of the other orbifold. -/
private theorem exists_isCovered (he : F.IsWindow G.toMetricBundle e)
    (hj : F.AgreesAlong F'.toMetricBundle j) (hX' : IsSharp I' X') {x : N} (hx : e x ∈ j.source) :
    ∃ i : OpenPartialHomeomorph N (RegularPart I' X'), x ∈ i.source ∧
      ContMDiffOn J I' ∞ i i.source ∧ (∀ y ∈ i.source, (i y).val = j (e y)) ∧
      G.IsCovered F'.onRegular.toMetricBundle i fun _ => .refl ℝ ℍ[ℝ] := by
  obtain ⟨s, h1, h2, h3, h4⟩ := he.exists_sheet (proj_lift (e x))
  obtain ⟨d, W, hd⟩ := hj.isCovered (e x) hx
  have h5 {y : N} (hy : y ∈ (s.trans d).source) :
      e y ∈ j.source ∧ proj (d (s y)) = j (e y) := by
    rw [← h3 y hy.1]
    exact ⟨hd.proj_mem_source hy.2, hd.proj_apply hy.2⟩
  have h6 {y : N} (hy : y ∈ (s.trans d).source) : d (s y) ∈ regular := by
    refine hX' _ ⟨_, (s.trans d).open_target.mem_nhds ((s.trans d).map_source hy), ?_⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (s.trans d).source, (s.trans d) a = u :=
      ⟨_, (s.trans d).map_target hu, (s.trans d).right_inv hu⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ (s.trans d).source, (s.trans d) b = v :=
      ⟨_, (s.trans d).map_target hv, (s.trans d).right_inv hv⟩
    rw [he.isOpenEmbedding.injective (j.injOn (h5 ha).1 (h5 hb).1
      ((h5 ha).2.symm.trans (huv.trans (h5 hb).2)))]
  have hxs : x ∈ (s.trans d).source := ⟨h1, by
    rw [mem_preimage, OpenPartialHomeomorph.symm_symm, h2]
    exact hd.lift_mem_source⟩
  obtain ⟨r, hr, h7, h8⟩ := exists_isSheet (x := below _ (h6 hxs)) rfl
  have h9 := F'.toMetricBundle.isIdentification_sheet hr
  have h10 : G.IsCovered F'.onRegular.toMetricBundle ((s.trans d).trans r.symm) _ :=
    ((h4.isCovered.trans hd.isCovered h4.contMDiffOn).trans h9.symm.isCovered
      (hd.contMDiffOn.comp' h4.contMDiffOn))
  refine ⟨(s.trans d).trans r.symm, ⟨hxs, ?_⟩,
    hr.contMDiffOn_symm.comp' (hd.contMDiffOn.comp' h4.contMDiffOn), fun y hy => ?_,
    h10.congr fun y hy => ?_⟩
  · show d (s x) ∈ r.target
    exact h8 ▸ r.map_source h7
  · have h11 := hr _ (r.map_target hy.2)
    rw [r.right_inv hy.2] at h11
    exact h11.symm.trans (h5 hy.1).2
  · have h11 := hd.apply_eq hy.1.2 (.inr ((hd.mem_regular_iff hy.1.2).1 (h6 hy.1)))
    ext v : 1
    exact (congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => U v) h11).symm

/-- The points of a window are regular in each other orbifold. -/
theorem lift_mem_regular (he : F.IsWindow G.toMetricBundle e)
    (hj : F.AgreesAlong F'.toMetricBundle j) (hX' : IsSharp I' X') {x : N} (hx : e x ∈ j.source) :
    lift (j (e x)) ∈ (regular : Set (Cover I' X')) := by
  obtain ⟨i, hi, -, h, -⟩ := exists_isCovered he hj hX' hx
  exact h _ hi ▸ (i x).2

/-- **Odd tori** in a window are such tori in another orbifold. -/
theorem exists_isOddTorus (he : F.IsWindow G.toMetricBundle e)
    (hj : F.AgreesAlong F'.toMetricBundle j) (hX' : IsSharp I' X') {φ : ℝ × ℝ → N}
    (hφ : G.IsOddTorus φ) (hs : ∀ z, e (φ z) ∈ j.source) :
    ∃ ψ : ℝ × ℝ → RegularPart I' X', F'.onRegular.IsOddTorus ψ ∧ ∀ z, (ψ z).val = j (e (φ z)) := by
  have h1 (z) := he.lift_mem_regular hj hX' (hs z)
  obtain ⟨V, p, q, hV, hp, hq, hpq⟩ := hφ.exists_frame
  have h2 {i : OpenPartialHomeomorph N (RegularPart I' X')}
      (hi : ∀ y ∈ i.source, (i y).val = j (e y)) {z : ℝ × ℝ} (hz : φ z ∈ i.source) :
      (fun y => ⟨j (e (φ y)), h1 y⟩ : ℝ × ℝ → RegularPart I' X') =ᶠ[𝓝 z] i ∘ φ := by
    filter_upwards [hφ.contMDiff.continuous.continuousAt (i.open_source.mem_nhds hz)] with y hy
    exact Subtype.ext (hi _ hy).symm
  refine ⟨fun z => ⟨j (e (φ z)), h1 z⟩, ⟨fun z => ?_,
    fun z => Subtype.ext (congrArg (j ∘ e) (hφ.apply_add_left z)),
    fun z => Subtype.ext (congrArg (j ∘ e) (hφ.apply_add_right z)), V, p, q,
    ⟨hV.map_mul, fun {z k} v hk => ?_⟩, hp, hq, hpq⟩, fun _ => rfl⟩
  · obtain ⟨i, hi, hi', h3, -⟩ := exists_isCovered he hj hX' (hs z)
    exact ((hi'.contMDiffAt (i.open_source.mem_nhds hi)).comp z
      (hφ.contMDiff z)).congr_of_eventuallyEq (h2 h3 hi)
  · obtain ⟨i, hi, -, h3, h4⟩ := exists_isCovered he hj hX' (hs z)
    have h5 := S.mem_source_index (φ z)
    have h0 : i (φ z) ∈ T'.onRegular.source k := by
      rwa [← show _ = i (φ z) from (h2 h3 hi).eq_of_nhds]
    have h6 := (h4 k _ (φ z) hi h0 h5).comp z (hφ.contMDiff z)
    refine (h6.contDiffAt.clm_apply (hV.contDiffAt v h5)).congr_of_eventuallyEq ?_
    filter_upwards [h2 h3 hi] with y hy
    rw [hy]
    show _ = F'.onRegular.turn k (i (φ y)) ((G.turn _ (φ y)).symm (G.turn _ (φ y) (V y v)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl

end FurtherProofs.Orbifold.MetricBundle.IsWindow
