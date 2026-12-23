/-
Isomorphisms of bundles over open parts of orbifolds, on the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Isomorphisms of bundles on the manifold over an orbifold

An isomorphism of two bundles over an open part of an orbifold is given near each point by lifts to
the manifold over it.  These lifts need not be the identity there, but they are moves.  So there is
an isomorphism over the identity of the manifold, and at the regular points it is the given one.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_onCover`
-/

open scoped ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n} {O : Set X}
  {hO : IsOpen O}

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {U : X → V ≃ₗᵢ[ℝ] V}

/-- Near each point of the manifold there is an isomorphism over the identity. -/
private theorem exists_isCovered_near (hU : F'.IsCovered F (.ofSet O hO) U) {y : Cover I X}
    (hy : proj y ∈ O) : ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → V ≃ₗᵢ[ℝ] V),
      y ∈ s ∧ F'.cover.IsCovered F.cover (.ofSet s hs) W ∧
        ∀ z ∈ s, z ∈ regular → W z = U (proj z) := by
  obtain ⟨e, W, he⟩ := hU (proj y) hy
  have h1 : IsMove I (proj : Cover I X → X) (move (base y)).symm :=
    (IsMove.mk (contMDiffOn_move _) (contMDiffOn_move_symm _) (proj_move _)).symm
  have h2 : IsMove I (proj : Cover I X → X) e :=
    ⟨he.contMDiffOn, he.contMDiffOn_symm, fun hz => he.proj_apply hz⟩
  set φ := (move (base y)).symm.trans e with hφ
  obtain ⟨A, hA, hA'⟩ := (F'.isIdentificationOn_of_isMove h1).exists_isCovered
  obtain ⟨B, hB, hB'⟩ := (F.isIdentificationOn_of_isMove (h1.trans h2).symm).exists_isCovered
  have h3 : (move (base y)).symm y = lift (proj y) := by
    have h4 := (move (base y)).left_inv (lift_mem_source y)
    rwa [move_base] at h4
  have h5 : y ∈ φ.source := by
    refine ⟨?_, ?_⟩
    · have h4 := (move (base y)).map_source (lift_mem_source y)
      rwa [move_base] at h4
    · show (move (base y)).symm y ∈ e.source
      rw [h3]
      exact he.lift_mem_source
  have h6 := (hA.trans he.isCovered h1.contMDiffOn).trans hB (h1.trans h2).contMDiffOn
  refine ⟨φ.source, φ.open_source, _, h5, .of_forall fun z hz => ⟨_, .rfl, φ.trans φ.symm,
    ⟨hz, φ.map_source hz⟩, ?_, h6⟩, fun z hz hr => ?_⟩
  · filter_upwards [φ.open_source.mem_nhds hz] with w hw using φ.left_inv hw
  · have h7 : (move (base y)).symm z ∈ regular := by
      rwa [← move_mem_regular_iff (base y) ((move (base y)).map_target hz.1),
        (move (base y)).right_inv hz.1]
    have h8 : φ z ∈ regular := (he.mem_regular_iff hz.2).2 h7
    rw [hA' z ⟨hz.1, hr⟩, hB' (φ z) ⟨φ.map_source hz, h8⟩]
    exact (he.apply_eq hz.2 (.inr h7)).trans (congrArg U (h1.proj_apply hz.1))

/-- Isomorphisms over the identity near the points of an open part of the manifold. -/
private theorem exists_isCovered_cover (hU : F'.IsCovered F (.ofSet O hO) U) :
    ∃ Φ : Cover I X → V ≃ₗᵢ[ℝ] V,
      F'.cover.IsCovered F.cover (.ofSet _ (hO.preimage continuous_proj)) Φ ∧
        (∀ y, proj y ∉ O → Φ y = .refl ℝ V) ∧
          ∀ y ∈ regular, proj y ∈ O → Φ y = U (proj y) := by
  classical
  choose s hs W hy hW hWU using fun y : (proj ⁻¹' O : Set (Cover I X)) =>
    exists_isCovered_near hU y.2
  have h1 (y : (proj ⁻¹' O : Set (Cover I X))) {z : Cover I X} (hz : z ∈ s y) (hzO : proj z ∈ O) :
      W ⟨z, hzO⟩ z = W y z := by
    set k := T.cover.index z
    set l := T'.cover.index z
    have hk := T.cover.mem_source_index z
    have hl := T'.cover.mem_source_index z
    have h2 := tendsto_nhds_unique_of_frequently_eq (hW ⟨z, hzO⟩ k l z (hy _) hk hl).continuousAt
      (hW y k l z hz hk hl).continuousAt <| by
        refine (mem_closure_iff_frequently.1 (dense_regular z)).mp ?_
        filter_upwards [(hs y).mem_nhds hz, (hs ⟨z, hzO⟩).mem_nhds (hy _)] with w hw hw' hr
        rw [InstantonKnot.MetricBundle.readMap, InstantonKnot.MetricBundle.readMap, hWU _ w hw' hr,
          hWU _ w hw hr]
        rfl
    refine LinearIsometryEquiv.ext fun v => (F.cover.turn k z).injective ?_
    simpa [InstantonKnot.MetricBundle.readMap] using DFunLike.congr_fun h2 (F'.cover.turn l z v)
  refine ⟨fun y => if hyO : proj y ∈ O then W ⟨y, hyO⟩ y else .refl ℝ V,
    .of_forall fun y hyO => ⟨W ⟨y, hyO⟩, ?_, .ofSet _ (hs ⟨y, hyO⟩), hy ⟨y, hyO⟩, .rfl, hW _⟩,
    fun y hyO => dif_neg hyO,
      fun y hr hyO => (dif_pos hyO).trans (hWU _ y (hy _) hr)⟩
  filter_upwards [(hs ⟨y, hyO⟩).mem_nhds (hy _),
    (hO.preimage continuous_proj).mem_nhds hyO] with z hz hzO
  exact ((dif_pos hzO).trans (h1 _ hz hzO)).symm

end

/-- **An isomorphism of bundles of quaternion algebras** over an open part of an orbifold is one
over the manifold.  At the regular points it is the given one. -/
theorem QuaternionBundle.exists_isCovered_onCover {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle (.ofSet O hO) U) :
    ∃ Φ : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p q, Φ y (p * q) = Φ y p * Φ y q) ∧
      F'.onCover.IsCovered F.onCover.toMetricBundle (.ofSet _ (hO.preimage continuous_proj)) Φ ∧
        ∀ y ∈ regular, proj y ∈ O → Φ y = U (proj y) := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_isCovered_cover hU
  refine ⟨Φ, fun y p q => ?_, h1, h3⟩
  by_cases hy : proj y ∈ O
  swap
  · rw [h2 y hy]
    rfl
  have h4 {z : Cover I X} (hz : z ∈ regular) (hzO : proj z ∈ O) :
      Φ (lift (proj z)) = U (proj z) := by
    rw [h3 _ (lift_mem_regular_iff.2 hz) (by rwa [proj_lift]), proj_lift]
  refine map_mul_of_isCoveredLift (F := F) (F' := F') (j := .ofSet O hO) (x := proj y)
    (U := fun x => Φ (lift x)) (e := .ofSet _ (hO.preimage continuous_proj))
    ⟨isLift_ofSet hO hy, h1, fun {z} hz hz' => ?_⟩ (fun z hz hr p q => ?_) hy p q
  · obtain rfl | hr := hz'
    · rw [proj_lift]
    · exact (h3 z hr hz).trans (h4 hr hz).symm
  · show Φ (lift (proj z)) _ = Φ (lift (proj z)) _ * Φ (lift (proj z)) _
    rw [h4 hr hz, hmul]

end FurtherProofs.Orbifold
