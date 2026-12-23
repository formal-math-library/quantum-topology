/-
Isomorphisms of bundles over open parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CommonGauges
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover

/-!
# Isomorphisms over open parts of an orbifold

Two bundles of quaternion algebras over a Riemannian four-orbifold are isomorphic over an open set.
In charts and frames in which the moves of the orbifold are linear an isomorphism is a smooth family
of automorphisms of the quaternions.  Its value at the centre is an isomorphism over the whole
chart.  So bundles which are isomorphic near a point are so over a fixed neighbourhood.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsIsoOver F' F O U`: isomorphisms over `O`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsIsoOver.contDiffAt_frame`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsIsoOver.frame_apply`: isomorphisms in linear frames.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIsoOver`: **uniform isomorphisms**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {U U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O O' : Set M} {x : M}

namespace QuaternionBundle

/-- **An isomorphism which keeps the frames** is one over the manifold. -/
private theorem IsBundleMap.isCovered_proj {F F' : QuaternionBundle T} {hO : IsOpen O}
    {b : M → FormSpace} (h : F'.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b) :
    F'.cover.IsCovered F.cover (.ofSet (proj ⁻¹' O) (hO.preimage continuous_proj)) (U ∘ proj) := by
  obtain ⟨Φ, -, hΦ, hΦU⟩ := exists_isCovered_onCover h.map_mul h.isCovered
  replace hΦ : F'.cover.IsCovered F.cover _ Φ := hΦ
  suffices h1 : ∀ y, proj y ∈ O → Φ y = U (proj y) from fun k l y hy hk hl => by
    refine (hΦ k l y hy hk hl).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage continuous_proj).mem_nhds hy] with z hz
    rw [InstantonKnot.MetricBundle.readMap, InstantonKnot.MetricBundle.readMap, h1 z hz]
    rfl
  intro y hy
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hy
  have h1 := (he.toIsLift.congr (g := .refl M) fun z _ => ⟨mem_univ _, rfl⟩).eventuallyEq_id
    (T := T) he.derivMatrix_eq
  have h2 := isMatched_base y
  have h3 := move_base y
  have hk := T.cover.mem_source_index (lift (proj y))
  set x := lift (I := I) (proj y)
  set m := base y
  set k := T.cover.index x
  have hk' : y ∈ T.cover.source (T.carry m k) := by
    have := T.mem_source_carry h2.1 hk
    rwa [h3] at this
  have h4 : Tendsto (move m) (𝓝 x) (𝓝 y) := by
    have := ((move m).continuousAt h2.1).tendsto
    rwa [h3] at this
  have h5 : e x = x := h1.self_of_nhds
  have hW : F'.cover.IsCovered F.cover e W := he.isBundleMap.isCovered
  have h6 := tendsto_nhds_unique_of_frequently_eq
    ((hΦ _ _ y hy hk' hk').continuousAt.tendsto.comp h4)
    (hW k k x he.lift_mem_source (by rwa [h5]) hk).continuousAt.tendsto <| by
      refine (mem_closure_iff_frequently.1 (dense_regular x)).mp ?_
      filter_upwards [h1, e.open_source.mem_nhds he.lift_mem_source,
        (move m).open_source.mem_nhds h2.1, (T.cover.isOpen_source k).mem_nhds hk,
        h4.eventually ((hO.preimage continuous_proj).mem_nhds hy)] with z hz hze hzm hzk hzO hr
      have h7 : IsMatched m z := ⟨hzm, .inl hr⟩
      have h8 : e z = z := hz
      rw [Function.comp_apply, InstantonKnot.MetricBundle.readMap,
        InstantonKnot.MetricBundle.readMap, hΦU _ ((move_mem_regular_iff m hzm).2 hr) hzO,
        (he.apply_eq hze (.inr hr)).1, proj_move m hzm, h8, OpenPartialHomeomorph.ofSet_apply, id,
        F.turn_carry h7 hzk, F'.turn_carry h7 hzk]
  have h7 := F.turn_carry h2 hk
  have h8 := F'.turn_carry h2 hk
  rw [h3] at h7 h8
  refine LinearIsometryEquiv.ext fun v => (F.cover.turn (T.carry m k) y).injective ?_
  have h9 : F.cover.turn (T.carry m k) y (Φ y ((F'.cover.turn (T.carry m k) y).symm
    (F'.cover.turn k x v))) = F.cover.turn k (e x) (W x ((F'.cover.turn k x).symm
      (F'.cover.turn k x v))) := DFunLike.congr_fun h6 (F'.cover.turn k x v)
  rwa [h5, h8, LinearIsometryEquiv.symm_apply_apply,
    (he.apply_eq he.lift_mem_source (mem_insert _ _)).1, proj_lift, ← h7] at h9

/-- The isomorphisms `U x` of the fibres over the open set `O` are an isomorphism of the bundles
which keeps the frames. -/
def IsIsoOver (F' : QuaternionBundle T') (F : QuaternionBundle T) (O : Set M)
    (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∃ (hO : IsOpen O) (b : M → FormSpace), F'.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b

namespace IsIsoOver

omit [I.Boundaryless] in
theorem map_mul (h : F'.IsIsoOver F O U) (x : M) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q :=
  h.choose_spec.choose_spec.map_mul x p q

omit [I.Boundaryless] in
/-- A smaller set. -/
theorem mono (h : F'.IsIsoOver F O U) (hO' : IsOpen O') (hO : O' ⊆ O) : F'.IsIsoOver F O' U := by
  obtain ⟨hO₁, b, hb⟩ := h
  refine ⟨hO', b, fun {x} hx => ?_, hb.map_mul, hb.re_eq_zero⟩
  obtain ⟨e, W, C, c, he⟩ := (hb.restrOpen hO').exists_lift (x := x) ⟨hO hx, hx⟩
  exact ⟨e, W, C, c, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).2, rfl⟩,
    he.isBundleMap, he.apply_eq⟩

omit [I.Boundaryless] in
/-- Composites. -/
theorem trans (h' : F''.IsIsoOver F' O' U') (h : F'.IsIsoOver F O U) :
    F''.IsIsoOver F (O' ∩ O) fun x => (U' x).trans (U x) := by
  obtain ⟨hO, b, hb⟩ := h
  obtain ⟨hO', b', hb'⟩ := h'
  have h1 := hb'.trans hb
  simp only [OpenPartialHomeomorph.ofSet_trans_ofSet, mul_one] at h1
  exact ⟨hO'.inter hO, _, h1⟩

/-- Inverses. -/
theorem symm (h : F'.IsIsoOver F O U) : F.IsIsoOver F' O fun x => (U x).symm := by
  obtain ⟨hO, b, hb⟩ := h
  have h1 := hb.symm hb.isPositive
  simp only [inv_one] at h1
  exact ⟨hO, _, h1⟩

/-- Only the isomorphisms over the set matter. -/
theorem congr (h : F'.IsIsoOver F O U) (hmul : ∀ x p q, U' x (p * q) = U' x p * U' x q)
    (hU : ∀ x ∈ O, U' x = U x) : F'.IsIsoOver F O U' := by
  obtain ⟨hO, b, hb⟩ := h
  obtain ⟨b', hb'⟩ := exists_isBundleMap_of_forall hmul fun x hx =>
    ⟨_, _, _, _, hb, hx, rfl, fun y hy => ⟨hy, rfl, hU y hy⟩⟩
  exact ⟨hO, b', hb'⟩

/-- **Smooth sections** are carried to smooth sections. -/
theorem isSmoothAt (h : F'.IsIsoOver F O U) (hx : x ∈ O) {f : M → ℍ[ℝ]} (hf : F'.IsSmoothAt f x) :
    F.IsSmoothAt (fun y => U y (f y)) x := by
  obtain ⟨hO, b, hb⟩ := h.symm
  exact hb.isSmoothAt_comp (x := x) hx hf

variable {F F' : QuaternionBundle T} (h : F'.IsIsoOver F O U)
include h

/-- Smooth sections over the manifold are carried to smooth sections. -/
theorem isSmoothAt_cover {y : Cover I M} (hy : proj y ∈ O) {f : Cover I M → ℍ[ℝ]}
    (hf : F'.cover.IsSmoothAt f y) : F.cover.IsSmoothAt (fun y => U (proj y) (f y)) y := by
  obtain ⟨hO, b, hb⟩ := h
  exact hb.isCovered_proj.isSmoothAt contMDiff_id.contMDiffOn hy hf

variable {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ} {s : Finset (Move I M)}
  {L : Move I M → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {G G' : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C C' : Move I M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {z : EuclideanSpace ℝ (Fin 4)} (hp : IsLinearChart T k p r R θ s L)
  (hG : IsLinearFrame F p R s L G C) (hG' : IsLinearFrame F' p R s L G' C') (hz : z ∈ ball 0 R)
  (hzO : proj (p z : Cover I M) ∈ O)
include hp hG hG' hz hzO

/-- **An isomorphism in linear frames** is smooth. -/
theorem contDiffAt_frame (q : ℍ[ℝ]) :
    ContDiffAt ℝ ∞ (fun z => G z (U (proj (p z : Cover I M)) ((G' z).symm q))) z := by
  classical
  let r' (w : Cover I M) : EuclideanSpace ℝ (Fin 4) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hr {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) : r' (p z) = z :=
    (dif_pos (p z).2).trans (hp.left_inv z hz)
  have h1 : F'.cover.IsSmoothAt (fun w => (G' (r' w)).symm q) (p z) := by
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2).2
      ((hG'.contMDiffAt_iff le_rfl hz _).2 (contDiffAt_const (c := q) |>.congr_of_eventuallyEq ?_))
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [hr hy, LinearIsometryEquiv.apply_symm_apply]
  have h2 := (hG.contMDiffAt_iff le_rfl hz _).1
    ((InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2).1 (h.isSmoothAt_cover hzO h1))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  rw [hr hy]

/-- **An isomorphism in linear frames** commutes with the moves. -/
theorem frame_apply {m : Move I M} (hm : m ∈ s) (q : ℍ[ℝ]) :
    G (L m z) (U (proj (p z : Cover I M)) ((G' (L m z)).symm (C' m q))) =
      C m (G z (U (proj (p z : Cover I M)) ((G' z).symm q))) := by
  have hL {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) : L m y ∈ ball 0 R := by simpa using hy
  have hq {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) :
      proj (p (L m y) : Cover I M) = proj (p y : Cover I M) := by
    rw [hp.apply_isometry hm hy, proj_move _ (hp.isUniformized.subset_source hm ⟨y, hy, rfl⟩)]
  have h1 := (h.contDiffAt_frame hp hG hG' (hL hz) (by rwa [hq hz]) (C' m q)).continuousAt
  have h2 := (h.contDiffAt_frame hp hG hG' hz hzO q).continuousAt
  have h3 : (𝓝[{y ∈ ball 0 R | (p y : Cover I M) ∈ regular}] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hp.subset_closure hz)
  have h4 := tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[{y ∈ ball 0 R | (p y : Cover I M) ∈ regular}] z)
    (ContinuousAt.comp h1 (L m).continuous.continuousAt).continuousWithinAt
    (ContinuousAt.comp (C m).continuous.continuousAt h2).continuousWithinAt (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h5 : (G' (L m y)).symm (C' m q) = (G' y).symm q :=
        (LinearIsometryEquiv.symm_apply_eq _).2 (by
          rw [hG'.apply_isometry hm hy.1 hy.2, LinearIsometryEquiv.apply_symm_apply])
      rw [Function.comp_apply, Function.comp_apply, h5, hq hy.1, hG.apply_isometry hm hy.1 hy.2])
  rwa [Function.comp_apply, Function.comp_apply, hq hz] at h4

end IsIsoOver

/-- **Uniform isomorphisms** of bundles in the same gauges. -/
private theorem exists_isIsoOver_of_gauges (T : MetricFrame I M 4) (x : M) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ F F' : QuaternionBundle T,
      (∃ O' U, x ∈ O' ∧ F'.IsIsoOver F O' U) → ∃ U, F'.IsIsoOver F O U := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 R := mem_ball_self hp.pos
  have hx0 : proj (p 0 : Cover I M) = x := by rw [hp0, proj_lift]
  have hS := hp.isUniformized.isOpen
  set S := (fun z => (p z : Cover I M)) '' ball 0 R
  refine ⟨proj '' S, isOpenMap_proj S hS, ⟨_, ⟨0, h0, rfl⟩, hx0⟩, fun F F' ⟨O', U, hx, hU⟩ => ?_⟩
  obtain ⟨G, C, hG⟩ := hp.exists_isLinearFrame F
  obtain ⟨G', C', hG'⟩ := hp.exists_isLinearFrame F'
  -- the isomorphism at the centre
  let c : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (G' 0).symm.trans ((U x).trans (G 0))
  have hc {m : Move I M} (hm : m ∈ s) (q : ℍ[ℝ]) : c (C' m q) = C m (c q) := by
    have h1 := hU.frame_apply hp hG hG' h0 (by rwa [hx0]) hm q
    rwa [map_zero, hx0] at h1
  let r' (w : Cover I M) : EuclideanSpace ℝ (Fin 4) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hr {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) : r' (p z) = z :=
    (dif_pos (p z).2).trans (hp.left_inv z hz)
  let W (w : Cover I M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (G' (r' w)).trans (c.trans (G (r' w)).symm)
  have hWp {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) :
      W (p z) = (G' z).trans (c.trans (G z).symm) := by
    simp only [W, hr hz]
  have hW : F'.cover.IsCovered F.cover (.ofSet S hS) W :=
    InstantonKnot.MetricBundle.isCovered_of_forall fun φ w hw hφ => by
      obtain ⟨z, hz, rfl⟩ := hw
      refine (InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2).2
        ((hG'.contMDiffAt_iff le_rfl hz _).2 ?_)
      have h1 := (hG.contMDiffAt_iff le_rfl hz _).1
        ((InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2).1 hφ)
      refine (c.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z h1).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      show G' y ((W (p y)).symm (φ (p y))) = c.symm (G y (φ (p y)))
      rw [hWp hy]
      exact (G' y).apply_symm_apply _
  have hmul (w : Cover I M) (a b : ℍ[ℝ]) : W w (a * b) = W w a * W w b := by
    have h1 (a b : ℍ[ℝ]) : (G' 0).symm (a * b) = (G' 0).symm a * (G' 0).symm b :=
      (G' 0).injective (by simp [hG'.map_mul])
    refine (G (r' w)).injective ?_
    simp [W, c, hG.map_mul, hG'.map_mul, hU.map_mul, h1]
  have h3 {w w' : Cover I M} (hw : w ∈ S) (hw' : w' ∈ S) (hwr : w ∈ regular)
      (hww : proj w' = proj w) : W w' = W w := by
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨z', hz', rfl⟩ := hw'
    obtain ⟨m, hm, h4 : move m (p z) = p z'⟩ :=
      hp.isUniformized.surjOn ⟨z, hz, rfl⟩ ⟨⟨z', hz', rfl⟩, hww⟩
    rw [← hp.apply_isometry hm hz] at h4
    have h5 : L m z = z' := by
      rw [← hr hz', ← h4, hr (by simpa using hz)]
    subst h5
    rw [hWp hz, hWp hz']
    refine LinearIsometryEquiv.ext fun q => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [hG.apply_isometry hm hz hwr]
    show c (G' (L m z) q) = C m (G z ((G z).symm (c (G' z q))))
    rw [hG'.apply_isometry hm hz hwr, hc hm, LinearIsometryEquiv.apply_symm_apply]
  let U' (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if h : ∃ w ∈ S, w ∈ regular ∧ proj w = x then W h.choose else .refl ℝ ℍ[ℝ]
  obtain ⟨V, b, hb, -⟩ := MetricFrame.IsIdentification.exists_isBundleMap_of_cover (F := F)
    (F' := F') F.toMetricBundle.isIdentification_refl.toIsIdentification hS hW (U := U')
      (fun x p q => by
        simp only [U']
        split_ifs with h
        exacts [hmul _ _ _, rfl]) fun y hy hyr => by
          have h : ∃ w ∈ S, w ∈ regular ∧ proj w = proj y := ⟨y, hy, hyr, rfl⟩
          rw [show U' (proj y) = _ from dif_pos h]
          exact h3 h.choose_spec.1 hy h.choose_spec.2.1 h.choose_spec.2.2.symm
  exact ⟨V, _, b, hb⟩

/-- **Uniform isomorphisms**: all bundles with the same frames which are isomorphic near a point are
so over the same neighbourhood of this point. -/
theorem exists_isIsoOver (F : QuaternionBundle T) (x : M) : ∃ O, IsOpen O ∧ x ∈ O ∧
    ∀ (T' : MetricFrame I M 4) (F' : QuaternionBundle T'), T'.IsIdentification T (.refl M) →
      (∃ O' U, x ∈ O' ∧ F'.IsIsoOver F O' U) → ∃ U, F'.IsIsoOver F O U := by
  obtain ⟨T₀, -, h0⟩ := F.exists_commonGauges
  have h1 (T' : MetricFrame I M 4) (F' : QuaternionBundle T')
      (hT : T'.IsIdentification T (.refl M)) : ∃ (F₀ : QuaternionBundle T₀) (V : _),
        F'.IsIsoOver F₀ univ V := by
    obtain ⟨F₀, V, b, hV⟩ := h0 T' F' hT
    exact ⟨F₀, V, isOpen_univ, b, by rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl]⟩
  obtain ⟨F₀, V, hV⟩ := h1 T F F.toMetricBundle.isIdentification_refl.toIsIdentification
  obtain ⟨O, hO, hxO, h2⟩ := exists_isIsoOver_of_gauges T₀ x
  refine ⟨O, hO, hxO, fun T' F' hT ⟨O', U, hx, hU⟩ => ?_⟩
  obtain ⟨F₁, V₁, hV₁⟩ := h1 T' F' hT
  obtain ⟨U₁, hU₁⟩ := h2 F₀ F₁ ⟨univ ∩ O' ∩ univ, _, ⟨⟨mem_univ x, hx⟩, mem_univ x⟩,
    (hV₁.symm.trans hU).trans hV⟩
  exact ⟨_, ((hV₁.trans hU₁).trans hV.symm).mono hO (by simp)⟩

end QuaternionBundle

end FurtherProofs.Orbifold
