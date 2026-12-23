/-
Frames of bundles over orbifolds in which the moves are constant.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart

/-!
# Frames in which the moves are constant

Over a chart of an orbifold in which the moves are linear, a bundle of quaternion algebras has a
smooth frame in which the moves are constant.  So its sections are functions on a ball, and moves
act linearly on the ball and on the values.

## Main definition

* `FurtherProofs.Orbifold.IsLinearFrame`: such frames.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.exists_isLinearFrame`: they exist.
* `FurtherProofs.Orbifold.IsLinearFrame.isSmoothAt_iff`: smooth sections.
* `FurtherProofs.Orbifold.IsLinearFrame.exists_section`: sections from functions on the ball.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Metric Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- The isomorphisms `G z` of the fibres of the bundle with the quaternions are smooth on the ball
of a linear chart, and in them the moves are the constant maps `C`. -/
structure IsLinearFrame (F : QuaternionBundle T) (p : EuclideanSpace ℝ (Fin n) → T.cover.piece k)
    (R : ℝ) (s : Finset (Move I X))
    (L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (z : EuclideanSpace ℝ (Fin n)) (a b : ℍ[ℝ]) : G z (a * b) = G z a * G z b
  contMDiffAt_iff {a : WithTop ℕ∞} (ha : a ≤ ∞) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
    (f : Cover I X → ℍ[ℝ]) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) a (F.cover.read k f) (p z) ↔
      ContDiffAt ℝ a (fun z => G z (f (p z))) z
  apply_isometry {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
    (p z : Cover I X) ∈ regular → ∀ q, G (L m z) q = C m (G z q)
  exists_apply_eq {z z' : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (hz' : z' ∈ ball 0 R) :
    proj (p z' : Cover I X) = proj (p z : Cover I X) → ∃ m ∈ s, L m z = z' ∧
      ∀ q, G z' q = C m (G z q)

/-- Conjugation with a unit quaternion. -/
private def conjIsometry (u : ℍ[ℝ]) (hu : ‖u‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := u⁻¹ * q * u
  invFun q := u * q * u⁻¹
  left_inv q := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
    simp [mul_assoc, h0]
  right_inv q := by
    have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
    simp [mul_assoc, h0]
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' c a := by simp
  norm_map' q := by simp [hu]

/-- Functions on the manifold are smooth if they are so in the chart. -/
theorem IsLinearChart.contMDiffAt_iff (h : IsLinearChart T k p r R θ s L) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a : WithTop ℕ∞} (ha : a ≤ ∞)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) {g : Cover I X → V} :
    ContMDiffAt I 𝓘(ℝ, V) a g (p z) ↔ ContDiffAt ℝ a (fun y => g (p y)) z := by
  refine ⟨fun hg => (hg.comp z ((h.contMDiffAt_val hz).of_le ha)).contDiffAt, fun hg => ?_⟩
  have h1 : p '' ball 0 R ∈ 𝓝 (p z) := h.isOpen_image.mem_nhds (mem_image_of_mem p hz)
  have h2 : ContMDiffAt I 𝓘(ℝ, V) a ((fun y => g (p y)) ∘ r) (p z) :=
    hg.contMDiffAt.comp_of_eq ((h.contMDiffOn_inv.contMDiffAt h1).of_le ha) (h.left_inv z hz)
  refine contMDiffAt_subtype_iff.1 (h2.congr_of_eventuallyEq ?_)
  filter_upwards [h1]
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg (fun z => g (p z)) (h.left_inv y hy).symm

/-- The chart maps neighbourhoods to neighbourhoods. -/
theorem IsLinearChart.map_nhds (h : IsLinearChart T k p r R θ s L) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ ball 0 R) :
    map (fun y => proj (p y : Cover I X)) (𝓝 z) = 𝓝 (proj (p z : Cover I X)) := by
  refine le_antisymm (continuous_proj.continuousAt.comp (h.contMDiffAt_val hz).continuousAt)
    fun U hU => ?_
  have h1 : p '' ball 0 R ∈ 𝓝 (p z) := h.isOpen_image.mem_nhds (mem_image_of_mem p hz)
  have h2 : Tendsto r (𝓝 (p z)) (𝓝 z) := by
    have := h.contMDiffOn_inv.continuousOn.continuousAt h1
    rwa [ContinuousAt, h.left_inv z hz] at this
  rw [← map_proj_nhds, mem_map, ← (T.cover.piece k).isOpenEmbedding'.map_nhds_eq, mem_map]
  filter_upwards [h1, h2 hU]
  rintro _ ⟨y, hy, rfl⟩ hy'
  rwa [mem_preimage, h.left_inv y hy] at hy'

/-- Near the chosen point over a point of the chart, the fibres in the gauge `k` are given by
continuous functions of those in the gauge `i`. -/
private theorem IsLinearChart.exists_fibres (h : IsLinearChart T k p r R θ s L)
    (F : QuaternionBundle T) {u : EuclideanSpace ℝ (Fin n) → ℍ[ℝ]} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ ball 0 R) (hu : ContinuousAt u z) (h0 : u z ≠ 0) {y : Cover I X}
    (hy : y = lift (proj (p z : Cover I X))) {i : T.cover.Index} (hi : y ∈ T.cover.source i) :
    ∃ (ζ : Cover I X → EuclideanSpace ℝ (Fin n)) (Φ : ℍ[ℝ] → Cover I X → ℍ[ℝ]),
      ζ y = z ∧ ContinuousAt ζ y ∧ (∀ a, ContinuousAt (Φ a) y) ∧
      ∀ᶠ w in 𝓝[insert y regular] y, ζ w ∈ ball 0 R ∧ proj (p (ζ w) : Cover I X) = proj w ∧
        (w ∈ regular → (p (ζ w) : Cover I X) ∈ regular) ∧
        ∀ q, (u (ζ w))⁻¹ * F.cover.turn k (p (ζ w)) q * u (ζ w) = Φ (F.cover.turn i w q) w := by
  classical
  set b := base (p z : Cover I X)
  have hb : IsMatched b y := hy ▸ isMatched_base _
  have hbz : move b y = p z := by rw [hy, move_base]
  have hbc : Tendsto (move b) (𝓝 y) (𝓝 (p z : Cover I X)) := by
    have := (move b).continuousAt hb.1
    rwa [ContinuousAt, hbz] at this
  let r' (w : Cover I X) : EuclideanSpace ℝ (Fin n) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hr' (w : T.cover.piece k) : r' w = r w := dif_pos w.2
  have hrp {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ball 0 R) : r' (p v) = v := by
    rw [hr', h.left_inv v hv]
  have hrc : ContinuousAt r' (p z) := by
    refine (T.cover.piece k).isOpenEmbedding'.continuousAt_iff.1 ?_
    have h1 := h.contMDiffOn_inv.continuousOn.continuousAt
      (h.isOpen_image.mem_nhds (mem_image_of_mem p hz))
    exact h1.congr (.of_forall fun w => (hr' w).symm)
  have hO : (fun v => (p v : Cover I X)) '' ball 0 R ∈ 𝓝 (p z : Cover I X) :=
    h.isUniformized.isOpen.mem_nhds ⟨z, hz, rfl⟩
  have hζy : r' (move b y) = z := by rw [hbz, hrp hz]
  have hζ : ContinuousAt (fun w => r' (move b w)) y :=
    ContinuousAt.comp (g := r') (by rwa [hbz]) ((move b).continuousAt hb.1)
  refine ⟨fun w => r' (move b w), fun a w => (u (r' (move b w)))⁻¹ *
    F.cover.change k (T.carry b i) (move b w) a * u (r' (move b w)), hζy, hζ, fun a => ?_, ?_⟩
  · have h1 : ContinuousAt (fun w => u (r' (move b w))) y :=
      ContinuousAt.comp (g := u) (by rwa [hζy]) hζ
    have h2 : ContinuousAt (fun w => F.cover.change k (T.carry b i) (move b w) a) y := by
      have h3 := T.mem_source_carry hb.1 hi
      rw [hbz] at h3
      have h4 := (F.cover.contMDiffAt_change (p z).2 h3).continuousAt
      exact (ContinuousAt.comp (by rwa [hbz]) ((move b).continuousAt hb.1)).clm_apply
        continuousAt_const
    exact ((h1.inv₀ (by rwa [hζy])).mul h2).mul h1
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hbc hO),
      mem_nhdsWithin_of_mem_nhds ((move b).open_source.mem_nhds hb.1),
      mem_nhdsWithin_of_mem_nhds ((T.cover.isOpen_source i).mem_nhds hi)] with w hw hwO hwb hwi
    obtain ⟨v, hv, hvw : (p v : Cover I X) = move b w⟩ := hwO
    have h1 : r' (move b w) = v := by rw [← hvw, hrp hv]
    have h2 : IsMatched b w := hw.elim (fun h3 => h3 ▸ hb) fun h3 => ⟨hwb, .inl h3⟩
    simp only [h1, hvw, F.cover.change_apply, F.turn_carry h2 hwi,
      LinearIsometryEquiv.symm_apply_apply]
    exact ⟨hv, proj_move b hwb, (move_mem_regular_iff b hwb).2, fun q => trivial⟩

/-- **A smooth frame in which the moves are constant.** -/
theorem IsLinearChart.exists_isLinearFrame [I.Boundaryless] (h : IsLinearChart T k p r R θ s L)
    (F : QuaternionBundle T) : ∃ G C, IsLinearFrame F p R s L G C := by
  classical
  obtain ⟨u, C, hu, hC⟩ := h.exists_gauge F
  let u' (z : EuclideanSpace ℝ (Fin n)) : ℍ[ℝ] := if z ∈ ball 0 R then u z else 1
  have hu' (z : EuclideanSpace ℝ (Fin n)) : ‖u' z‖ = 1 := by
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · simp only [u', if_pos hz, (hu z hz).2]
    · simp only [u', if_neg hz, norm_one]
  have hu1 {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : u' z = u z := if_pos hz
  let G (z : EuclideanSpace ℝ (Fin n)) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    (F.cover.turn k (p z)).trans (conjIsometry (u' z) (hu' z))
  have hG (z : EuclideanSpace ℝ (Fin n)) (q : ℍ[ℝ]) :
    G z q = (u' z)⁻¹ * F.cover.turn k (p z) q * u' z := rfl
  refine ⟨G, C, fun z a b => ?_, fun {a} ha {z} hz f => ?_, fun {m} hm {z} hz hz' q => ?_,
    fun {z z'} hz hz' hzz => ?_⟩
  · have h0 : u' z ≠ 0 := norm_ne_zero_iff.1 (by simp [hu'])
    simp only [hG, F.turn_mul, mul_assoc, mul_inv_cancel_left₀ h0]
  · rw [h.contMDiffAt_iff ha hz]
    have h1 : ContDiffAt ℝ a u' z := ((hu z hz).1.of_le ha).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hu1 hy)
    have h0 (z : EuclideanSpace ℝ (Fin n)) : u' z ≠ 0 := norm_ne_zero_iff.1 (by simp [hu'])
    have h2 : ContDiffAt ℝ a (fun z => (u' z)⁻¹) z := by
      have h3 : ContDiffAt ℝ a Inv.inv (u' z) := by
        simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := a) (Units.mk0 _ (h0 z))
      exact h3.comp z h1
    refine ⟨fun hf => (h2.mul hf).mul h1, fun hf => ?_⟩
    refine ((h1.mul hf).mul h2).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [hG, InstantonKnot.MetricBundle.read, mul_assoc, h0]
  · have hL : L m z ∈ ball 0 R := by simpa using hz
    rw [hG, hG, hu1 hL, hu1 hz]
    exact hC m hm z hz hz' q
  · have huc {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : ContinuousAt u' z :=
      (hu z hz).1.continuousAt.congr (by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (hu1 hy).symm)
    have h0 (z : EuclideanSpace ℝ (Fin n)) : u' z ≠ 0 := norm_ne_zero_iff.1 (by simp [hu'])
    set y : Cover I X := lift (proj (p z : Cover I X)) with hy
    have hi := T.cover.mem_source_index y
    set i := T.cover.index y
    obtain ⟨ζ, Φ, hζy, hζ, hΦ, h1⟩ := h.exists_fibres F hz (huc hz) (h0 z) rfl hi
    obtain ⟨ζ', Φ', hζy', hζ', hΦ', h1'⟩ := h.exists_fibres F hz' (huc hz') (h0 z')
      (by rw [hzz]) hi
    have h2 : ∀ᶠ w in 𝓝[regular] y, ∃ m ∈ s, L m (ζ w) = ζ' w ∧ ∀ a, Φ' a w = C m (Φ a w) := by
      filter_upwards [self_mem_nhdsWithin, h1.filter_mono (nhdsWithin_mono _ (subset_insert _ _)),
        h1'.filter_mono (nhdsWithin_mono _ (subset_insert _ _))]
        with w hw ⟨h3, h4, h5, h6⟩ ⟨h3', h4', _, h6'⟩
      obtain ⟨m, hm, h7 : move m (p (ζ w)) = p (ζ' w)⟩ :=
        h.isUniformized.surjOn ⟨ζ w, h3, rfl⟩ ⟨⟨ζ' w, h3', rfl⟩, h4'.trans h4.symm⟩
      have h8 : L m (ζ w) = ζ' w := by
        rw [← h.apply_isometry hm h3] at h7
        rw [← h.left_inv _ (by simpa using h3 : L m (ζ w) ∈ ball 0 R), Subtype.ext h7,
          h.left_inv _ h3']
      refine ⟨m, hm, h8, fun a => ?_⟩
      obtain ⟨q, rfl⟩ := (F.cover.turn i w).surjective a
      have h9 := hC m hm (ζ w) h3 (h5 hw) q
      rw [h8] at h9
      rw [← h6, ← h6', hu1 h3, hu1 h3', h9]
    obtain ⟨m, hm, h3⟩ : ∃ m ∈ s, ∃ᶠ w in 𝓝[regular] y,
        L m (ζ w) = ζ' w ∧ ∀ a, Φ' a w = C m (Φ a w) := by
      by_contra h3
      obtain ⟨w, ⟨m, hm, h4⟩, h5⟩ := (h2.and ((eventually_all_finset s).2 fun m hm =>
        not_frequently.1 fun h4 => h3 ⟨m, hm, h4⟩)).exists
      exact h5 m hm h4
    refine ⟨m, hm, ?_, fun q => ?_⟩
    · rw [← hζy, ← hζy']
      exact tendsto_nhds_unique_of_frequently_eq (((L m).continuous.continuousAt.comp
        hζ).tendsto.mono_left nhdsWithin_le_nhds) (hζ'.tendsto.mono_left nhdsWithin_le_nhds)
          (h3.mono fun w hw => hw.1)
    · have h4 := (h1.self_of_nhdsWithin (mem_insert _ _)).2.2.2 q
      have h4' := (h1'.self_of_nhdsWithin (mem_insert _ _)).2.2.2 q
      rw [hζy] at h4
      rw [hζy'] at h4'
      rw [hG, hG, h4, h4']
      exact tendsto_nhds_unique_of_frequently_eq ((hΦ' _).tendsto.mono_left nhdsWithin_le_nhds)
        (((C m).continuous.continuousAt.comp (hΦ _)).tendsto.mono_left nhdsWithin_le_nhds)
          (h3.mono fun w hw => hw.2 _)

namespace IsLinearFrame

variable [I.Boundaryless] {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsLinearFrame F p R s L G C) {f : X → ℍ[ℝ]}
  {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
include h

include hz in
/-- Smooth sections are smooth functions in the frame. -/
theorem isSmoothAt_iff : F.IsSmoothAt f (proj (p z : Cover I X)) ↔
    ContDiffAt ℝ ∞ (fun y => G y (f (proj (p y : Cover I X)))) z := by
  rw [MetricBundle.isSmoothAt_proj, InstantonKnot.MetricBundle.isSmoothAt_iff (p z).2,
    h.contMDiffAt_iff le_rfl hz]
  rfl

include hz in
/-- Differentiable sections are differentiable functions in the frame. -/
theorem isDiffAt_iff : F.IsDiffAt f (proj (p z : Cover I X)) ↔
    ContDiffAt ℝ 1 (fun y => G y (f (proj (p y : Cover I X)))) z := by
  rw [MetricBundle.isDiffAt_proj (p z).2, h.contMDiffAt_iff (by simp) hz]
  rfl

include hz in
/-- The moves are constant on the values of sections in the frame. -/
theorem apply_section (hp : IsLinearChart T k p r R θ s L)
    (hf : F.IsDiffAt f (proj (p z : Cover I X))) {m : Move I X} (hm : m ∈ s) :
    G (L m z) (f (proj (p z : Cover I X))) = C m (G z (f (proj (p z : Cover I X)))) := by
  have hL {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) : L m y ∈ ball 0 R := by simpa using hy
  have hq {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 R) :
      proj (p (L m y) : Cover I X) = proj (p y : Cover I X) := by
    rw [hp.apply_isometry hm hy, proj_move _ (hp.isUniformized.subset_source hm ⟨y, hy, rfl⟩)]
  have h1 := ((h.isDiffAt_iff hz).1 hf).continuousAt
  have h2 := ((h.isDiffAt_iff (hL hz)).1 (by rwa [hq hz])).continuousAt
  have h3 : (𝓝[{y ∈ ball 0 R | (p y : Cover I X) ∈ regular}] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hp.subset_closure hz)
  refine (congrArg (fun x => G (L m z) (f x)) (hq hz)).symm.trans ?_
  refine tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[{y ∈ ball 0 R | (p y : Cover I X) ∈ regular}] z)
    (ContinuousAt.comp h2 (L m).continuous.continuousAt).continuousWithinAt
    (ContinuousAt.comp (C m).continuous.continuousAt h1).continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (congrArg (fun x => G (L m y) (f x)) (hq hy.1)).trans (h.apply_isometry hm hy.1 hy.2 _)

omit [I.Boundaryless] in
/-- **Sections from functions** in the frame on which the moves are constant. -/
theorem exists_section (w : EuclideanSpace ℝ (Fin n) → ℍ[ℝ]) (v : X → ℍ[ℝ]) :
    ∃ f : X → ℍ[ℝ], (∀ z ∈ ball 0 R, (∀ m ∈ s, w (L m z) = C m (w z)) →
      G z (f (proj (p z : Cover I X))) = w z) ∧
      ∀ x ∉ (fun z => proj (p z : Cover I X)) '' ball 0 R, f x = v x := by
  have h1 (x : X) : ∃ a : ℍ[ℝ], (∀ z ∈ ball 0 R, proj (p z : Cover I X) = x →
      (∀ m ∈ s, w (L m z) = C m (w z)) → G z a = w z) ∧
        (x ∉ (fun z => proj (p z : Cover I X)) '' ball 0 R → a = v x) := by
    by_cases hx : x ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
    · obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨(G z').symm (w z'), fun z hz hzz hw => ?_, fun hx => absurd ⟨z', hz', rfl⟩ hx⟩
      obtain ⟨m, hm, rfl, h2⟩ := h.exists_apply_eq hz hz' hzz.symm
      refine (C m).injective ?_
      rw [← h2, (G _).apply_symm_apply, hw m hm]
    · exact ⟨v x, fun z hz hzx => absurd ⟨z, hz, hzx⟩ hx, fun _ => rfl⟩
  choose f h2 h3 using h1
  exact ⟨f, fun z hz => h2 _ z hz rfl, h3⟩

end IsLinearFrame

end FurtherProofs.Orbifold
