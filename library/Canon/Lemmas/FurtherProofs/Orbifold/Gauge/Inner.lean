/-
Isomorphisms of a bundle of quaternion algebras with itself.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocallyConstantCocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover
import Canon.Lemmas.FurtherProofs.Orbifold.Singular
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitConjugation

/-!
# Inner isomorphisms

An isomorphism of a bundle of quaternion algebras with itself, over the identity of the base, is
near each regular point the conjugation with a smooth section of length one, which is unique up to
its sign.  Over simply connected open sets these sections fit together.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSmoothAt_conj`: near each point of a
  manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_conj_near`: near each point of an orbifold which
  is not singular.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmoothAt_conj_of_eventually`: sections near
  the points of a simply connected open set.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmoothAt_conj`: over simply connected open
  sets of regular points of an orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ}

/-- **Isomorphisms of a bundle with itself** are near each point the conjugation with a smooth
section. -/
theorem InstantonKnot.QuaternionBundle.exists_isSmoothAt_conj {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M n}
    (F : InstantonKnot.QuaternionBundle T) {O : Set M} {hO : IsOpen O} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ y p q, U y (p * q) = U y p * U y q)
    (hU : F.IsCovered F.toMetricBundle (.ofSet O hO) U) {x : M} (hx : x ∈ O) :
    ∃ s : M → ℍ[ℝ], (∀ y, ‖s y‖ = 1) ∧
      ∀ᶠ y in 𝓝 x, F.IsSmoothAt s y ∧ ∀ q, U y q = s y * q * (s y)⁻¹ := by
  classical
  set k := T.index x
  set φ := extChartAt I x
  -- the isomorphism in a gauge
  let N (z : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (F.turn k z).symm.trans ((U z).trans (F.turn k z))
  have hN (p : ℍ[ℝ]) : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => N z p) (O ∩ T.source k) := fun z hz =>
    ((hU k k z hz.1 hz.2 hz.2).clm_apply contMDiffAt_const).contMDiffWithinAt
  have hNmul (z : M) (p q : ℍ[ℝ]) : N z (p * q) = N z p * N z q := by
    have h1 : (F.turn k z).symm (p * q) = (F.turn k z).symm p * (F.turn k z).symm q :=
      (F.turn k z).injective (by simp [F.turn_mul])
    simp only [N, LinearIsometryEquiv.trans_apply, h1, hmul, F.turn_mul]
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (extChartAt_target_mem_nhds (I := I) x) (extChartAt_preimage_mem_nhds (I := I)
      ((hO.inter (T.isOpen_source k)).mem_nhds ⟨hx, T.mem_source_index x⟩)))
  obtain ⟨g, hg, hg1⟩ := InstantonKnot.exists_conj_of_map_mul Metric.isOpen_ball
    (convex_ball (φ x) r) (τ := fun z => N (φ.symm z)) (fun z => hNmul _) fun p =>
      ((hN p).comp ((contMDiffOn_extChartAt_symm x).mono fun z hz => (hrO hz).1)
        fun z hz => (hrO hz).2).contDiffOn
  let W : Set M := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
  have hW : IsOpen W := isOpen_extChartAt_preimage' x Metric.isOpen_ball
  let s (y : M) : ℍ[ℝ] := if y ∈ W then (F.turn k y).symm (g (φ y)) else 1
  have hs {y : M} (hy : y ∈ W) : s y = (F.turn k y).symm (g (φ y)) := if_pos hy
  refine ⟨s, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ W
    · rw [hs hy, LinearIsometryEquiv.norm_map, (hg1 _ hy.2).1]
    · exact (congrArg norm (if_neg hy)).trans norm_one
  filter_upwards [hW.mem_nhds ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩] with y hy
  have h1 : φ.symm (φ y) = y := φ.left_inv hy.1
  have h2 : y ∈ T.source k := h1 ▸ (hrO hy.2).2.2
  refine ⟨(InstantonKnot.MetricBundle.isSmoothAt_iff h2).2 ?_,
    fun q => (F.turn k y).injective ?_⟩
  · refine ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hy.2)).contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa [φ] using hy.1))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hy] with z hz
    rw [InstantonKnot.MetricBundle.read, hs hz, LinearIsometryEquiv.apply_symm_apply,
      Function.comp_apply]
  · have h3 := (hg1 _ hy.2).2 (F.turn k y q)
    simp only [N, h1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] at h3
    rw [hs hy, h3, F.turn_mul, F.turn_mul, F.turn_inv, LinearIsometryEquiv.apply_symm_apply]

namespace Orbifold

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X n}
  {F : QuaternionBundle T} {O : Set X} {hO : IsOpen O} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X}

/-- If an isomorphism of a bundle with itself is the conjugation with a smooth section over the
regular points of the manifold, it is so over all points which are not singular. -/
private theorem eq_conj_of_regular (hU : F.IsCovered F.toMetricBundle (.ofSet O hO) U) (hx : x ∈ O)
    (hxs : x ∉ singularSet I X) {s : X → ℍ[ℝ]} (hs : F.IsSmoothAt s x) (h0 : s x ≠ 0)
    (h : ∀ᶠ w in 𝓝 (lift x : Cover I X), w ∈ regular →
      ∀ q, U (proj w) q = s (proj w) * q * (s (proj w))⁻¹) (q : ℍ[ℝ]) :
    U x q = s x * q * (s x)⁻¹ := by
  obtain ⟨e, W, he⟩ := hU x hx
  obtain ⟨B, hB, hi⟩ : ∃ B ∈ 𝓝 (lift x : Cover I X), InjOn (proj : Cover I X → X) B := by
    simpa [singularSet] using hxs
  have h1 : ∀ᶠ w in 𝓝 (lift x), e w = w := by
    filter_upwards [hB, he.tendsto_lift hB, e.open_source.mem_nhds he.lift_mem_source]
      with w hw hew hw' using hi hew hw (he.proj_apply hw')
  set k := T.cover.index (lift x)
  have hk : lift x ∈ T.cover.source k := T.cover.mem_source_index _
  set r := F.cover.read k (s ∘ proj)
  have hr : ContinuousAt r (lift x) := ContMDiffAt.continuousAt hs
  have hr0 : r (lift x) ≠ 0 := (map_ne_zero_iff _ (F.cover.turn k _).injective).2 (by
    rwa [Function.comp_apply, proj_lift])
  have hW := (he.isCovered k k _ he.lift_mem_source (by rwa [h1.self_of_nhds]) hk).continuousAt
  have h2 {w : Cover I X} (hw : e w = w) (q : ℍ[ℝ]) : F.cover.readMap F.cover e W k k w
      (F.cover.turn k w q) = F.cover.turn k w (W w q) := by
    rw [InstantonKnot.MetricBundle.readMap, hw]
    simp
  have h3 (w : Cover I X) (q : ℍ[ℝ]) : F.cover.turn k w (s (proj w) * q * (s (proj w))⁻¹) =
      r w * F.cover.turn k w q * (r w)⁻¹ := by
    have h4 := F.onCover.turn_mul k w
    exact (h4 _ _).trans (congrArg₂ (· * ·) (h4 _ _) (F.onCover.turn_inv k w _))
  set v := F.cover.turn k (lift x) q
  have h4 : F.cover.readMap F.cover e W k k (lift x) v = r (lift x) * v * (r (lift x))⁻¹ := by
    refine tendsto_nhds_unique_of_frequently_eq (f := fun w => F.cover.readMap F.cover e W k k w v)
      (g := fun w => r w * v * (r w)⁻¹) (hW.clm_apply continuousAt_const)
        ((hr.mul continuousAt_const).mul (hr.inv₀ hr0))
          ((mem_closure_iff_frequently.1 (dense_regular (lift x))).mp ?_)
    filter_upwards [h, h1, e.open_source.mem_nhds he.lift_mem_source] with w hw hew hwe hwr
    obtain ⟨p, hp⟩ := (F.cover.turn k w).surjective v
    rw [← hp, h2 hew, he.apply_eq hwe (.inr hwr), hw hwr, h3]
  rw [h2 h1.self_of_nhds, ← h3, he.apply_eq he.lift_mem_source (mem_insert _ _), proj_lift] at h4
  exact (F.cover.turn k _).injective h4

/-- Near each point which is not singular an isomorphism of a bundle with itself is the conjugation
with a smooth section. -/
theorem QuaternionBundle.exists_conj_near (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.IsCovered F.toMetricBundle (.ofSet O hO) U) (hx : x ∈ O) (hxs : x ∉ singularSet I X) :
    ∃ (A : Set X) (s : X → ℍ[ℝ]), IsOpen A ∧ x ∈ A ∧ (∀ y, ‖s y‖ = 1) ∧
      ∀ y ∈ A, F.IsSmoothAt s y ∧ ∀ q, U y q = s y * q * (s y)⁻¹ := by
  classical
  obtain ⟨Φ, hΦmul, hΦ, hΦU⟩ := QuaternionBundle.exists_isCovered_onCover hmul hU
  have hx' : lift x ∈ (proj ⁻¹' O : Set (Cover I X)) := by rwa [mem_preimage, proj_lift]
  obtain ⟨σ, hσ, hσx⟩ := F.onCover.exists_isSmoothAt_conj hΦmul hΦ hx'
  obtain ⟨W, hW, hi⟩ : ∃ W ∈ 𝓝 (lift x : Cover I X), InjOn (proj : Cover I X → X) W := by
    simpa [singularSet] using hxs
  obtain ⟨B, hBW, hB, hxB⟩ := mem_nhds_iff.1 (Filter.inter_mem hW (Filter.inter_mem hσx
    ((hO.preimage continuous_proj).mem_nhds hx')))
  let s (y : X) : ℍ[ℝ] := if h : ∃ z ∈ B, proj z = y then σ h.choose else 1
  have hs {z : Cover I X} (hz : z ∈ B) : s (proj z) = σ z := by
    have h : ∃ w ∈ B, proj w = proj z := ⟨z, hz, rfl⟩
    exact (dif_pos h).trans (congrArg σ (hi (hBW h.choose_spec.1).1 (hBW hz).1 h.choose_spec.2))
  have hs1 (y : X) : ‖s y‖ = 1 := by
    by_cases h : ∃ z ∈ B, proj z = y
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hs hz, hσ]
    · exact (congrArg norm (dif_neg h)).trans norm_one
  refine ⟨proj '' B, s, isOpenMap_proj B hB, ⟨_, hxB, proj_lift x⟩, hs1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 : F.IsSmoothAt s (proj z) := by
    refine MetricBundle.isSmoothAt_proj.2 ((hBW hz).2.1.1.congr_of_eventuallyEq ?_)
    filter_upwards [hB.mem_nhds hz] with w hw using hs hw
  have h2 : proj z ∉ singularSet I X := fun h =>
    proj_mem_singularSet.1 h B (hB.mem_nhds hz) (hi.mono fun w hw => (hBW hw).1)
  refine ⟨h1, eq_conj_of_regular hU (hBW hz).2.2 h2 h1 (norm_ne_zero_iff.1 (by simp [hs1])) ?_⟩
  filter_upwards [continuous_proj.continuousAt.preimage_mem_nhds (by
    rw [proj_lift]
    exact (isOpenMap_proj B hB).mem_nhds ⟨z, hz, rfl⟩)] with w hw hr q
  obtain ⟨y, hy, hyw⟩ := hw
  have h3 : y ∈ regular := by rwa [← lift_mem_regular_iff, hyw, lift_mem_regular_iff]
  rw [← hyw, ← hΦU y h3 (hBW hy).2.2, (hBW hy).2.1.2, hs hy]

/-- Sections of length one near the points of a simply connected open set fit together up to signs
if conjugation with them does. -/
theorem QuaternionBundle.exists_isSmoothAt_conj_of_eventually (F : QuaternionBundle T) {O : Set X}
    (hO : IsOpen O) [SimplyConnectedSpace O] {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x ∈ O, ∃ s : X → ℍ[ℝ], ∀ᶠ y in 𝓝 x,
      F.IsSmoothAt s y ∧ ‖s y‖ = 1 ∧ ∀ q, U y q = s y * q * (s y)⁻¹) :
    ∃ s : X → ℍ[ℝ], (∀ x, ‖s x‖ = 1) ∧ (∀ x ∈ O, F.IsSmoothAt s x) ∧
      ∀ x ∈ O, ∀ q, U x q = s x * q * (s x)⁻¹ := by
  classical
  have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Cover I X) := ChartedSpace.locallyPathConnectedSpace H _
  have : LocallyPathConnectedSpace X := (isOpenMap_proj (I := I)).isQuotientMap continuous_proj
    (fun x => ⟨lift x, proj_lift x⟩) |>.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  choose t ht using fun x : O => hU x x.2
  choose A htA hA hxA using fun x : O => mem_nhds_iff.1 (ht x)
  -- the sections agree up to signs, which are locally constant
  have h1 {i j x : O} (hi : x.1 ∈ A i) (hj : x.1 ∈ A j) :
      ‖t i x + t j x‖ = 2 ∧ t j x = t i x ∨ ‖t i x + t j x‖ = 0 ∧ t j x = -t i x :=
    (PropertyP.eq_or_eq_neg_of_forall_conj (htA j hj).2.1 (htA i hi).2.1 fun q => by
      rw [← (htA i hi).2.2, ← (htA j hj).2.2]).imp
        (fun h => ⟨by rw [h, ← two_smul ℝ, norm_smul, (htA i hi).2.1]; norm_num, h⟩)
          fun h => ⟨by rw [h, add_neg_cancel, norm_zero], h⟩
  let g (i j x : O) : ℤˣ := if 1 < ‖t i x + t j x‖ then 1 else -1
  have hg {i j x : O} (hi : x.1 ∈ A i) (hj : x.1 ∈ A j) : t j x = ((g i j x : ℤ) : ℝ) • t i x := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := h1 hi hj
    · simp [show g i j x = 1 from if_pos (h ▸ one_lt_two), h']
    · simp [show g i j x = -1 from if_neg (by norm_num [h]), h']
  have hgc {i j x : O} (hi : x.1 ∈ A i) (hj : x.1 ∈ A j) : ∀ᶠ y in 𝓝 x, g i j y = g i j x := by
    have h2 : ContinuousAt (fun y : O => ‖t i y + t j y‖) x :=
      ((htA i hi).1.add (htA j hj).1).continuousAt_norm.comp continuousAt_subtype_val
    obtain ⟨h, -⟩ | ⟨h, -⟩ := h1 hi hj
    · filter_upwards [h2.eventually (lt_mem_nhds (h ▸ one_lt_two))] with y hy
      norm_num [g, h, hy]
    · filter_upwards [h2.eventually (gt_mem_nhds (h ▸ one_pos))] with y hy
      norm_num [g, h, hy.not_gt]
  obtain ⟨c, hc, hcg⟩ := FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle
    (U := fun i : O => (Subtype.val ⁻¹' A i : Set O))
    (fun i => (hA i).preimage continuous_subtype_val) (fun x => ⟨x, hxA x⟩) (g := g)
    (fun i j x hx => hgc hx.1 hx.2) fun i j k x hx => by
      have h2 := hg hx.1.1 hx.2
      rw [hg hx.1.2 hx.2, hg hx.1.1 hx.1.2, smul_smul] at h2
      have h3 := smul_left_injective ℝ (norm_ne_zero_iff.1 (by simp [(htA i hx.1.1).2.1])) h2
      exact Units.ext (by exact_mod_cast h3)
  let s (x : X) : ℍ[ℝ] := if h : x ∈ O then ((c ⟨x, h⟩ ⟨x, h⟩ : ℤ) : ℝ) • t ⟨x, h⟩ x else 1
  have hs {i x : O} (hi : x.1 ∈ A i) : s x = ((c i x : ℤ) : ℝ) • t i x := by
    refine (dif_pos x.2).trans ?_
    rw [← hcg i x x ⟨hi, hxA x⟩, hg hi (hxA x), smul_smul]
    obtain h | h := Int.units_eq_one_or (g i x x) <;> simp [h]
  refine ⟨s, fun x => ?_, fun x hx => ?_, fun x hx q => ?_⟩
  · by_cases hx : x ∈ O
    · rw [hs (x := ⟨x, hx⟩) (hxA _), norm_smul, (htA ⟨x, hx⟩ (hxA _)).2.1]
      obtain h | h := Int.units_eq_one_or (c ⟨x, hx⟩ ⟨x, hx⟩) <;> simp [h]
    · exact (congrArg norm (dif_neg hx)).trans norm_one
  · refine (MetricBundle.IsSmoothAt.smul (φ := fun _ => ((c ⟨x, hx⟩ ⟨x, hx⟩ : ℤ) : ℝ))
      contMDiffAt_const (htA ⟨x, hx⟩ (hxA _)).1).congr_of_eventuallyEq ?_
    rw [Filter.EventuallyEq, ← hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩,
      Filter.eventually_map]
    filter_upwards [hc ⟨x, hx⟩ ⟨x, hx⟩ (hxA _), continuousAt_subtype_val.preimage_mem_nhds
      ((hA ⟨x, hx⟩).mem_nhds (hxA _))] with y hy hyA
    rw [hs hyA, hy]
  · rw [hs (x := ⟨x, hx⟩) (hxA _), (htA ⟨x, hx⟩ (hxA _)).2.2]
    obtain h | h := Int.units_eq_one_or (c ⟨x, hx⟩ ⟨x, hx⟩) <;> simp [h]

/-- **Isomorphisms of a bundle with itself** over a simply connected open set of regular points are
conjugations with smooth sections. -/
theorem QuaternionBundle.exists_isSmoothAt_conj (F : QuaternionBundle T) {O : Set X} (hO : IsOpen O)
    [SimplyConnectedSpace O] (hs : Disjoint O (singularSet I X)) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.IsCovered F.toMetricBundle (.ofSet O hO) U) :
    ∃ s : X → ℍ[ℝ], (∀ x, ‖s x‖ = 1) ∧ (∀ x ∈ O, F.IsSmoothAt s x) ∧
      ∀ x ∈ O, ∀ q, U x q = s x * q * (s x)⁻¹ :=
  F.exists_isSmoothAt_conj_of_eventually hO fun x hx => by
    obtain ⟨A, s, hA, hxA, hs1, h⟩ := exists_conj_near hmul hU hx (disjoint_left.1 hs hx)
    exact ⟨s, (hA.eventually_mem hxA).mono fun y hy => ⟨(h y hy).1, hs1 y, (h y hy).2⟩⟩

end Orbifold

end FurtherProofs
