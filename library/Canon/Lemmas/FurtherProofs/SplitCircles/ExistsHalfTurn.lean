/-
Half turns of bundles exist in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.ParallelAutomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegularInvolution
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.CoverCoordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.FibreTurn
import Canon.Lemmas.FurtherProofs.SplitCircles.Sections

/-!
# The existence of half turns

Let an orbifold have split coordinates off two circles.  For every weight the half turns of the
fibres are an automorphism of the bundle over the regular part.  Near the singular points it carries
parallel sections to parallel sections, so it extends to the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_isHalfTurn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val below)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {D : Set (ℝ × ℝ)} {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {e : ℍ[ℝ]} {χ : ℝ × ℝ → ℝ}

/-- The bundle has no curvature. -/
private theorem curvatureMap_eq_zero (h : F.IsSplit D q U) (y : Cover I X) (i j : Fin 3) :
    F.cover.curvatureMap i j y = 0 := by
  refine InstantonKnot.MetricBundle.curvatureMap_eq_zero_of_frequently
    ((mem_closure_iff_frequently.1 (dense_regular y)).mono fun z hz i j => ?_) i j
  obtain ⟨p, hp, hq⟩ := h.exists_eq (below z hz)
  obtain ⟨κ, -, hκ⟩ := QuaternionBundle.exists_coordinates h.toIsFlatSheet hp (y := z)
    (congrArg val hq).symm
  exact InstantonKnot.MetricBundle.curvatureMap_eq_zero_of_isParallelAt
    (P := fun z => (U (κ z)).symm) (fun c => hκ.mono fun w hw => hw.2.2.2 c) i j

section Local

variable {P : RegularPart I X → ℝ × ℝ × ℝ} (h : F.IsSplit D q U) (hD : IsOpen D)
  (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (hχ : IsTurnWeight D e χ)
  (hP : ∀ x, P x ∈ wide D ∧ q (P x) = x ∧ (P x).1 ∈ Ico 0 (2 * Real.pi) ∧
    (P x).2.1 ∈ Ico 0 (2 * Real.pi))
include h hD hD' hP

/-- Coordinates near a regular point of the manifold over the orbifold. -/
private theorem exists_fibreTurn_eq {z : Cover I X} (hz : z ∈ regular) :
    ∃ κ : Cover I X → ℝ × ℝ × ℝ, κ z = P (below z hz) ∧ ∀ᶠ w in 𝓝 z,
      ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ κ w ∧
      (∀ c, F.cover.IsParallelAt (fun z => (U (κ z)).symm c) w) ∧
        ∀ hw : w ∈ regular, fibreTurn U hχ.eq_or_eq χ (P (below w hw)) =
          fibreTurn U hχ.eq_or_eq χ (κ w) := by
  obtain ⟨h1, h2, h3, -⟩ := hP (below z hz)
  obtain ⟨κ, hκz, hκ⟩ := QuaternionBundle.exists_coordinates h.toIsFlatSheet h1 (y := z)
    (congrArg val h2).symm
  refine ⟨κ, hκz, ?_⟩
  have h4 : ∀ᶠ w in 𝓝 z, (κ w).1 ∈ Ioo (-(Real.pi / 2)) (2 * Real.pi) := by
    refine (hκ.self_of_nhds.2.1.continuousAt.fst).eventually_mem (isOpen_Ioo.mem_nhds ?_)
    rw [hκz]
    exact ⟨by linarith [h3.1, Real.pi_pos], h3.2⟩
  filter_upwards [hκ, h4] with w hw hw'
  exact ⟨hw.2.1, hw.2.2.2, fun hr => h.fibreTurn_eq hD' hD hχ hw.1 (hP _).1
    ((Subtype.ext hw.2.2.1).trans (hP (below w hr)).2.1.symm) hw' (hP _).2.2.1⟩

/-- Near the regular points the half turns are smooth. -/
private theorem exists_isCovered_of_mem {y : Cover I X} (hy : y ∈ regular) :
    ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), y ∈ s ∧
      F.cover.IsCovered F.cover (.ofSet s hs) W ∧
        ∀ z ∈ s, ∀ hz : z ∈ regular, W z = fibreTurn U hχ.eq_or_eq χ (P (below z hz)) := by
  obtain ⟨κ, -, hκ⟩ := exists_fibreTurn_eq h hD hD' hχ hP hy
  obtain ⟨s, hs, hso, hys⟩ := eventually_nhds_iff.1 hκ
  exact ⟨s, hso, fun z => fibreTurn U hχ.eq_or_eq χ (κ z), hys,
    InstantonKnot.MetricBundle.isCovered_of_frames (P := fun z => (U (κ z)).symm)
      (Q := fun z => (U (κ z)).symm) (K := fun z => InstantonKnot.Official.conjugation _
        (norm_halfTurnUnit hχ.eq_or_eq (turnAngle χ (κ z)))) contMDiffOn_id
      (fun c z hz => ((hs z hz).2.1 c).1) (fun c z hz => ((hs z hz).2.1 c).1)
      fun c z hz => (hχ.contDiff_conj c).contMDiff.contMDiffAt.comp z (hs z hz).1,
    fun z hz hr => ((hs z hz).2.2 hr).symm⟩

/-- Where the angle is locally constant the half turns keep parallel sections. -/
private theorem isParallelAt_fibreTurn {z : Cover I X} (hz : z ∈ regular)
    (hc : ∀ᶠ p in 𝓝 (P (below z hz)), turnAngle χ p = turnAngle χ (P (below z hz)))
    {R : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ w, ∀ hw : w ∈ regular, R w = fibreTurn U hχ.eq_or_eq χ (P (below w hw)))
    {u : Cover I X → ℍ[ℝ]} (hu : ∀ᶠ w in 𝓝 z, F.cover.IsParallelAt u w) :
    F.cover.IsParallelAt (fun w => R w (u w)) z := by
  obtain ⟨κ, hκz, hκ⟩ := exists_fibreTurn_eq h hD hD' hχ hP hz
  rw [← hκz] at hc
  set g := halfTurnUnit e (turnAngle χ (κ z))
  have h1 : ∀ᶠ w in 𝓝 z, u w = (U (κ w)).symm (U (κ z) (u z)) := by
    obtain ⟨s, hs, hso, hzs, hsc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I) (hκ.and hu)
    refine eventually_of_mem (hso.mem_nhds hzs) ?_
    exact InstantonKnot.MetricBundle.eqOn_of_isParallelAt hso hsc (fun w hw => (hs hw).2)
      (fun w hw => (hs hw).1.2.1 _) hzs ((U (κ z)).symm_apply_apply _).symm
  refine (hκ.self_of_nhds.2.1 (g * U (κ z) (u z) * star g)).congr_of_eventuallyEq ?_
  filter_upwards [h1, hκ, isOpen_regular.mem_nhds hz, hκ.self_of_nhds.1.continuousAt.eventually hc]
    with w hw hw' hr hwc
  refine (U (κ w)).injective ?_
  rw [hR w hr, hw'.2.2 hr, apply_fibreTurn, hwc, hw, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

end Local

section Form

variable {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hb : F.IsBundleMap F (.refl X) V (fun _ => 1) b)
include hb

/-- Parallel sections are carried to sections which are parallel for the other connection. -/
private theorem covForm_eq_zero {x : RegularPart I X} {σ : RegularPart I X → ℍ[ℝ]}
    (hσ : F.onRegular.IsParallelAt σ x) :
    F.onRegular.covForm (b ∘ val) (fun y => (V y.val).symm (σ y)) x = 0 := by
  let φ : X → ℍ[ℝ] := Function.extend val σ 0
  have hφ : φ ∘ val = σ := Function.extend_comp RegularPart.isOpenEmbedding_val.injective σ 0
  have hr := F.toMetricBundle.isBelow_onRegular
  have h1 : F.IsSmoothAt φ x.val := hr.isSmoothAt_comp_iff.1 (by rw [hφ]; exact hσ.1)
  have h2 : F.IsSmoothAt (fun y => (V y).symm (φ y)) x.val := hb.isSmoothAt_comp (mem_univ _) h1
  have h3 : (fun y : RegularPart I X => (V y.val).symm (σ y)) =
      (fun y => (V y).symm (φ y)) ∘ val := by
    rw [← hφ]
    rfl
  have h4 (l : Fin 3) : F.deriv l φ x.val = 0 := by
    refine (hr.deriv_comp h1.isDiffAt l).symm.trans ?_
    rw [hφ]
    exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a l) hσ.2
  refine PiLp.ext fun i => ?_
  have h5 : F.deriv i (fun y => (V y).symm (φ y)) x.val = (V x.val).symm (∑ l,
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i l • F.deriv l φ x.val) -
        ⁅b x.val i, (V x.val).symm (φ x.val)⁆ := hb.deriv_comp i (mem_univ _) h1.isDiffAt
  rw [InstantonKnot.QuaternionBundle.covForm_apply, h3]
  refine (congrArg (· + _) ((hr.deriv_comp h2.isDiffAt i).trans h5)).trans ?_
  simp [h4, show φ x.val = σ x from congrFun hφ x]

/-- The other connection in coordinates. -/
private theorem pullForm_eq [CompactSpace X] (h : F.IsSplit D q U) (hD : IsOpen D)
    (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (hχ : IsTurnWeight D e χ)
    (hV : ∀ x a, V x (V x a) = a) (hVU : ∀ p ∈ slab, ∀ a, U p (V (q p).val a) =
      halfTurnUnit e (turnAngle χ p) * U p a * star (halfTurnUnit e (turnAngle χ p)))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v : ℝ × ℝ × ℝ) :
    T.onRegular.pullForm q U (b ∘ val) p v = fderiv ℝ (turnAngle χ) p v • e := by
  have hpw : p ∈ wide D := .inl hp
  have h1 : F.IsConnection b := ⟨MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift trivial,
    hb.re_eq_zero⟩
  refine sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun a => ?_)
  · rw [Quaternion.re_sub, (h.isConnection hD hD' h1).re hpw, Quaternion.re_smul,
      (re_eq_zero_and_of_or hχ.eq_or_eq).1, smul_zero, sub_zero]
  set g := halfTurnUnit e (turnAngle χ p) with hg
  obtain ⟨c, rfl⟩ : ∃ c, g * c * star g = a :=
    (InstantonKnot.Official.conjugation g (norm_halfTurnUnit hχ.eq_or_eq _)).surjective a
  obtain ⟨σ, hσ, hσ'⟩ := h.isParallelAlong c ⟨p, hpw⟩
  let u (y : RegularPart I X) : ℍ[ℝ] := (V y.val).symm (σ y)
  have h2 : ∀ᶠ z in 𝓝 p, U z (u (q z)) =
      halfTurnUnit e (turnAngle χ z) * c * star (halfTurnUnit e (turnAngle χ z)) := by
    have h3 : ∀ᶠ z in 𝓝 p, (U z).symm c = σ (q z) := by
      rw [← map_nhds_subtype_coe_eq_nhds hpw (h.isOpen.mem_nhds hpw)]
      exact hσ'
    filter_upwards [h3, isOpen_slab.mem_nhds hp] with z hz hz'
    have h4 : u (q z) = V (q z).val ((U z).symm c) := by
      rw [hz]
      exact (V _).symm_apply_eq.2 (hV _ _).symm
    rw [h4, hVU z hz', LinearIsometryEquiv.apply_symm_apply]
  have h3 := (h.isSmoothAt hpw (hχ.contDiff_conj c).contDiffOn h2).2 v
  have h4 := h.pullForm_covForm (u := u) hpw (b ∘ val) v
  have h5 : T.onRegular.pullForm q U (F.onRegular.covForm (b ∘ val) u) p v = 0 := by
    refine (U p).map_eq_zero_iff.2 ?_
    show T.onRegular.value (F.onRegular.covForm (b ∘ val) u (q p)) (q p) _ = 0
    rw [covForm_eq_zero hb hσ.self_of_nhds, InstantonKnot.MetricFrame.value_apply]
    simp
  rw [h5, h3, hχ.fderiv_conj, h2.self_of_nhds, ← hg, neg_add_eq_sub] at h4
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm]
  exact h4.symm

end Form

/-- **Half turns of the bundle exist** for every weight. -/
theorem QuaternionBundle.IsSplit.exists_isHalfTurn [MeasurableSpace E] [BorelSpace E] [T2Space X]
    [CompactSpace X] [CompactSpace (Cover I X)] {K : Set ℝ} {r R : ℝ} (hK : IsRow K r R)
    (h : F.IsSplit (discs K r) q U)
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
    (hχ : IsTurnWeight (discs K r) e χ) : ∃ V b, F.IsHalfTurn q U e χ V b := by
  classical
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  choose P hP using h.exists_mem_Ico hD'
  let S (x : RegularPart I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fibreTurn U hχ.eq_or_eq χ (P x)
  obtain ⟨Z, hZ, hZc, hZ'⟩ := hχ.exists_isCompact
  have h1 : IsClosed (val '' (q '' Z)) := ((hZc.image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono hZ)).image
      RegularPart.isOpenEmbedding_val.continuous).isClosed
  -- the half turns on the manifold over the orbifold
  have h2 (y : Cover I X) : ∃ (s : Set (Cover I X)) (hs : IsOpen s)
      (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), y ∈ s ∧ F.cover.IsCovered F.cover (.ofSet s hs) W ∧
        ∀ z ∈ s, ∀ hz : z ∈ regular, W z = S (below z hz) := by
    by_cases hy : y ∈ regular
    · exact exists_isCovered_of_mem h hD hD' hχ hP hy
    let R (z : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
      if hz : z ∈ regular then S (below z hz) else .refl ℝ ℍ[ℝ]
    have hR (z) (hz : z ∈ regular) : R z = S (below z hz) := dif_pos hz
    have h3 : ∀ᶠ z in 𝓝 y, proj z ∉ val '' (q '' Z) := by
      refine continuous_proj.continuousAt.eventually_mem (h1.isOpen_compl.mem_nhds ?_)
      rintro ⟨x, -, hx⟩
      exact hy (lift_mem_regular_iff.1 (hx ▸ x.2))
    obtain ⟨s, hs, W, hys, hW, hWR⟩ := ht.exists_isCovered (x := y) (R := R) (F := F.cover)
      (.of_forall fun z => curvatureMap_eq_zero h z) (by
        filter_upwards [h3] with z hz hr u hu
        have hr := not_not.1 hr
        exact isParallelAt_fibreTurn h hD hD' hχ hP hr
          (hZ' _ (fun hp => hz ⟨_, ⟨_, hp, (hP _).2.1⟩, rfl⟩)
            (Ico_subset_Icc_self (hP _).2.2.1) (Ico_subset_Icc_self (hP _).2.2.2)) hR hu)
    exact ⟨s, hs, W, hys, hW, fun z hz hr => (hWR z hz (not_not.2 hr)).trans (hR z hr)⟩
  obtain ⟨V, b, hb, hV, hVS⟩ := QuaternionBundle.exists_isBundleMap_of_regular
    (fun x => fibreTurn_mul _ _ fun a c => h.map_mul a c (hP x).1)
    (fun x => fibreTurn_fibreTurn hχ.eq_or_eq χ (P x)) h2
  have h3 {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (a : ℍ[ℝ]) : U p (V (q p).val a) =
      halfTurnUnit e (turnAngle χ p) * U p a * star (halfTurnUnit e (turnAngle χ p)) := by
    rw [hVS, ← apply_fibreTurn hχ.eq_or_eq]
    refine congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => U p (L a)) ?_
    exact h.fibreTurn_eq hD' hD hχ (.inl hp) (hP _).1 (hP (q p)).2.1.symm
      ⟨by linarith [hp.1.1, Real.pi_pos], hp.1.2⟩ (hP _).2.2.1
  exact ⟨V, b, hb, hV, h3, pullForm_eq hb h hD hD' hχ hV fun p => h3⟩

end FurtherProofs.Orbifold
