/-
Perturbations on the ends of two bundles over the same four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Perturbations on the ends of two bundles over the same four-orbifold

Let an isomorphism of two bundles be on each end a gauge transformation of the slice. Perturbations
of the equation on the ends are equivariant under gauge transformations, so they correspond to
perturbations for the other bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_perturbation`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply pushFun pushFun_apply valueTurn_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W' : F'.Ends S ε}
  {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} {R : ℝ}

/-- The points after the time `R` lie on the ends. -/
private theorem exists_map_eq (W : F.Ends S ε) (hR : 0 ≤ R) {x : M} (hx : R < W.time x) :
    ∃ k, ∃ p : ℝ × (S k).Slice, p ∈ (W.endAt k).map.source ∧ R < ε k * p.1 ∧
      (W.endAt k).map p = x := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hx)
  exact ⟨k, p, hp, hx.trans_eq (W.isEndSystem.apply_map k p hp), rfl⟩

/-- On the ends both bundles are the same. -/
private theorem isIdentification_restr (hW : W'.IsTurned W U u R) {K : Set M}
    (hK : ∀ x ∈ interior Kᶜ, 0 < W.time x) : F'.toMetricBundle.IsIdentification F.toMetricBundle
      ((OpenPartialHomeomorph.refl M).restr Kᶜ) := by
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨k, p, hp, h0, rfl⟩ := exists_map_eq W le_rfl (hK x hx.2)
  have hp' : p ∈ (W'.endAt k).map.source := ((W'.endAt k).mem_source_map p).2 h0
  have h1 : (W'.endAt k).map p = (W.endAt k).map p := hW.map_eq k h0
  have h2 : (W.endAt k).map p ∈ (W'.endAt k).map.target := h1 ▸ (W'.endAt k).map.map_source hp'
  refine ⟨(W'.endAt k).map.symm.trans (W.endAt k).map,
    (W'.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification, ⟨h2, ?_⟩, ?_⟩
  · show (W'.endAt k).map.symm ((W.endAt k).map p) ∈ (W.endAt k).map.source
    rwa [← h1, (W'.endAt k).map.left_inv hp']
  · filter_upwards [(W'.endAt k).map.open_target.mem_nhds h2] with z hz
    obtain ⟨q, hq, rfl⟩ := (W'.endAt k).map.image_source_eq_target.superset hz
    show (W'.endAt k).map q = (W.endAt k).map ((W'.endAt k).map.symm ((W'.endAt k).map q))
    rw [(W'.endAt k).map.left_inv hq, hW.map_eq k (((W'.endAt k).mem_source_map q).1 hq)]

variable [I.Boundaryless] [J.Boundaryless]

/-- The gauge transformation on one end is a section near this end. -/
private theorem exists_section (hW : W'.IsTurned W U u R) (k : κ) {χ : M → ℝ}
    (hχ : IsSmoothFunction I χ) (hs : tsupport χ ⊆ {x | 0 < W.time x}) :
    ∃ f : M → ℍ[ℝ], F.IsSmooth f ∧ (∀ x ∉ (W.endAt k).map.target, f =ᶠ[𝓝 x] 0) ∧
      ∀ p : ℝ × (S k).Slice, 0 < ε k * p.1 →
        f ((W.endAt k).map p) = χ ((W.endAt k).map p) • u k p.2 := by
  set v : M → ℍ[ℝ] := pushFun (W.endAt k).map 0 fun p => u k p.2 with hv
  have hv0 {x : M} (hx : x ∉ (W.endAt k).map.target) : v x = 0 := if_neg hx
  have hvu {p : ℝ × (S k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      v ((W.endAt k).map p) = u k p.2 := pushFun_apply _ _ hp
  have h0 (x : M) (hx : x ∉ (W.endAt k).map.target) : (fun x => χ x • v x) =ᶠ[𝓝 x] 0 := by
    by_cases hx' : x ∈ tsupport χ
    · obtain ⟨l, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hs hx')
      have hl : l ≠ k := by
        rintro rfl
        exact hx ((W.endAt l).map.map_source hp)
      filter_upwards [(W.endAt l).map.open_target.mem_nhds ((W.endAt l).map.map_source hp)]
        with z hz
      rw [hv0 (disjoint_left.1 (W.isEndSystem.disjoint hl) hz), smul_zero, Pi.zero_apply]
    · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, Pi.zero_apply]
  refine ⟨fun x => χ x • v x, MetricBundle.isSmooth_iff.2 fun x => ?_, h0, fun p hp => ?_⟩
  · by_cases hx : x ∈ (W.endAt k).map.target
    · obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
      refine .smul hχ.contMDiffAt (((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1 ?_)
      refine ((static_mem_gaugeGroup (hW.mem_gaugeGroup k)).1.isSmoothAt
        p).congr_of_eventuallyEq ?_
      filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq using hvu hq
    · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (h0 x hx)
  · exact congrArg (χ _ • ·) (hvu (((W.endAt k).mem_source_map p).2 hp))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Terms on the ends are equivariant at the regular points. -/
private theorem toFun_eq_of_regular (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {C : Set M}
    (hC : ∀ x ∈ C, R < W.time x) {χ : M → ℝ} (hχ : IsSmoothFunction I χ)
    (hs : tsupport χ ⊆ {x | 0 < W.time x}) (hχ1 : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1) {P : Perturbation F}
    (hP : P.IsWithin C) {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAB : ∀ x ∈ C, B x = h.carry A x) {x : M}
    (hr : OrbifoldSpace.lift x ∈ (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover I M))) :
    P.toFun B x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x) := by
  by_cases hx : x ∈ C
  swap
  · rw [P.eq_zero fun h => hx (hP.support_subset h), P.eq_zero fun h => hx (hP.support_subset h),
      map_zero]
  obtain ⟨k, p, hp, hpR, rfl⟩ := exists_map_eq W hW.nonneg (hC x hx)
  obtain ⟨f, hf, hf0, hfu⟩ := exists_section hW k hχ hs
  have h1 := P.enorm_mul_sub_le ((W.endAt k).map p) hA hB hf
  have hf1 {q : ℝ × (S k).Slice} (hq : q ∈ (W.endAt k).map.source) (hqC : (W.endAt k).map q ∈ C) :
      f ((W.endAt k).map q) = u k q.2 := by
    rw [hfu q (((W.endAt k).mem_source_map q).1 hq), (hχ1 _ hqC).eq_of_nhds, Pi.one_apply, one_smul]
  have h2 : ∀ y ∈ C, (WithLp.toLp 2 fun i => F.deriv i f y + A y i * f y - f y * B y i :
      FormSpace) = 0 := fun y hy => PiLp.ext fun i => by
    show F.deriv i f y + A y i * f y - f y * B y i = 0
    by_cases hyk : y ∈ (W.endAt k).map.target
    · obtain ⟨q, hq, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hyk
      have h3 : f ∘ (W.endAt k).map =ᶠ[𝓝 q] fun p => u k p.2 := by
        filter_upwards [(W.endAt k).map.open_source.mem_nhds hq,
          ((W.endAt k).map.continuousAt hq).eventually (hχ1 _ hy)] with z hz hz'
        refine (hfu z (((W.endAt k).mem_source_map z).1 hz)).trans ?_
        rw [hz', Pi.one_apply, one_smul]
      have h4 := ((W.endAt k).isIdentification.deriv_comp hq (hf.isDiffAt _) i).symm.trans
        (MetricBundle.deriv_congr_of_eventuallyEq h3 i)
      rw [h4, hf1 hq hy, hAB _ hy, h.carry_map hW hA k
        ((hC _ hy).trans_eq (W.isEndSystem.apply_map k q hq)), gaugeTransform_apply]
      have h0 := ne_zero_of_mem_gaugeGroup (hW.mem_gaugeGroup k) q.2
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, ← mul_assoc,
        mul_inv_cancel₀ h0, one_mul, add_comm, sub_eq_zero]
      rfl
    · rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i
        (notMem_tsupport_iff_eventuallyEq.2 (hf0 y hyk)), (hf0 y hyk).eq_of_nhds]
      simp
  have h3 := hP.eqOn (f := fun y => ‖(WithLp.toLp 2 fun i => F.deriv i f y + A y i * f y -
    f y * B y i : FormSpace)‖ₑ) (g := fun _ => 0)
      (fun y hy => (congrArg enorm (h2 y hy)).trans enorm_zero) hx
  have h4 : P.majorant.toFun (fun _ => 0) ((W.endAt k).map p) = 0 := by
    simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) _
  replace h1 := enorm_eq_zero.1 (nonpos_iff_eq_zero.1 (h1.trans_eq (h3.trans h4)))
  ext i : 1
  have h5 : f ((W.endAt k).map p) * P.toFun B ((W.endAt k).map p) i -
      P.toFun A ((W.endAt k).map p) i * f ((W.endAt k).map p) = 0 :=
    congrArg (fun a : FormSpace => a i) h1
  rw [hf1 hp hx] at h5
  rw [formMap_one_apply, hW.symm_apply k _ hpR hr, mul_assoc, ← sub_eq_zero.1 h5,
    inv_mul_cancel_left₀ (ne_zero_of_mem_gaugeGroup (hW.mem_gaugeGroup k) p.2)]

variable [T2Space M]

/-- **Terms on the ends are equivariant** under the gauge transformations of the slices. -/
private theorem toFun_eq (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {C : Set M}
    (hC : ∀ x ∈ C, R < W.time x) {χ : M → ℝ} (hχ : IsSmoothFunction I χ)
    (hs : tsupport χ ⊆ {x | 0 < W.time x}) (hχ1 : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1) {P : Perturbation F}
    (hP : P.IsWithin C) {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAB : ∀ x ∈ C, B x = h.carry A x) (x : M) :
    P.toFun B x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x) := by
  by_cases hx : x ∈ C
  swap
  · rw [P.eq_zero fun h => hx (hP.support_subset h), P.eq_zero fun h => hx (hP.support_subset h),
      map_zero]
  have hid := (isIdentification_restr hW (K := {x | W.time x ≤ 0}) fun x hx =>
    not_le.1 (interior_subset hx))
  have hx' : x ∈ ((OpenPartialHomeomorph.refl M).restr {x | W.time x ≤ 0}ᶜ).source :=
    ⟨trivial, (W.isEndSystem.isCompact_le 0).isClosed.isOpen_compl.interior_eq.ge
      (not_le.2 (hW.nonneg.trans_lt (hC x hx)))⟩
  refine MetricBundle.eq_of_regular ((P.isSmooth hB).isSmoothAt x) ((hid.values.isSmoothAt_comp_iff
    hx').1 ?_) (.of_forall fun y hy => toFun_eq_of_regular h hW hC hχ hs hχ1 hP hA hB hAB hy)
  have h1 := h.isBundleMap.isFibreMap_values_of_isIsometry
    F.toMetricBundle.isIdentification_refl.toIsIdentification.isIsometry
  simpa [valueTurn_one] using h1.isSmoothAt (x := x) trivial ((P.isSmooth hA).isSmoothAt x)

/-- **Perturbations on the ends correspond.** -/
theorem IsTurn.exists_perturbation (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {C : Set M}
    (hCc : IsClosed C) (hC : ∀ x ∈ C, R < W.time x) {P : Perturbation F} (hP : P.IsWithin C) :
    ∃ P' : Perturbation F', P'.support = P.support ∧
      (∀ f, P'.majorant.toFun f = C.indicator (P.majorant.toFun (C.indicator f))) ∧
      ∀ A, F.IsConnection A → ∀ x, P'.toFun (h.carry A) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x) := by
  set K : Set M := {x | W.time x ≤ R} with hKd
  have hKc : IsCompact K := W.isEndSystem.isCompact_le R
  have hK : ∀ x ∈ K, x ∉ C := fun x hx h => (hC x h).not_ge hx
  have hid := isIdentification_restr hW (K := K) fun x hx =>
    hW.nonneg.trans_lt (not_le.1 (interior_subset hx))
  obtain ⟨δ, χ, χ', hχ, h1⟩ :=
    hid.toIsIdentification.exists_isSharedCutoff_of_isCompact rfl rfl hKc hCc hK
  obtain ⟨P', -, h3, h4⟩ := hχ.symm.exists_perturbation h1 hid.symm (fun f g => hP.eqOn) hCc
    hP.support_subset
  have hs : tsupport χ' ⊆ {x | 0 < W.time x} := fun x hx =>
    hW.nonneg.trans_lt (not_le.1 (interior_subset (hχ.tsupport_subset' hx).2))
  have h0 (A : M → FormSpace) (x : M) : P'.toFun A x = P.toFun (fun y => χ' y • A y) x := by
    rw [h4]
    refine indicator_apply_eq_self.2 fun hx => P.eq_zero fun hx' => hx ?_
    exact ⟨trivial, hKc.isClosed.isOpen_compl.interior_eq.ge
      fun hxK => hK x hxK (hP.support_subset hx')⟩
  refine ⟨{ P' with
    support := P.support
    eq_zero := fun {A x} hx => (h0 A x).trans (P.eq_zero hx) }, rfl, fun f => ?_, fun A hA x => ?_⟩
  · refine (h3 f).trans ?_
    have h5 : ((OpenPartialHomeomorph.refl M).restr Kᶜ).symm '' C = C := image_id C
    rw [h5]
    rfl
  · refine (h0 _ x).trans (toFun_eq h hW hC hχ.contMDiff' hs h1 hP hA ?_ (fun y hy => ?_) x)
    · refine ⟨hχ.symm.isSmooth_smul_comp hid.symm.forms (h.isConnection_carry.2 hA).1,
        fun y i => ?_⟩
      show (χ' y • h.carry A y i).re = 0
      rw [Quaternion.re_smul, (h.isConnection_carry.2 hA).2, smul_zero]
    · beta_reduce
      rw [(h1 y hy).eq_of_nhds, Pi.one_apply, one_smul]

end FurtherProofs.Orbifold.QuaternionBundle
