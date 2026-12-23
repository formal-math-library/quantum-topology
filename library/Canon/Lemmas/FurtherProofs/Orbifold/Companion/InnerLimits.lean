/-
Limits of solutions of small dimension on four-orbifolds with closed strata.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Bubbles
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.CalmSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OnePiece
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RelativeSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BubbleLoss
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FilledBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.GluedNearFinite

/-!
# Limits without bubbles on orbifolds with closed strata

Connections over a four-orbifold with cylindrical ends solve the equations of a family up to later
and later times.  If bubbles form, there is a solution on a bundle which is changed near finitely
many points, with less charge.  If the solutions on all such bundles have at least the dimension
`m`, then the given connections have a larger dimension.  So no bubbles form if the dimension is
small.

## Main results

* `FurtherProofs.Orbifold.Family.HasRegluedDimensions.areCalmAt_or_le`: connections on bundles
  which are changed in smaller and smaller holes.
* `FurtherProofs.Orbifold.Family.HasRegluedDimensions.hasInnerLimits`: connections on one bundle.
-/

open scoped Manifold Quaternion Topology ENNReal
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- Transforms which are near a class. -/
private theorem SliceDatum.IsNear.of_gaugeTransform {N : SliceDatum J} {δ : ℝ}
    {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass} {g : N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.gaugeGroup) (h : N.IsNear δ (N.bundle.gaugeTransform g A) s) :
    N.IsNear δ A s := by
  obtain ⟨X, hX, g', hg', h⟩ := h
  refine ⟨X, hX, g * g', mul_mem hg hg', fun y => ?_⟩
  rw [gaugeTransform_mul hg hg']
  exact h y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The charge of transforms** where two bundles are the same. -/
private theorem QuaternionBundle.IsRelative.chargeDensity_eq {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} {D : Set M} (h : F'.IsRelative F Dᶜ) (hD : IsClosed D)
    {A A' : M → FormSpace} (hA : F.IsConnection A) (hA' : F'.IsConnection A') {g : M → ℍ[ℝ]}
    (hg : ∀ x ∉ D, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ A' x = F.gaugeTransform g A x) {x : M}
    (hx : x ∉ D) : F'.chargeDensity A' x = F.chargeDensity A x := by
  obtain ⟨K, hK, -, hKD, hF⟩ := h.exists_isIdentification
  have hxK : x ∈ (OpenPartialHomeomorph.ofSet Kᶜ hK.isOpen_compl).source :=
    fun h => disjoint_left.1 hKD h hx
  exact (chargeDensity_comp hF hxK ((hF.forms.isDiffAt_comp_iff hxK).1 (hA'.1.isDiffAt x))).trans
    (((HasSameCurvature.of_eventuallyEq (eventually_of_mem (hD.isOpen_compl.mem_nhds hx) fun y hy =>
      (hg y hy).2)).trans (.gaugeTransform (hA.1.isDiffAt x) (hg x hx).1.1
        (hg x hx).1.2)).chargeDensity_eq)

variable {κ : Type} {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ}
  {W : F.Ends N ε} {C : Set M} {ι : Type} {t : ι → ℝ}

/-- **The classes far out** of transforms on another bundle. -/
private theorem eq_of_isNear {l : Filter ι} [l.NeBot] (hN : ∀ k, (N k).term.IsRegular)
    {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) {D : Set M} (hD : IsCompact D) {A A' : ι → M → FormSpace}
    {g : ι → M → ℍ[ℝ]} (hg : ∀ᶠ n in l, ∀ x ∉ D, (F.IsSmoothAt (g n) x ∧ ‖g n x‖ = 1) ∧
      A' n x = F.gaugeTransform (g n) (A n) x) (ht : Tendsto t l atTop)
    {u u' : ∀ k, (N k).CriticalClass} (hu : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ᶠ n in l, ∀ k r, R ≤ ε k * r →
      ε k * r ≤ t n → (N k).IsNear δ ((W.toEnd k).slice (A n) r) (u k)) {q' : ℝ}
    (hq' : (h.ends W hWC).IsNearUntil l A' t u' q') : u' = u := by
  funext k
  obtain ⟨δ, hδ, h1⟩ := SliceDatum.exists_forall_isNear_eq (hN k)
  obtain ⟨R, hR⟩ := hu δ hδ
  obtain ⟨R', hR'⟩ := hq'.exists_isNear hδ
  obtain ⟨c, hc⟩ := (hD.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨n, h2, h3, h4, h5⟩ := (hR.and (hR'.and (hg.and
    (ht.eventually_gt_atTop (max (max R R') (max c 0)))))).exists
  obtain ⟨h6, h7⟩ := max_lt_iff.1 h5
  obtain ⟨hR, hR'⟩ := max_lt_iff.1 h6
  obtain ⟨hc', h0⟩ := max_lt_iff.1 h7
  have h8 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h9 (y : (N k).Slice) : (W.endAt k).map (ε k * t n, y) ∉ D := fun h => by
    have h10 := hc (mem_image_of_mem _ h)
    rw [W.time_map k (p := (ε k * t n, y)) (h0.trans_eq h8.symm)] at h10
    exact (h10.trans_lt (hc'.trans_eq h8.symm)).false
  obtain ⟨hgs, hgA⟩ := (W.toEnd k).slice_gaugeTransform_of_forall (h0.trans_eq h8.symm)
    fun y => (h4 _ (h9 y)).1
  have h10 : ((h.ends W hWC).toEnd k).slice (A' n) (ε k * t n) =
      (W.toEnd k).slice (F.gaugeTransform (g n) (A n)) (ε k * t n) := funext fun y =>
    PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (h4 _ (h9 y)).2
  exact h1 _ _ _ (.of_gaugeTransform hgs (Eq.mp (congrArg (fun B => (N k).IsNear δ B (u' k))
    (h10.trans (hgA (A n)))) (h3 k _ (hR'.le.trans_eq h8.symm) h8.le)))
      (h2 k _ (hR.le.trans_eq h8.symm) h8.le)

variable [T2Space M] [SigmaCompactSpace M] [Finite κ] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {U : Set Λ} {ν m : ℕ}

/-- **No bubbles** form if the dimension is small.  Each connection may live on another bundle, as
long as the bundles are changed in smaller and smaller holes at the points of `S`. -/
theorem Family.HasRegluedDimensions.areCalmAt_or_le (h : P.HasRegluedDimensions W C U m)
    (hM : HasIndexStep ν I M) (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hM' : IsSharp I M) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hCF : ∀ x ∈ C, F.HasOuterExtension x) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x ∉ C, HasSignChart 4 I x) {S Q : Set M} (hS : S.Finite) (hSC : Disjoint S C)
    (hQ : IsOpen Q) (hSQ : S ⊆ Q) {l : Ultrafilter ι} {T' : ι → MetricFrame I M 4}
    {F' : ∀ n, QuaternionBundle (T' n)} (hF : ∀ n, (F' n).IsRelative F C)
    (hQF : ∀ B ∈ 𝓝ˢ S, ∀ᶠ n in l, (F' n).IsReglued F Q B) {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
    (h₀ : W.HasIndices P.fixedTerm c₀) {l₀ : Λ} (hl₀ : l₀ ∈ U) {z : ι → Λ × (M → FormSpace)}
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) {u : ∀ k, (N k).CriticalClass} {q : ℝ}
    (hz : ∀ n, (F' n).IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r →
      (((hF n).carryFamily h.isClosed h.isWithin).problem fun _ _ => ()).equation (z n) x = 0)
    (hq : W.AreNearUntil F' l (fun n => (z n).2) t u q) :
    (∀ x, AreCalmAt F' l (fun n => (z n).2) x) ∨ ν + m ≤ 4 * q + c₀ u + finrank ℝ Λ := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hPa := hP.isAdapted
  have hC := h.isClosed
  have hPC := h.isWithin
  have hT (n : ι) : (T' n).volume = T.volume := (hF n).isIdentification_frame.volume_eq
  have hτ := W.isEndSystem.contMDiff.continuous
  have hnhds (x : M) : {y | W.time y < W.time x + 1} ∈ 𝓝 x :=
    (isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (W.time x))
  have hlate (x : M) : ∀ᶠ n in l, ∀ y, W.time y < W.time x + 1 → W.time y < t n + 0 :=
    (hq.tendsto.eventually_ge_atTop (W.time x + 1)).mono fun n hn y hy => by linarith
  have hoff {S : Set M} (hS : S.Finite) {x : M} (hx : x ∉ S) :
      ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝ˢ S, Disjoint U V :=
    Filter.disjoint_iff.1 (disjoint_nhds_nhdsSet.2 fun h => hx (hS.isClosed.closure_eq ▸ h))
  -- the energy concentrates at finitely many points
  obtain ⟨hfin, hann⟩ := hPa.finite_setOf_not_areCalmAt hM hT hl hq.tendsto hq.exists_lintegral_le
    (Z := fun _ _ => ()) fun x => by
      obtain ⟨A, B, w, N, hN, hA, hB, -, hBN, hAV⟩ := exists_solutions_of_isReglued hPC hC hS
        subset_rfl hSC hQ hSQ hF hQF hq.tendsto hz h0
      by_cases hx : x ∈ S
      · refine ⟨B, hB, _, inter_mem (mem_nhdsSet_iff_forall.1 hN x hx) (hnhds x), ?_⟩
        filter_upwards [hBN 0, hlate x] with n h1 h2 y hy
        exact (h1 y hy.1).imp_right fun h => h (h2 y hy.2)
      · obtain ⟨U, hU, V, hV, hUV⟩ := hoff hS hx
        refine ⟨A, hA, _, inter_mem hU (hnhds x), ?_⟩
        filter_upwards [(hAV V hV).1 0, hlate x] with n h1 h2 y hy
        exact (h1 y (disjoint_left.1 hUV hy.1)).imp_right fun h => h (h2 y hy.2)
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨x₁, hx₁⟩ := not_forall.1 hne
  set S₁ := {x | ¬AreCalmAt F' l (fun n => (z n).2) x}
  have hS' := hS.union hfin
  have hcalm {x : M} (hx : x ∉ S ∪ S₁) : AreCalmAt F' l (fun n => (z n).2) x :=
    not_not.1 fun h => hx (.inr h)
  have hSS₂ : S ⊆ (S ∪ S₁) \ C := fun x hx => ⟨.inl hx, disjoint_left.1 hSC hx⟩
  have hS₂ := hS'.subset (sdiff_subset (t := C))
  -- the solutions on `F`
  obtain ⟨A, B, w, N₀, hN₀, hA, hB, hAC, hBN, hAV⟩ := exists_solutions_of_isReglued hPC hC hS'
    subset_union_left hSC hQ hSQ hF hQF hq.tendsto hz h0
  have hB0 (x : M) (hx : x ∈ S ∪ S₁) : ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V,
      (P.problem fun _ _ => ()).equation ((z n).1, B n) y = 0 :=
    ⟨_, inter_mem (mem_nhdsSet_iff_forall.1 hN₀ x hx) (hnhds x), by
      filter_upwards [hBN 0, hlate x] with n h1 h2 y hy
      exact (h1 y hy.1).2 (h2 y hy.2)⟩
  have hBc {x : M} (hx : x ∈ interior N₀) :
      AreCalmAt F' l (fun n => (z n).2) x ↔ F.IsCalmAt l B x :=
    areCalmAt_iff hT (isOpen_interior.mem_nhds hx) ((hBN 0).mono fun n hn y hy =>
      (hn y (interior_subset hy)).1.energyDensity_eq)
  have hSN₀ := subset_interior_iff_mem_nhdsSet.2 hN₀
  obtain ⟨c, hc, V₀, hV₀, hcV⟩ := hPa.exists_nhdsSet_le_charge hM hl hB hS' hB0 (.inr hx₁)
    fun h => hx₁ ((hBc (hSN₀ (.inr hx₁))).2 h)
  obtain ⟨O, hO, hSO, hlost⟩ := hM.exists_forall_le_charge_sub hS' hB hc hV₀ hcV
  -- the bubbles can be filled in
  have hfill : (F.stretch (P.metric l₀)).CanBeFilled l (fun n => (P.metric l₀).components (A n))
      ((S ∪ S₁) \ C) := by
    refine (hPa.canBeFilled (Z := fun _ _ => ()) hPC hC hq.tendsto hl hB hS₂ disjoint_sdiff_left
      (fun x _ => hI x) (fun x hx => hB0 x hx.1) (fun x hx δ hδ =>
        exists_lintegral_sdiff_le_of_eq hT (hann x) (isOpen_interior.mem_nhds
          (hSN₀ hx.1)) (fun V' _ => (hBN 0).mono fun n hn y hy =>
            (hn y (interior_subset hy.1)).1.energyDensity_eq) hδ) fun x hx => ?_).of_gaugeTransform
      (w := w) (nhdsSet_mono sdiff_subset hN₀) fun V hV => ?_
    · filter_upwards [nhdsNE_le_cofinite x hS'.compl_mem_cofinite,
        mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (hSN₀ hx.1))] with y hy hyN
      exact (hBc hyN).1 (hcalm hy)
    · filter_upwards [(hAV V (nhdsSet_mono hSS₂ hV)).2] with n hn y hy
      refine ⟨(hn y hy).1, ?_⟩
      rw [F.gaugeTransform_components (P.metric l₀), ← (P.metric l₀).componentMap_apply,
        (hn y hy).2, (P.metric l₀).componentMap_apply]
  have hAx (x : M) : ∃ U ∈ 𝓝 x, ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ U \ V,
      (F' n).energyDensity (z n).2 y = F.energyDensity (A n) y := by
    obtain ⟨U, hU, V', hV', hUV⟩ := hoff (hS.subset (sdiff_subset (t := {x}))) fun h => h.2 rfl
    refine ⟨U, hU, fun V hV => ((hAV (V ∪ V') ?_).1 0).mono fun n hn y hy =>
      (hn y fun h => h.elim hy.2 (disjoint_left.1 hUV hy.1)).1.energyDensity_eq⟩
    refine mem_nhdsSet_iff_forall.2 fun y hy => ?_
    by_cases hyx : y = x
    · exact hyx ▸ mem_of_superset hV subset_union_left
    · exact mem_of_superset (mem_nhdsSet_iff_forall.1 hV' y ⟨hy, hyx⟩) subset_union_right
  have hCS : Cᶜ ∈ 𝓝ˢ S := hC.isOpen_compl.mem_nhdsSet.2 fun x hx => disjoint_left.1 hSC hx
  obtain ⟨O', hO', hSO', hF'⟩ := hP.exists_forall_hasIndices hN hM' hPC hC h.mem h₀ hS₂
    disjoint_sdiff_left (fun x _ => hI x) fun x hx => hI' x hx.2
  obtain ⟨N', hN', hSN', hNO', hB'⟩ := hPa.exists_isRelative (a := 1) (Z := fun _ _ => ())
    (z := fun n => ((z n).1, A n)) hPC hC h.mem hq.tendsto hl hA hS' (fun x hx => hCF x hx.2) hfill
    isCompact_empty (fun V hV r => ((hAV V (nhdsSet_mono hSS₂ hV)).1 r).mono fun n hn x hx _ =>
      (hn x hx).2)
    (MetricFrame.isSmallOn_of_forall (fun _ _ => .of_forall fun _ _ h => h.elim) one_pos)
    (hq.exists_lintegral_le.imp fun b hb V hV => by
      filter_upwards [hb, (hAV _ (isOpen_interior.mem_nhdsSet.2 (subset_union_left.trans
        (subset_interior_iff_mem_nhdsSet.2 hV)))).1 0] with n h1 h2
      rw [hT] at h1
      refine (lintegral_mono_set (t := {x | x ∉ interior V ∧ W.time x ≤ t n}) fun x hx =>
        ⟨fun h => hx.1 (interior_subset h), hx.2⟩).trans ((setLIntegral_congr_fun
          (isOpen_interior.measurableSet.compl.inter (measurableSet_le hτ.measurable
            measurable_const)) fun x hx => ((h2 x hx.1).1.endDensity_eq W.time).symm).trans_le
              ((lintegral_mono_set fun x hx => hx.2).trans h1)))
    (fun δ hδ => by
      obtain ⟨R, hR⟩ := hq.exists_lintegral_lt_le hδ
      refine ⟨max R 0, fun r => ?_⟩
      filter_upwards [hR r, (hAV _ hCS).1 0] with n h1 h2
      rw [hT] at h1
      exact (setLIntegral_congr_fun (hτ.measurable measurableSet_Ioo) fun x hx =>
        ((h2 x (not_not.2 (h.mem x ((le_max_right _ _).trans_lt hx.1)))).1.endDensity_eq
          W.time).symm).trans_le ((lintegral_mono_set (t := {x | R < W.time x ∧ W.time x < t n + r})
            fun x hx => ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩).trans h1))
    (fun x hx => by
      obtain ⟨U, hU, V, hV, hUV⟩ := hoff hS fun h => hx (.inl h)
      exact (areCalmAt_iff hT hU (((hAV V hV).1 0).mono fun n hn y hy =>
        (hn y (disjoint_left.1 hUV hy)).1.energyDensity_eq)).1 (hcalm hx))
    (fun x _ δ hδ => by
      obtain ⟨U, hU, hn⟩ := hAx x
      exact exists_lintegral_sdiff_le_of_eq hT (hann x) hU hn hδ)
    (hO.inter isOpen_interior) (subset_inter hSO hSN₀) hO' hSO'
  obtain ⟨B₀, hSB₀, hF''⟩ := hF' N' hNO' hN' hSN'
  obtain ⟨T'', F'', h', A', A'', g, v, D, D', hre, hA', hcalm', hD', h0', herr, hq', hD, hSD, hDO,
    hFD, hout, hA'', hin, hv⟩ := hB' (B₀ ∩ Cᶜ) (inter_mem hSB₀ (hC.isOpen_compl.mem_nhdsSet.2
      fun x hx => hx.2))
  have hind := hF'' T'' F'' h' (hre.mono inter_subset_left)
  have h'' : F''.IsRelative F C := h'.mono subset_union_left
  have hP' := hP.carry_of_isRelative h'' hC hPC h.mem
  -- the limit on the other bundle
  obtain ⟨u', B', hBf, he', hx', hnear⟩ :=
    hP'.isAdapted.exists_isNearUntil_of_isCalmAt hW hN hA' hD' h0' herr hq' hcalm'
  obtain rfl := eq_of_isNear hN h'' h.mem hD hout hq.tendsto (u := u) (fun δ hδ => by
    obtain ⟨R, hR⟩ := hq.exists_isNear hδ
    refine ⟨max R 1, ?_⟩
    filter_upwards [hR, hAC] with n h1 h2 k r hr hrt
    refine Eq.mp (congrArg (fun B => (N k).IsNear δ B (u k)) (funext fun y => PiLp.ext fun i =>
      congrArg (fun v : FormSpace => v i.succ) (h2 (h.mem _ ?_))))
        (h1 k r ((le_max_left _ _).trans hr) hrt)
    have h3 : 0 < ε k * r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
    exact h3.trans_eq (W.time_map k (p := (r, y)) h3).symm) hnear
  have h1 := (h.hasDimensionsFrom h'' (disjoint_compl_left.mono_left inter_subset_right) hre).le_add
    hN hP' hind (z := (l₀, B')) hl₀ hBf he' hx'
  -- the charges
  have hvol : T''.volume = T.volume := h''.isIdentification_frame.volume_eq
  obtain ⟨r, hr⟩ := (hD.image hτ).bddAbove
  have h2 : (ν : ℝ) / 4 ≤ q - F''.charge B' := by
    refine ge_of_tendsto (hq.tendsto_charge.sub hnear.tendsto_charge) ?_
    filter_upwards [hlost (v := fun n => (fun y => (w n y)⁻¹) * v n) hvol hA' hcalm' hD hSD
      (hDO.trans inter_subset_left) hA'' (hin.mono fun n hn x hx => (hn x hx).2) (fun V hV => by
        filter_upwards [hv V hV, (hAV V (nhdsSet_mono subset_union_left hV)).2] with n h3 h4 x hx
        obtain ⟨⟨h5, h6⟩, h7⟩ := h3 x hx
        obtain ⟨⟨h8, h9⟩, h10⟩ := h4 x ⟨interior_subset (hDO hx.1).2, hx.2⟩
        have h0 := norm_ne_zero_iff.1 (h9.trans_ne one_ne_zero)
        exact ⟨⟨isSmoothAt_mul (isSmoothAt_inv h8 h0) h5, by simp [h6, h9]⟩,
          h7.trans (gaugeTransform_inv_mul h8 h0 h5 h10).symm⟩),
      hq.tendsto.eventually_ge_atTop r, hout, hBN 0,
      (hAV D (nhdsSet_mono subset_union_left hSD)).1 0] with n h3 h4 h5 h6 h7
    have hX := W.isEndSystem.isCompact_le (t n)
    have hf := continuous_chargeDensity (hz n)
    have hf' := continuous_chargeDensity (hA' n)
    have hi {f : M → ℝ} (hf : Continuous f) : IntegrableOn f {x | W.time x ≤ t n} T.volume :=
      hf.continuousOn.integrableOn_compact hX
    have h8 : EqOn ((F' n).chargeDensity (z n).2) (F''.chargeDensity (A' n)) (interior D)ᶜ := by
      rw [← closure_compl]
      exact EqOn.closure (fun x hx => (h7 x hx).1.chargeDensity_eq.trans
        (hFD.chargeDensity_eq hD.isClosed (hA n) (hA' n) h5 hx).symm) hf hf'
    have h9 : ∫ x in {x | W.time x ≤ t n}, (F' n).chargeDensity (z n).2 x ∂(T' n).volume -
        ∫ x in {x | W.time x ≤ t n}, F''.chargeDensity (A' n) x ∂T''.volume =
          ∫ x in interior D, (F.chargeDensity (B n) x - F''.chargeDensity (A' n) x) ∂T.volume := by
      rw [hT, hvol, ← integral_sub (hi hf) (hi hf'),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hX.isClosed.measurableSet
          (s := interior D) (fun x hx => (hr (mem_image_of_mem _ (interior_subset hx))).trans h4)
            fun x hx => sub_eq_zero.2 (h8 hx.2)]
      exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx =>
        congrArg (· - F''.chargeDensity (A' n) x)
          (h6 x (interior_subset (hDO (interior_subset hx)).2)).1.chargeDensity_eq
    rw [← mul_sub, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact (by ring : (ν : ℝ) / 4 * Real.pi ^ 2 = Real.pi ^ 2 / 4 * ν).trans_le (h3.trans_eq h9.symm)
  rw [Int.cast_natCast] at h1
  linarith

/-- **Inner limits on orbifolds with closed strata.** -/
theorem Family.HasRegluedDimensions.hasInnerLimits (h : P.HasRegluedDimensions W C U m)
    (hM : HasIndexStep ν I M) (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hM' : IsSharp I M) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hCF : ∀ x ∈ C, F.HasOuterExtension x) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x ∉ C, HasSignChart 4 I x) : P.HasInnerLimits W U (ν + m) := by
  intro ι l z t l₀ u q c hl₀ hl hz h0 hq hc
  refine (h.areCalmAt_or_le (F' := fun _ => F) hM hP hN hM' hW hCF hI hI' finite_empty
    (empty_disjoint C) isOpen_empty subset_rfl (fun _ => .refl F C)
    (fun B _ => .of_forall fun _ => F.isReglued_self isOpen_empty B) hc hl₀ hl hz (fun r => ?_)
    ⟨hq.tendsto, hq.exists_lintegral_le, hq.exists_lintegral_lt_le, hq.exists_isNear,
      hq.tendsto_charge⟩).imp (fun hF => ?_) fun h => by exact_mod_cast h
  · filter_upwards [h0 r] with n hn x hx
    have h1 := (IsRelative.refl F C).norm_equation_eq h.isClosed h.isWithin (Z := fun _ _ => ())
      (z n).1 (f := 1) isOpen_univ (subset_univ C)
      (fun y _ => ⟨isSmooth_one.isSmoothAt y, norm_one⟩) (hz n) (hz n)
      (fun y _ => by rw [gaugeTransform_one]) (mem_univ x) (by simp [gaugeTransform_one])
    exact norm_eq_zero.1 (h1.trans (norm_eq_zero.2 (hn x hx)))
  · obtain ⟨u', B, hB⟩ := hP.isAdapted.exists_isLimitBefore_of_isCalmAt hW hN hl hz h0
      hq.toIsQuietUntil hF
    obtain ⟨rfl, -⟩ := hq.eq_of_isLimitBefore hN hB
    exact ⟨B, hB⟩

end FurtherProofs.Orbifold
