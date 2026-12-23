/-
Families of perturbations on a four-orbifold without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic

/-!
# Perturbations without finitely many points

A four-orbifold without finitely many points has further cylindrical ends in their places.  A family
of metrics and perturbations which does not change near these points is one for the orbifold without
the points, too.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isSharedCutoff`: cut-offs.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isConnection`: connections without
  the points are connections off a neighbourhood of the points.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isPulled`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isPulled_of_isOpen`: **the family
  without the points**.
-/

open scoped Manifold ContDiff Topology Matrix ENNReal
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (liftForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type*}
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K) {C : Set M}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
include p

/-- The points which are left out lie in `K`. -/
theorem mem_target {x : M} (hx : x ∉ K) : x ∈ j.target := by
  rw [p.target_eq]
  rintro ⟨i, rfl⟩
  exact hx (mem_of_mem_nhds (p.mem_nhds i))

theorem continuous : Continuous j := continuousOn_univ.1 (p.source_eq ▸ j.continuousOn)

theorem symm_apply_apply (y : M') : j.symm (j y) = y := j.left_inv (p.source_eq ▸ mem_univ y)

/-- Sets off `K`, seen from the other orbifold. -/
theorem image_symm_eq (hCK : Disjoint C K) : j.symm '' C = j ⁻¹' C :=
  Subset.antisymm (image_subset_iff.2 fun _ hx => (congrArg (· ∈ C)
    (j.right_inv (p.mem_target (disjoint_left.1 hCK hx)))).mpr hx)
      fun y hy => ⟨j y, hy, p.symm_apply_apply y⟩

/-- **The times of the ends** agree off `K`. -/
theorem max_time_eq {y : M'} (hy : j y ∉ K) : max 0 (W'.time y) = max 0 (W.time (j y)) := by
  by_cases h : 0 < W'.time y
  · obtain ⟨k | i, z, hz, rfl⟩ := W'.isEndSystem.exists_map_eq h
    · have hz' : 0 < ε k * z.1 := ((W'.endAt (.inl k)).mem_source_map z).1 hz
      refine congrArg (max 0) ((W'.isEndSystem.apply_map (.inl k) z hz).trans ?_)
      refine (W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 hz')).symm.trans ?_
      exact congrArg W.time (p.apply_inl k z hz').symm
    · refine (hy (p.apply_inr_mem i z ?_)).elim
      exact (one_mul z.1).subst (((W'.endAt (.inr i)).mem_source_map z).1 hz)
  · suffices h1 : ¬0 < W.time (j y) by rw [max_eq_left (not_lt.1 h), max_eq_left (not_lt.1 h1)]
    intro h1
    obtain ⟨k, z, hz, h2⟩ := W.isEndSystem.exists_map_eq h1
    have hz' : 0 < ε k * z.1 := ((W.endAt k).mem_source_map z).1 hz
    have h3 : (W'.endAt (.inl k)).map z = y :=
      j.injOn (p.source_eq ▸ mem_univ _) (p.source_eq ▸ mem_univ _) ((p.apply_inl k z hz').trans h2)
    refine h ?_
    rw [← h3]
    exact hz'.trans_eq (W'.isEndSystem.apply_map (.inl k) z
      (((W'.endAt (.inl k)).mem_source_map z).2 hz')).symm

variable [I.Boundaryless]

/-- **Smooth families of metrics** which do not change near `K`, without the points. -/
theorem exists_isSmoothFamily {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hC : IsClosed C) (hCK : Disjoint C K) (h1 : ∀ l, ∀ x ∉ C, (G l).toFun x = 1) :
    ∃ G' : Λ → T'.Stretch, MetricFrame.IsSmoothFamily G' ∧
      ∀ l y, (G' l).toFun y = (G l).toFun (j y) := by
  have key (k : T'.cover.Index) (i m : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × Cover I M' => (T'.cover.turn k z.2 * (G z.1).toFun (j (proj z.2)) *
        (T'.cover.turn k z.2)ᵀ) i m) (univ ×ˢ T'.cover.source k) :=
    fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    by_cases hy : j (proj z.2) ∈ K
    · have h2 : ∀ᶠ y : Cover I M' in 𝓝 z.2, j (proj y) ∉ C :=
        ((hC.preimage (p.continuous.comp continuous_proj)).isOpen_compl).mem_nhds
          fun h => disjoint_left.1 hCK h hy
      refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i m)).congr_of_eventuallyEq ?_
      filter_upwards [h2.prod_inr_nhds z.1] with w hw
      rw [h1 _ _ hw, mul_one, InstantonKnot.MetricFrame.turn_mul_transpose]
    · exact p.isIdentification.toIsIdentification.symm.contMDiffAt_turned hG
        ⟨p.source_eq.ge (mem_univ _), hy⟩ hz.2 i m
  exact ⟨fun l => ⟨fun y => (G l).toFun (j y), fun y => (G l).det_pos _, fun k i m =>
    (key k i m).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy =>
      ⟨mem_univ l, hy⟩⟩, key, fun l y => rfl⟩

variable [T2Space M]

/-- **A cut-off on both orbifolds** which is one on a closed set off `K`. -/
theorem exists_isSharedCutoff (hC : IsClosed C) (hCK : Disjoint C K) : ∃ δ χ χ',
    T'.IsSharedCutoff T (j.trans (.ofSet Kᶜ p.isClosed.isOpen_compl)) δ χ χ' ∧
      ∀ x ∈ C, χ' =ᶠ[𝓝 x] 1 := by
  have h0 : T.IsIdentification T ((OpenPartialHomeomorph.refl M).restr Kᶜ) :=
    (F.toMetricBundle.isIdentification_ofSet p.isClosed.isOpen_compl).toIsIdentification
      |>.of_eqOnSource ⟨by simp [p.isClosed.isOpen_compl.interior_eq], fun _ _ => rfl⟩
  obtain ⟨δ, χ, χ', h, h1⟩ := h0.exists_isSharedCutoff_of_isCompact rfl rfl p.isCompact hC
    fun x hx hxC => disjoint_left.1 hCK hxC hx
  have hs : tsupport χ' ⊆ Kᶜ := h.tsupport_subset'.trans fun x hx =>
    (p.isClosed.isOpen_compl.interior_eq.subset hx.2 :)
  have h2 : IsClosed (j.symm '' tsupport χ') := by
    rw [p.image_symm_eq (disjoint_left.2 hs)]
    exact (isClosed_tsupport χ').preimage p.continuous
  obtain ⟨χ, hχ⟩ := p.isIdentification.toIsIdentification.symm.exists_isSharedCutoff_of_isClosed
    h.contMDiff' (fun x hx => ⟨hs hx, p.mem_target (hs hx)⟩) h2 h.abs_le h.nonneg
      h.sum_sq_frameDeriv_le
  exact ⟨δ, χ, χ', hχ.symm, h1⟩

/-- **Connections without the points** agree on a closed set off `K` with connections. -/
theorem exists_isConnection (hC : IsClosed C) (hCK : Disjoint C K) {A' : M' → FormSpace}
    (hA' : F'.IsConnection A') : ∃ A, F.IsConnection A ∧ ∀ y, j y ∈ C → A' y = A (j y) := by
  obtain ⟨δ, χ, χ', hχ, h1⟩ := p.exists_isSharedCutoff hC hCK
  refine ⟨fun x => χ' x • A' (j.symm x),
    ⟨hχ.symm.isSmooth_smul_comp p.isIdentification.symm.forms hA'.1, fun x i => ?_⟩, fun y hy => ?_⟩
  · show (χ' x • A' (j.symm x) i).re = 0
    rw [Quaternion.re_smul, hA'.2, smul_zero]
  · beta_reduce
    rw [(h1 _ hy).eq_of_nhds, p.symm_apply_apply, Pi.one_apply, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] {P : Perturbation F}

private theorem exists_perturbation_aux (hC : IsClosed C) (hCK : Disjoint C K)
    (hP : P.IsWithin C) : ∃ P' : Perturbation F', P'.support = j ⁻¹' P.support ∧
      (∀ f, P'.majorant.toFun f =
        (j ⁻¹' C).indicator fun y => P.majorant.toFun (C.indicator (f ∘ j.symm)) (j y)) ∧
      ∀ A A', F.IsConnection A → F'.IsConnection A' → (∀ y, j y ∈ C → A' y = A (j y)) →
        ∀ y, P'.toFun A' y = P.toFun A (j y) := by
  obtain ⟨δ, χ, χ', hχ, h1⟩ := p.exists_isSharedCutoff hC hCK
  obtain ⟨P', -, h3, h4⟩ := hχ.symm.exists_perturbation h1 p.isIdentification.symm
    (fun f g => hP.eqOn) hC hP.support_subset
  have h5 (A' : M' → FormSpace) (y : M') : P'.toFun A' y =
      (j ⁻¹' Kᶜ).indicator (fun y => P.toFun (fun x => χ' x • A' (j.symm x)) (j y)) y := by
    rw [h4, show (j.trans (.ofSet Kᶜ p.isClosed.isOpen_compl)).symm.target = j ⁻¹' Kᶜ from
      (congrArg (· ∩ j ⁻¹' Kᶜ) p.source_eq).trans (univ_inter _)]
    rfl
  refine ⟨{ P' with
    support := j ⁻¹' P.support
    eq_zero := fun {A y} hy => ?_ }, rfl, fun f => ?_, fun A A' hA hA' hAA' y => ?_⟩
  · rw [h5]
    exact indicator_apply_eq_zero.2 fun _ => P.eq_zero hy
  · refine (h3 f).trans ?_
    rw [← p.image_symm_eq hCK]
    rfl
  · refine (h5 _ y).trans ?_
    by_cases hy : j y ∈ K
    · rw [indicator_of_notMem (not_not.2 hy),
        P.eq_zero fun h => disjoint_left.1 hCK (hP.support_subset h) hy]
    · rw [indicator_of_mem hy]
      refine congrFun (hP.toFun_eq ?_ hA fun x hx => ?_) (j y)
      · refine ⟨hχ.symm.isSmooth_smul_comp p.isIdentification.symm.forms hA'.1, fun x i => ?_⟩
        show (χ' x • A' (j.symm x) i).re = 0
        rw [Quaternion.re_smul, hA'.2, smul_zero]
      · have hx' : j (j.symm x) = x := j.right_inv (p.mem_target (disjoint_left.1 hCK hx))
        beta_reduce
        rw [(h1 x hx).eq_of_nhds, Pi.one_apply, one_smul, hAA' _ (hx'.symm ▸ hx), hx']

/-- **Perturbations** which lie in a closed set off `K`, without the points. -/
theorem exists_perturbation (hC : IsClosed C) (hCK : Disjoint C K) (hP : P.IsWithin C) :
    ∃ P' : Perturbation F', P'.support = j ⁻¹' P.support ∧ (∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) ∧
      (P.HasCompactDomain → P'.HasCompactDomain) ∧
      (∀ r, P.IsLocalOver (fun x => max r (W.time x)) →
        P'.IsLocalOver fun y => max (max r 0) (W'.time y)) ∧
      ∀ A A', F.IsConnection A → F'.IsConnection A' → (∀ y, j y ∈ C → A' y = A (j y)) →
        ∀ y, P'.toFun A' y = P.toFun A (j y) := by
  obtain ⟨P', h1, h2, h3⟩ := p.exists_perturbation_aux hC hCK hP
  have hC' {x : M} (hx : x ∈ C) : x ∈ j.target := p.mem_target (disjoint_left.1 hCK hx)
  have h4 {f g : M' → ℝ≥0∞} {x : M} (h : x ∈ C → f (j.symm x) = g (j.symm x)) :
      C.indicator (f ∘ j.symm) x = C.indicator (g ∘ j.symm) x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact h hx
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  refine ⟨P', h1, fun S hS => ⟨h1.trans_subset ((preimage_mono hP.support_subset).trans hS),
    fun {f g} hfg y _ => ?_⟩, fun h => ?_, fun r h f g y hfg => ?_, h3⟩
  · rw [h2, h2, show C.indicator (f ∘ j.symm) = C.indicator (g ∘ j.symm) from funext fun x =>
      h4 fun hx => hfg (hS ((congrArg (· ∈ C) (j.right_inv (hC' hx))).mpr hx))]
  · obtain ⟨L, hL, h5⟩ := h
    refine ⟨j.symm '' (L ∩ C), (hL.inter_right hC).image_of_continuousOn
      (j.continuousOn_symm.mono fun x hx => hC' hx.2), fun f g hfg => ?_⟩
    rw [h2, h2, h5 _ _ fun x hx => h4 fun hx' => hfg (mem_image_of_mem _ ⟨hx, hx'⟩)]
  · rw [h2, h2]
    by_cases hy : y ∈ j ⁻¹' C
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      refine h _ _ _ fun x hx => h4 fun hx' => hfg _ ?_
      have h5 : j (j.symm x) = x := j.right_inv (hC' hx')
      have h6 := p.max_time_eq (y := j.symm x) (h5.symm ▸ disjoint_left.1 hCK hx')
      rw [h5] at h6
      beta_reduce at hx ⊢
      rw [max_assoc, max_assoc, h6, p.max_time_eq (disjoint_left.1 hCK hy), max_left_comm, hx,
        max_left_comm]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]

/-- **Families of perturbations without the points.** -/
theorem exists_isPulled (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) {P : Family F Λ}
    (hC : IsClosed C) (hCK : Disjoint C K) (hP : P.IsWithin C) (hPK : Disjoint P.core K) :
    ∃ P' : Family F' Λ, p.IsPulled P' P ∧ (∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) ∧
      (P.IsCylindrical W → P'.IsCylindrical W') := by
  obtain ⟨G, hG, h1⟩ := p.exists_isSmoothFamily P.isSmoothFamily_metric P.isCompact_core.isClosed
    hPK fun l x hx => P.metric_eq_one l hx
  obtain ⟨Q, -, hQw, -, hQl, hQ⟩ := p.exists_perturbation hC hCK hP.fixedTerm
  choose R hRs hRw hRc hRl hR using fun m => p.exists_perturbation hC hCK (hP.localTerm m)
  let P' : Family F' Λ :=
    { metric := G
      isSmoothFamily_metric := hG
      core := j ⁻¹' P.core
      isCompact_core := p.image_symm_eq hPK ▸ P.isCompact_core.image_of_continuousOn
        (j.continuousOn_symm.mono fun x hx => p.mem_target (disjoint_left.1 hPK hx))
      metric_eq_one := fun l y hy => (h1 l y).trans (P.metric_eq_one l hy)
      fixedTerm := Q
      Index := P.Index
      localTerm := R
      hasCompactDomain := fun m => hRc m (P.hasCompactDomain m)
      support_subset := fun m => (hRs m).trans_subset (preimage_mono (P.support_subset m))
      coefficient := P.coefficient
      contDiff_coefficient := P.contDiff_coefficient }
  refine ⟨P', ⟨fun l x hx => P.metric_eq_one l fun h => disjoint_left.1 hPK h hx, h1,
    fun l A x hx => hP.term_eq_zero (fun h => disjoint_left.1 hCK h hx) l A,
    fun l A A' hA hA' hAA' y => ?_⟩, fun S hS => ⟨hQw S hS, fun m => hRw m S hS⟩,
    fun h => ⟨fun l y => (h1 l y).symm ▸ h.isStraight l (j y), ?_, ?_⟩⟩
  · have h2 (y) (hy : j y ∈ C) := hAA' y (disjoint_left.1 hCK hy)
    exact congrArg₂ (· + ·) (hQ A A' hA hA' h2 y)
      (Finset.sum_congr rfl fun m _ => congrArg _ (hR m A A' hA hA' h2 y))
  · obtain ⟨r, hr⟩ := h.isAdapted
    refine ⟨max r 1, Sum.rec (fun k A' hA' t y ht => ?_) fun i A' hA' t y ht => ?_⟩
    · have h2 : IsClosed (C ∪ {x | 1 ≤ W.time x}) :=
        hC.union (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
      have h3 : Disjoint (C ∪ {x | 1 ≤ W.time x}) K := hCK.union_left (disjoint_left.2
        fun x hx hxK => (zero_lt_one.trans_le hx).not_ge (p.time_nonpos hxK))
      obtain ⟨A, hA, hAA'⟩ := p.exists_isConnection h2 h3 hA'
      have ht' : 1 < ε k * t := (le_max_right r 1).trans_lt ht
      have h4 (z : (N k).Slice) : j ((W'.endAt (.inl k)).map (t, z)) = (W.endAt k).map (t, z) :=
        p.apply_inl k (t, z) (zero_lt_one.trans ht')
      have h5 : (W.toEnd k).slice A t = (W'.toEnd (.inl k)).slice A' t := funext fun z => by
        refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
        refine (congrArg A (h4 z).symm).trans (hAA' _ (.inr ?_)).symm
        exact ht'.le.trans_eq ((congrArg W.time (h4 z)).trans (W.isEndSystem.apply_map k (t, z)
          (((W.endAt k).mem_source_map _).2 (zero_lt_one.trans ht')))).symm
      refine (hQ A A' hA hA' (fun y hy => hAA' y (.inl hy)) _).trans ?_
      refine (congrArg (P.fixedTerm.toFun A) (h4 y)).trans ?_
      exact (hr k A hA t y ((le_max_left r 1).trans_lt ht)).trans
        (congrArg (fun a => liftForm ((N k).term.toFun a y)) h5)
    · obtain ⟨A, hA, hAA'⟩ := p.exists_isConnection hC hCK hA'
      have h2 : j ((W'.endAt (.inr i)).map (t, y)) ∈ K := p.apply_inr_mem i (t, y) <| by
        have h3 : max r 1 < 1 * t := ht
        linarith [le_max_right r 1]
      refine (hQ A A' hA hA' hAA' _).trans ((P.fixedTerm.eq_zero fun h =>
        disjoint_left.1 hCK (hP.fixedTerm.support_subset h) h2).trans ?_)
      exact (PiLp.ext (Fin.cases rfl fun _ => rfl) : (0 : FormSpace) = liftForm 0).trans
        (congrArg liftForm (h0 i _ y).symm)
  · obtain ⟨r, h2, h3⟩ := h.exists_isLocalOver
    exact ⟨max r 0, hQl r h2, fun m => hRl m r (h3 m)⟩

/-- **Families without the points**, if their metrics do not change near the points. -/
theorem exists_isPulled_of_isOpen (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) {P : Family F Λ}
    (hC : IsClosed C) (hCK : Disjoint C K) (hP : P.IsWithin C) {V : Set M} (hV : IsOpen V)
    (hKV : K ⊆ V) (hPV : ∀ l, ∀ x ∈ V, (P.metric l).toFun x = 1) :
    ∃ P' : Family F' Λ, p.IsPulled P' P ∧ (∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) ∧
      (P.IsCylindrical W → P'.IsCylindrical W') := by
  let P₁ : Family F Λ := { P with
    core := P.core \ (V \ C)
    isCompact_core := P.isCompact_core.diff (hV.sdiff hC)
    metric_eq_one := fun l x hx => by
      by_cases h : x ∈ P.core
      · exact hPV l x (not_not.1 fun h' => hx ⟨h, fun h1 => h' h1.1⟩)
      · exact P.metric_eq_one l h
    support_subset := fun m x hx =>
      ⟨P.support_subset m hx, fun h => h.2 ((hP.localTerm m).support_subset hx)⟩ }
  obtain ⟨P', h1, h2, h3⟩ := p.exists_isPulled h0 (P := P₁) hC hCK ⟨hP.fixedTerm, hP.localTerm⟩
    (disjoint_left.2 fun x hx hxK => hx.2 ⟨hKV hxK, fun h => disjoint_left.1 hCK h hxK⟩)
  exact ⟨P', ⟨h1.metric_eq_one, h1.metric_eq, h1.term_eq_zero, h1.term_eq⟩, h2, fun h =>
    h3 ⟨h.isStraight, h.isAdapted, h.exists_isLocalOver⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
