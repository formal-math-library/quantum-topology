/-
Anchored functions whose spines are apart from given ones near the ends of the anchor.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Isotopies
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.Turn

/-!
# Spines apart near the anchor

The field of an anchored function is changed near the ends of the anchor so that near these ends its
spines do not meet those of finitely many anchored functions.

## Main results

* `FurtherProofs.FloerNaturality.isAnchored_neg`: anchored functions upside down;
* `FurtherProofs.FloerNaturality.exists_isolated`: spines apart near the ends of the anchor.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f g : M → ℝ} {X Z : M → E3} {E : Set M} {w m m' : M} {φ : ℝ → M → M}

/-- An anchor upside down. -/
theorem isAnchor_neg (hE : IsAnchor g Z E w m m') :
    IsAnchor (fun x => -g x) (fun x => -Z x) E w m' m where
  isClosed := hE.isClosed
  apply_eq := by rw [hE.apply_eq, neg_zero]
  isLinearZero_bot := hE.isLinearZero_top.neg
  isLinearZero_top := hE.isLinearZero_bot.neg
  eq_insert {Y ψ} hψ hY hYZ := by
    obtain ⟨h1, h2, h3⟩ := hE.eq_insert hψ.reverse hY.neg_section fun x hx => by
      filter_upwards [hYZ x hx] with y hy
      rw [hy, neg_neg]
    refine ⟨?_, by simpa [comp_def] using h3.comp tendsto_neg_atBot_atTop,
      by simpa [comp_def] using h2.comp tendsto_neg_atTop_atBot⟩
    rw [h1, insert_comm, ← (Equiv.neg ℝ).surjective.range_comp fun t => ψ t w]
    rfl

/-- An anchored function upside down. -/
theorem isAnchored_neg (h : IsAnchored g Z E f X) :
    IsAnchored (fun x => -g x) (fun x => -Z x) E (fun x => -f x) fun x => -X x where
  ordered := ⟨h.ordered.morse.neg, h.ordered.splitting.pseudoGradient.opposite,
    h.ordered.splitting.cut.opposite, fun p hp => by
      have hp' := isCriticalPoint_neg_iff.1 hp
      have hP := h.ordered.splitting.pseudoGradient
      obtain ⟨i, hi⟩ := h.isLinearZero p hp'
      have h0 := h.ordered.splitting.cut.ne_zero_of_field_eq_zero (hP.eq_zero p hp')
      have h1 := (h.ordered.splitting.neg_iff p hp').trans (isLowCritical_iff h.ordered.morse hP hi)
      rw [isLowCritical_iff h.ordered.morse.neg hP.opposite hi.neg, neg_lt_zero]
      have h3 : i ≤ 3 := hi.1
      refine ⟨fun h2 => ?_, fun h2 => lt_of_le_of_ne (not_lt.1 fun h4 => ?_) h0.symm⟩
      · have := h1.not.1 h2.not_gt
        omega
      · have := h1.1 h4
        omega⟩
  isLinearZero p hp := by
    obtain ⟨i, hi⟩ := h.isLinearZero p (isCriticalPoint_neg_iff.1 hp)
    exact ⟨_, hi.neg⟩
  eq x hx := by
    obtain ⟨h1, h2⟩ := h.eq x hx
    exact ⟨h1.mono fun y hy => congrArg (-·) hy, h2.mono fun y hy => congrArg (-·) hy⟩

/-- The spines meet the anchor at its ends. -/
theorem eq_or_eq_of_mem_spines (hE : IsAnchor g Z E w m m') (h : IsAnchored g Z E f X)
    (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ spines φ f) (hxE : x ∈ E) : x = m ∨ x = m' := by
  have hEq := (hE.eq_insert hφ h.ordered.splitting.pseudoGradient.contMDiff_field fun x hx =>
    (h.eq x hx).2).1
  rw [hEq] at hxE
  refine hxE.imp_right fun h' => h'.resolve_right fun ⟨t, ht⟩ => hx ⟨-t, ?_⟩
  have hwE : w ∈ E := hEq ▸ .inr (.inr ⟨0, hφ.map_zero w⟩)
  rw [← ht, hφ.neg_apply, (h.eq w hwE).1.eq_of_nhds, hE.apply_eq]

variable [T2Space M]

/-- Flows of the same field are the same. -/
theorem flow_unique {ψ : ℝ → M → M} (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ X)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) : φ = ψ :=
  funext fun t => funext fun _ => hψ.eq_of_forall_eq hφ hX (fun _ => rfl) t

variable [CompactSpace M]

/-- The minimum of the anchor is a linear zero below the level. -/
theorem isLinearZero_and_neg_bot (hE : IsAnchor g Z E w m m') (h : IsAnchored g Z E f X) :
    m ∈ E ∧ IsLinearZero X m 0 ∧ f m < 0 := by
  have hP := h.ordered.splitting.pseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hP.contMDiff_field
  have hmE : m ∈ E :=
    (hE.eq_insert hφ hP.contMDiff_field fun x hx => (h.eq x hx).2).1 ▸ mem_insert m _
  have hXm : IsLinearZero X m 0 := hE.isLinearZero_bot.congr (h.eq m hmE).2
  exact ⟨hmE, hXm, (h.ordered.splitting.neg_iff m
    (isCriticalPoint_of_field_eq_zero hP hXm.field_eq_zero)).2
      ((isLowCritical_iff h.ordered.morse hP hXm).2 zero_le_one)⟩

/-- **Spines apart near the minimum of the anchor.** -/
theorem exists_isolated_bot (hE : IsAnchor g Z E w m m') {D : Set ((M → ℝ) × (M → E3))}
    (hD : D.Finite) (hDa : ∀ q ∈ D, IsAnchored g Z E q.1 q.2) (h : IsAnchored g Z E f X) :
    ∃ X', IsAnchored g Z E f X' ∧ (∀ x, 0 ≤ f x → X' x = X x) ∧ ∀ φ, IsFlowOf φ X' →
      ∀ᶠ x in 𝓝 m, x ∈ spines φ f → x ≠ m → ∀ q ∈ D, ∀ ψ, IsFlowOf ψ q.2 → x ∉ spines ψ q.1 := by
  have hf := h.ordered.morse
  have hP := h.ordered.splitting.pseudoGradient
  have hfld : ∀ q ∈ insert (f, X) D, IsAnchored g Z E q.1 q.2 := fun q hq => by
    obtain rfl | hq := hq
    exacts [h, hDa q hq]
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨hmE, -, hfm⟩ := isLinearZero_and_neg_bot hE h
  -- a chart in which all fields are linear
  have hU : IsOpen (⋂ q ∈ insert (f, X) D, {x | q.2 =ᶠ[𝓝 x] Z}) :=
    (hD.insert _).isOpen_biInter fun q _ => isOpen_setOfPred_eventually_nhds
  set U : Set M := ⋂ q ∈ insert (f, X) D, {x | q.2 =ᶠ[𝓝 x] Z}
  obtain ⟨e₀, he₀⟩ := hE.isLinearZero_bot.exists_chart
  set e := e₀.restr U
  have he : ∀ q ∈ insert (f, X) D, IsLinearChart q.2 m 0 e := fun q hq =>
    he₀.congr hU (mem_iInter₂.2 fun q hq => ((hfld q hq).eq m hmE).2) fun x hx =>
      Filter.EventuallyEq.eq_of_nhds (mem_iInter₂.1 hx q hq)
  have hX : IsLinearChart X m 0 e := he _ (mem_insert _ _)
  have h0 : e.symm 0 = m := by rw [← hX.map_center, e.left_inv hX.mem_source]
  have h0t : (0 : E3) ∈ e.target := hX.map_center ▸ e.map_source hX.mem_source
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (inter_mem (e.open_target.mem_nhds h0t)
    ((hf.1.continuous.continuousAt.comp (e.continuousAt_symm h0t)).preimage_mem_nhds
      (Iio_mem_nhds (by simpa [h0] using hfm))))
  have hrt : coordBox r ⊆ e.target := fun y hy => (hr hy).1
  -- the rays
  have hray : ∀ q ∈ insert (f, X) D, ∃ R : Set E3, R.Finite ∧
      (∀ u ∈ R, (u ≠ 0 ∧ u ∈ coordBox (r / 4)) ∧ ∀ c ∈ Ioc (0 : ℝ) 2, e.symm (c • u) ∉ E) ∧
      ∀ ψ, IsFlowOf ψ q.2 → ∀ y ∈ coordBox r, y ≠ 0 → e.symm y ∈ spines ψ q.1 →
        ∃ u ∈ R, ∃ c > (0 : ℝ), y = c • u := fun q hq => by
    have hq' := hfld q hq
    have hqX := hq'.ordered.splitting.pseudoGradient.contMDiff_field
    obtain ⟨ψ, hψ⟩ := exists_isFlowOf hqX
    obtain ⟨F, hF, hFx⟩ := exists_finite_orbits hq'.ordered hq'.isLinearZero hψ
    obtain ⟨R, hR, hR0, hRx⟩ := exists_finite_rays (he q hq) hqX hψ hrt hF hFx fun x hx t =>
      flow_mem_spines hψ hx t
    refine ⟨R, hR, fun u hu => ⟨⟨(hR0 u hu).1, (hR0 u hu).2.1⟩, fun c hc hcE => ?_⟩,
      fun ψ' hψ' => ?_⟩
    · have hcu : c • u ∈ coordBox r := smul_mem_coordBox (hR0 u hu).2.1 (by
        rw [abs_of_pos hc.1]
        nlinarith [hc.2])
      have h1 := ((he q hq).eq_zero_iff (e.map_target (hrt hcu))).1 (by
        rw [(hq'.eq _ hcE).2.eq_of_nhds]
        rcases eq_or_eq_of_mem_spines hE hq' hψ ((hR0 u hu).2.2 c hc) hcE with h | h <;> rw [h]
        exacts [hE.isLinearZero_bot.field_eq_zero, hE.isLinearZero_top.field_eq_zero])
      refine smul_ne_zero hc.1.ne' (hR0 u hu).1 ?_
      rw [← e.right_inv (hrt hcu), h1, (he q hq).map_center]
    · obtain rfl := flow_unique hψ hψ' hqX
      exact hRx
  choose! R hR hR0 hRx using hray
  obtain ⟨X', K, hX', hK, hKr, hKE, hKc, hKX, hsp⟩ := exists_turned hf.1 hP hφ hX hr0 hrt
    (fun y hy => (hr hy).2) ((hD.insert _).biUnion hR) (fun u hu => by
      obtain ⟨q, hq, hu⟩ := mem_iUnion₂.1 hu
      exact (hR0 q hq u hu).1) (fun y hy hy0 hys => by
      obtain ⟨u, hu, c, -, hc⟩ := hRx _ (mem_insert _ _) φ hφ y hy hy0 hys
      exact ⟨u, mem_biUnion (mem_insert _ _) hu, c, hc⟩) hE.isClosed hmE fun u hu => by
      obtain ⟨q, hq, hu⟩ := mem_iUnion₂.1 hu
      exact (hR0 q hq u hu).2
  have hKf : ∀ x ∈ K, f x < 0 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hKr hx
    exact (hr hy).2
  have hnear : ∀ x ∉ K, X' =ᶠ[𝓝 x] X := fun x hx => by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hKX y hy
  refine ⟨X', ⟨⟨hf, hX', ⟨h.ordered.splitting.cut.contMDiff, fun x hx => ?_⟩,
    h.ordered.splitting.neg_iff⟩, fun p hp => ?_, fun x hx => ⟨(h.eq x hx).1,
    (hnear x fun h' => disjoint_left.1 hKE h' hx).trans (h.eq x hx).2⟩⟩,
    fun x hx => hKX x fun h' => (hKf x h').not_ge hx, fun ψ hψ => ?_⟩
  · rw [hKX x fun h' => (hKf x h').ne hx]
    exact h.ordered.splitting.cut.pos x hx
  · obtain ⟨i, hi⟩ := h.isLinearZero p hp
    exact ⟨i, hi.congr (hnear p fun h' => hKc p h' hp)⟩
  · have h1 : Tendsto e (𝓝 m) (𝓝 0) := hX.map_center ▸ e.continuousAt hX.mem_source
    filter_upwards [h1.eventually (hsp ψ hψ), e.open_source.mem_nhds hX.mem_source,
      h1.eventually (coordBox_mem_nhds hr0)] with x hx1 hxe hxr hxs hxm q hq ψ' hψ' hxq
    rw [e.left_inv hxe] at hx1
    obtain ⟨u, hu, c, hc, hxc⟩ := hRx q (.inr hq) ψ' hψ' (e x) hxr
      (fun h2 => hxm (by rw [← e.left_inv hxe, h2, h0])) (by rwa [e.left_inv hxe])
    exact hx1 hxs u (mem_biUnion (.inr hq) hu) c hc hxc

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace M]
  [ChartedSpace E3 M] in
/-- The spines upside down. -/
theorem mem_spines_neg_iff {x : M} :
    x ∈ spines (fun t => φ (-t)) (fun x => -f x) ↔ x ∈ spines φ f := by
  refine not_congr ⟨fun ⟨t, ht⟩ => ⟨-t, neg_eq_zero.1 ht⟩, fun ⟨t, ht⟩ => ⟨-t, ?_⟩⟩
  simpa using ht

/-- **Spines apart near the ends of the anchor.** -/
theorem exists_isolated (hE : IsAnchor g Z E w m m') {D : Set ((M → ℝ) × (M → E3))}
    (hD : D.Finite) (hDa : ∀ q ∈ D, IsAnchored g Z E q.1 q.2) (h : IsAnchored g Z E f X) :
    ∃ X', IsAnchored g Z E f X' ∧ ∀ φ, IsFlowOf φ X' → ∀ a, a = m ∨ a = m' → ∀ᶠ x in 𝓝 a,
      x ∈ spines φ f → x ≠ a → ∀ q ∈ D, ∀ ψ, IsFlowOf ψ q.2 → x ∉ spines ψ q.1 := by
  obtain ⟨X₁, h₁, -, hs₁⟩ := exists_isolated_bot hE hD hDa h
  obtain ⟨Y, hY, hYX, hsY⟩ := exists_isolated_bot (isAnchor_neg hE)
    (hD.image fun q => (fun x => -q.1 x, fun x => -q.2 x))
    (by rintro _ ⟨q, hq, rfl⟩; exact isAnchored_neg (hDa q hq)) (isAnchored_neg h₁)
  refine ⟨fun x => -Y x, by simpa using isAnchored_neg hY, fun φ hφ a ha => ?_⟩
  rcases ha with rfl | rfl
  · have hfc := h.ordered.morse.1.continuous
    have hX₁ := h₁.ordered.splitting.pseudoGradient.contMDiff_field
    obtain ⟨φ₁, hφ₁⟩ := exists_isFlowOf hX₁
    filter_upwards [hs₁ φ₁ hφ₁, hfc.continuousAt.eventually
      (Iio_mem_nhds (isLinearZero_and_neg_bot hE h).2.2)] with x hx hfx hxs
    have hlow : ∀ t, f (φ t x) < 0 := fun t => by
      by_contra! ht
      exact hxs (mem_range_of_exists_le_of_exists_ge (f := fun t => f (φ t x)) (hfc.comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
        ⟨0, by rw [hφ.map_zero]; exact hfx.le⟩ ⟨t, ht⟩)
    refine hx fun ⟨t, ht⟩ => hxs ⟨t, ?_⟩
    rwa [← hφ.eq_of_forall_eq hφ₁ hX₁ fun t => ?_]
    rw [hYX _ (neg_nonneg.2 (hlow t).le), neg_neg]
  · filter_upwards [hsY (fun t => φ (-t)) (by simpa using hφ.reverse)] with
      x hx hxs hxa q hq ψ hψ hxq
    exact hx (mem_spines_neg_iff.2 hxs) hxa _ (mem_image_of_mem _ hq) _ hψ.reverse
      (mem_spines_neg_iff.2 hxq)

end FurtherProofs.FloerNaturality

end
