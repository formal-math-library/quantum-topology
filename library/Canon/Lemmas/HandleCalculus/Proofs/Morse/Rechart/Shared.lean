/-
Fields shared by the nearby members of a family in which given charts stay strict.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Strict

/-!
# Fields linear in strict charts

A pseudo-gradient linear in strict charts at the critical points stays one for nearby members of
a family with the same critical points, if these increase along it outside a compact set.  Strict
charts at all critical points of a tame Morse function carry a generic standard pseudo-gradient
which is linear in them.

## Main results

* `HandleCalculus.Rechart.eventually_isPseudoGradient_of_isStrictChart`: stability;
* `HandleCalculus.Rechart.exists_generic_linear`: a generic field linear in given strict charts.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : M → ℝ} {V W Y : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Fields which near the centre are linear in a strict chart have a common strict chart. -/
theorem exists_common_isStrictChart (he : IsStrictChart g Y p i e)
    (hV : ∀ᶠ x in 𝓝 p, differential (𝓡 n) (𝓡 n) e x (V x) = linField i (e x))
    (hW : ∀ᶠ x in 𝓝 p, differential (𝓡 n) (𝓡 n) e x (W x) = linField i (e x)) :
    ∃ e', IsStrictChart g V p i e' ∧ IsStrictChart g W p i e' := by
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hV.and hW)
  have hsrc : p ∈ (e.restr U).source := by
    rw [e.restr_source' U hUo]; exact ⟨he.mem_source, hpU⟩
  refine ⟨e.restr U, ⟨⟨restr_mem_maximalAtlas _ he.mem_atlas hUo, hsrc, he.map_center,
    fun x hx l => ?_⟩, he.le, he.pos⟩, ⟨⟨restr_mem_maximalAtlas _ he.mem_atlas hUo, hsrc,
    he.map_center, fun x hx l => ?_⟩, he.le, he.pos⟩⟩
  all_goals rw [e.restr_source' U hUo] at hx
  · exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hU x hx.2).1).trans
      (linField_apply i (e x) l)
  · exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hU x hx.2).2).trans
      (linField_apply i (e x) l)

/-- Near the centre of a strict chart the nearby members of a family rise along the linear
field. -/
theorem eventually_fderiv_pos_of_isStrictChart {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ}
    (he : IsStrictChart (G t₀) Y p i e) (hp : ∀ᶠ t in 𝓝 t₀, IsCriticalPoint (𝓡 n) (G t) p) :
    ∀ᶠ z : ℝ × M in 𝓝 (t₀, p), z.2 ∈ e.source ∧
      (z.2 ≠ p → 0 < fderiv ℝ (G z.1 ∘ e.symm) (e z.2) (linField i (e z.2))) := by
  set q : ℝ × Coords n → ℝ := fun w => G w.1 (e.symm w.2)
  have h0t : (0 : Coords n) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod e.open_target
  have hq : ∀ᶠ w in 𝓝 (t₀, (0 : Coords n)), ContDiffAt ℝ 2 q w :=
    (hopen.eventually_mem ⟨trivial, h0t⟩).mono fun w hw =>
      ((contDiffOn_familyInChart hG he.mem_atlas).contDiffAt (hopen.mem_nhds hw)).of_le
        (WithTop.coe_le_coe.2 le_top)
  have hq0 : ∀ᶠ t in 𝓝 t₀, fderiv ℝ (fun y => q (t, y)) 0 = 0 := hp.mono fun t ht => by
    have := (fderiv_comp_symm_eq_zero_iff he.mem_atlas (contMDiff_member hG t) he.mem_source).1 ht
    rwa [he.map_center] at this
  have key := eventually_fderiv_linField_pos hq hq0 (i := i) he.pos
  have hc : ContinuousAt (fun z : ℝ × M => (z.1, e z.2)) (t₀, p) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := e) (f := Prod.snd) (x := (t₀, p))
      (e.continuousAt he.mem_source) continuousAt_snd)
  have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (t₀, p), z.2 ∈ e.source :=
    continuousAt_snd.eventually (e.open_source.eventually_mem he.mem_source)
  have hc' : Tendsto (fun z : ℝ × M => (z.1, e z.2)) (𝓝 (t₀, p)) (𝓝 (t₀, (0 : Coords n))) := by
    simpa [ContinuousAt, he.map_center] using hc
  filter_upwards [hsrc, hc'.eventually key] with z hz hz'
  exact ⟨hz, fun hne => hz' fun h => hne (e.injOn hz he.mem_source (h.trans he.map_center.symm))⟩

/-- A pseudo-gradient linear in strict charts is one of every nearby member with the same
critical points, if these increase along it outside a compact set. -/
theorem eventually_isPseudoGradient_of_isStrictChart {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ}
    (hV : IsPseudoGradient (G t₀) V)
    (hst : ∀ p, IsCriticalPoint (𝓡 n) (G t₀) p → ∃ i e, IsStrictChart (G t₀) V p i e)
    (hcrit : ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 n) (G t) x ↔
      IsCriticalPoint (𝓡 n) (G t₀) x)
    {K : Set M} (hK : IsCompact K)
    (hout : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (V x)) :
    ∀ᶠ t in 𝓝 t₀, IsPseudoGradient (G t) V := by
  have hrate : Continuous fun z : ℝ × M => differential (𝓡 n) 𝓘(ℝ, ℝ) (G z.1) z.2 (V z.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := G) hG).continuous.comp
        (continuous_fst.prodMk (hV.contMDiff_field.continuous.comp continuous_snd)))
  have hpos : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ¬IsCriticalPoint (𝓡 n) (G t₀) x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (V x) := by
    refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
    by_cases hp : IsCriticalPoint (𝓡 n) (G t₀) p
    · obtain ⟨i, e, he⟩ := hst p hp
      filter_upwards [eventually_fderiv_pos_of_isStrictChart hG he
        (hcrit.mono fun t ht => (ht p).2 hp)] with z ⟨hzs, hz⟩ hne
      rw [differential_apply_eq_fderiv he.toIsLinearChart (contMDiff_member hG z.1) hzs]
      exact hz fun h => hne (h ▸ hp)
    · exact ((hrate.tendsto (t₀, p)).eventually (eventually_gt_nhds (hV.pos p hp))).mono
        fun z hz _ => hz
  filter_upwards [hpos, hcrit, hout] with t ht htc hto
  refine ⟨hV.contMDiff_field, fun p hp => hV.eq_zero p ((htc p).1 hp), fun x hx => ?_⟩
  by_cases hxK : x ∈ K
  · exact ht x hxK fun h => hx ((htc x).2 h)
  · exact hto x hxK

variable [T2Space M] [SigmaCompactSpace M] {E : Ends n M}

/-- A generic standard pseudo-gradient linear in given strict charts near their centres. -/
theorem exists_generic_linear (hg : E.IsMorse g)
    {i : {p // IsCriticalPoint (𝓡 n) g p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) g p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsStrictChart g Y q.1 (i q) (e q)) :
    ∃ Z : M → EuclideanSpace ℝ (Fin n), E.IsGradient g Z ∧
      (∀ q, ∀ᶠ x in 𝓝 q.1, differential (𝓡 n) (𝓡 n) (e q) x (Z x) = linField (i q) (e q x)) ∧
      (∀ p, Z p = 0 → ∃ k, IsLinearZero Z p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ Z → ∀ x p q a b, IsLinearZero Z p a → IsLinearZero Z q b →
        b ≤ a → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨W, hW, hdisW⟩ := hg.finite_setOf_isCriticalPoint.t2_separation
  obtain ⟨K₀, hK₀, hK₀c⟩ := hg.exists_compact_mem_interior
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry fun (_ : ℝ) => g) :=
    hg.isMorse.1.comp contMDiff_snd
  have hnb : ∀ q : {p // IsCriticalPoint (𝓡 n) g p}, ∀ᶠ x in 𝓝 q.1,
      x ∈ W q.1 ∩ interior K₀ ∧ x ∈ (e q).source ∧
      (x ≠ q.1 → 0 < fderiv ℝ (g ∘ (e q).symm) (e q x) (linField (i q) (e q x))) := fun q =>
    (((hW q.1).2.inter isOpen_interior).eventually_mem ⟨(hW q.1).1, hK₀c q.1 q.2⟩).and
      (((Continuous.prodMk_right (0 : ℝ)).continuousAt (x := q.1)).eventually
        (eventually_fderiv_pos_of_isStrictChart hG (t₀ := 0) (he q) (.of_forall fun _ => q.2)))
  choose U hU hUo hqU using fun q => _root_.eventually_nhds_iff.1 (hnb q)
  have hn : ∀ q, IsNormalChart g q.1 (i q) ((e q).restr (U q)) := fun q => by
    have hs : ((e q).restr (U q)).source = (e q).source ∩ U q := (e q).restr_source' _ (hUo q)
    refine ⟨restr_mem_maximalAtlas _ (he q).mem_atlas (hUo q),
      by rw [hs]; exact ⟨(he q).mem_source, hqU q⟩, (he q).map_center, fun x hx hne hc => ?_,
      fun x hx hne => ?_⟩
    · rw [hs] at hx
      have h1 := (hU q x hx.2).2.2 hne
      rw [(fderiv_comp_symm_eq_zero_iff (he q).mem_atlas hg.isMorse.1 hx.1).1 hc] at h1
      exact lt_irrefl _ h1
    · rw [hs] at hx
      exact (hU q x hx.2).2.2 hne
  have hdis : ∀ q q', q ≠ q' →
      Disjoint ((e q).restr (U q)).source ((e q').restr (U q')).source := fun q q' hne => by
    rw [(e q).restr_source' _ (hUo q), (e q').restr_source' _ (hUo q')]
    exact (hdisW q.2 q'.2 fun h => hne (Subtype.ext h)).mono
      (fun x hx => (hU q x hx.2).1.1) fun x hx => (hU q' x hx.2).1.1
  choose K hKc hqK hK using fun q =>
    exists_compact_subset ((e q).restr (U q)).open_source (hn q).mem_source
  obtain ⟨X₀, hX₀⟩ := hg.exists_isGradient
  obtain ⟨Z₀, hZ₀, hZ₀L, hc⟩ := exists_isLinearChart_of_finite hX₀.pseudo hg.isMorse
    hg.finite_setOf_isCriticalPoint hn hdis (fun q => (hKc q).isClosed) hK hqK
    (L := (interior K₀)ᶜ) fun q => disjoint_compl_right.mono_left (by
      rw [(e q).restr_source' _ (hUo q)]
      exact fun x hx => (hU q x hx.2).1.2)
  have hZ₀' : E.IsGradient g Z₀ := ⟨hZ₀, by
    filter_upwards [hX₀.std, hK₀.compl_mem_cocompact] with x h₁ h₂
    rw [hZ₀L fun h => h₂ (interior_subset h), h₁]⟩
  obtain ⟨Z, hZ, -, hev, hlin, hno⟩ := hZ₀'.exists_generic hg
    (fun p hp => ⟨i ⟨p, hp⟩, (he _).le, _, (hc _).mem_atlas, (hc _).mem_source,
      (hc _).map_center, (hc _).differential_apply⟩) isClosed_empty fun _ _ => notMem_empty _
  refine ⟨Z, hZ, fun q => ?_, hlin, hno⟩
  filter_upwards [hev q.1 q.2,
    (((e q).restr (U q)).restr (interior (K q))).open_source.eventually_mem (hc q).mem_source]
    with x hx hxs
  rw [hx]
  exact differential_eq_linField (hc q) hxs

end HandleCalculus.Rechart

end
