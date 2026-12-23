/-
A cancelling pair is moved to a position in which its picture can be drawn.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.Attached
import Canon.Lemmas.FurtherNotions.KirbyValue.StraightPositions
import Canon.Lemmas.Skein.BandLengthwise

/-!
# The position of a cancelling pair

A cancelling pair is a 1-handle `φ` and a 2-handle that runs once through it.  By isotopies of the
attaching maps the relative 2-handlebodies with and without the pair are moved at the same time:
the 1-handles become upright and the bands straight, and the bands without the pair are the same in
both front boundaries.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsPairPosition`: the position of a cancelling pair.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.exists_isPairPosition`.
-/

open Set Function Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t n : ℕ} {V V' : OneHandlebody s t} {φ : AttachingMap} {c : ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {k : ℝ × ℝ → V'.region.Front}

variable (V V' φ c g g' k) in
/-- **The position of a cancelling pair.**  The 1-handles of `V'` are upright, and they are those of
`V` and one more, `φ`.  In the front boundary of `V'` the bands `g'` and `k` are straight at the
page of radius `c`.  The bands `g'` are the bands `g` in the front boundary of `V`, off the feet of
`φ`, and the band `k` crosses the page of `φ` exactly at its points with the parameter `0`. -/
structure IsPairPosition : Prop where
  isAttached : V.IsAttached φ V'
  mem_Ioo : c ∈ Ioo (1 / 2 : ℝ) 2
  isUpright : ∀ ψ ∈ V'.handles, IsUpright ψ
  isBandGerm : IsBandGerm (𝓡 3) g
  isStraightUp : V'.IsStraightUp (Fin.append g' fun _ : Fin 1 => k) c
  trace_eq : ∀ i s t, |t| ≤ 1 → V'.region.trace {g' i (s, t)} = V.region.trace {g i (s, t)}
  disjoint : ∀ i s t, |t| ≤ 1 → Disjoint (V'.region.trace {g' i (s, t)}) (balls {φ})
  exists_iff : ∀ s, (∃ v, ‖v‖ = c ∧ φ false v ∈ V'.region.trace {k (s, 0)}) ↔ ∃ m : ℤ, s = m

namespace IsPairPosition

variable (h : IsPairPosition V V' φ c g g' k)
include h

/-- The frames of the bands `g` are frames of the bands `g'`. -/
theorem isFrame {f : Space → Space} {v τ ν : Space} (hf : V.region.IsFrame f g v τ ν) :
    V'.region.IsFrame f (Fin.append g' fun _ : Fin 1 => k) v τ ν := by
  obtain ⟨i, s, κ, hκ, hev, h1⟩ := hf
  refine ⟨i.castAdd 1, s, κ, hκ, ?_, h1⟩
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| < 1 :=
    (continuous_snd.abs.continuousAt (x := (s, (0 : ℝ)))).eventually_lt_const (by simp)
  filter_upwards [hev, h2] with q hq hq2
  rw [Fin.append_left]
  exact (h.trace_eq i q.1 q.2 hq2.le).ge hq

/-- The bands `g` are straight in the front boundary without the pair. -/
theorem isStraightUp_left : V.IsStraightUp g c := by
  obtain ⟨⟨-, -, δ, hδ, hr⟩, hl⟩ := h.isStraightUp
  have hs : V.region.feet ⊆ V'.region.feet := h.isAttached.feet_eq ▸ subset_insert _ _
  refine ⟨⟨h.isBandGerm, OneHandlebody.isCut_cutRadius fun _ _ => h.mem_Ioo, δ, hδ,
    fun ψ hψ e v τ ν hv hf => hr ψ (hs hψ) e v τ ν hv (h.isFrame hf)⟩, fun ψ hψ e => ?_⟩
  refine eq_empty_of_subset_empty (Subset.trans ?_ (hl ψ ?_ e).subset)
  · rintro v ⟨h1, h2, τ, ν, hf⟩
    exact ⟨h1, h2, τ, ν, h.isFrame hf⟩
  · exact hψ.imp id fun hψ => h.isAttached.handles_eq ▸ mem_insert_of_mem _ hψ

end IsPairPosition

/-! ### Bands with another parameter -/

/-- The cores do not depend on where the parameter of the bands begins. -/
theorem Region.IsFrame.of_add {R : Region} {g : Fin n → ℝ × ℝ → R.Front} {f : Space → Space}
    {v τ ν : Space} {σ : ℝ} (h : R.IsFrame f (fun i q => g i (q.1 + σ, q.2)) v τ ν) :
    R.IsFrame f g v τ ν := by
  obtain ⟨i, s, κ, hκ, hev, rfl, rfl, rfl⟩ := h
  have h1 : (s + σ, (0 : ℝ)) - (σ, 0) = (s, 0) := by simp
  have h2 : Filter.Tendsto (fun q : ℝ × ℝ => q - (σ, 0)) (𝓝 (s + σ, 0)) (𝓝 (s, 0)) := by
    have : ContinuousAt (fun q : ℝ × ℝ => q - (σ, 0)) (s + σ, 0) := by fun_prop
    rwa [ContinuousAt, h1] at this
  have h3 : ContDiffAt ℝ ∞ κ ((s + σ, (0 : ℝ)) - (σ, 0)) := by rwa [h1]
  refine ⟨i, s + σ, fun q => κ (q - (σ, 0)),
    ContDiffAt.comp (s + σ, (0 : ℝ)) h3 (contDiffAt_id.sub contDiffAt_const), ?_, congrArg κ h1,
    by rw [fderiv_comp_sub, h1], by rw [fderiv_comp_sub, h1]⟩
  filter_upwards [h2.eventually hev] with q hq
  simpa using hq

/-- Upright 1-handles and straight bands stay so when the parameter of the bands begins elsewhere.
-/
theorem OneHandlebody.IsStraightUp.comp_add (h : V.IsStraightUp g c) (σ : ℝ)
    (hg : IsBandGerm (𝓡 3) fun i (q : ℝ × ℝ) => g i (q.1 + σ, q.2)) :
    V.IsStraightUp (fun i q => g i (q.1 + σ, q.2)) c :=
  h.of_isFrame hg one_pos fun _ _ _ _ _ _ _ hf => hf.of_add

/-! ### Isotopies that keep a page and the tubes -/

section Tube

variable {x₀ : V'.region.Front} {a b : ℝ} (hφ : φ ∈ V'.region.feet) (ha : 1 / 2 ≤ a) (hb : b ≤ 2)
include hφ ha hb

/-- The points of one handle on a page. -/
theorem exists_mem_trace_iff (hc : c ∈ Ioo a b) {x : V'.region.Front} :
    (∃ v, ‖v‖ = c ∧ φ false v ∈ V'.region.trace {x}) ↔ x ∈ V'.region.pages {c} ∧
      x ∈ V'.region.tube x₀ φ '' {v | v ∈ V'.region.collar φ ∧ ‖v‖ ∈ Ioo a b} := by
  have hc' : c ∈ Ioo (1 / 2 : ℝ) 2 := Ioo_subset_Ioo ha hb hc
  constructor
  · rintro ⟨v, rfl, hv⟩
    obtain ⟨h1, rfl⟩ := (Region.mem_trace_singleton_iff (x₀ := x₀)).1 hv
    exact ⟨Region.tube_mem_pages hφ ⟨hc', h1⟩, v, ⟨⟨hc', h1⟩, hc⟩, rfl⟩
  · rintro ⟨h1, v, ⟨hv, -⟩, rfl⟩
    exact ⟨v, by rw [← Region.radius_eq hc' h1, Region.radius_tube hφ hv],
      Region.mem_trace_singleton_iff.2 ⟨hv.2, rfl⟩⟩

/-- Points off the feet of a handle stay off these feet. -/
theorem disjoint_trace_of_tube {f : V'.region.Front → V'.region.Front}
    (hf : IsIsotopyEnd (𝓡 3) (⋃ c' ∈ Ioo a b, V'.region.pages {c'}) f)
    (hft : ∀ x, f x ∈ V'.region.tube x₀ φ '' {v | v ∈ V'.region.collar φ ∧ ‖v‖ ∈ Ioo a b} ↔
      x ∈ V'.region.tube x₀ φ '' {v | v ∈ V'.region.collar φ ∧ ‖v‖ ∈ Ioo a b})
    {x : V'.region.Front} (hx : Disjoint (V'.region.trace {x}) (balls {φ})) :
    Disjoint (V'.region.trace {f x}) (balls {φ}) := by
  rw [disjoint_left]
  rintro _ hp ⟨_, rfl, e, v, hv, rfl⟩
  by_cases h1 : f x ∈ ⋃ c' ∈ Ioo a b, V'.region.pages {c'}
  · obtain ⟨c', hc', h1⟩ := mem_iUnion₂.1 h1
    obtain ⟨ψ, hψ, w, hw, rfl, h2⟩ := OneHandlebody.exists_tube_eq (x₀ := x₀)
      (Ioo_subset_Ioo ha hb hc') h1
    obtain ⟨rfl, -⟩ := Region.eq_or_eq_invert hψ hφ hv (mem_closedBall_of_mem_shell hw.1) hp
      (Region.mem_trace_singleton_iff.2 ⟨hw.2, h2⟩)
    obtain ⟨w', hw', h3⟩ := (hft x).1 ⟨w, ⟨hw, hc'⟩, h2⟩
    exact disjoint_left.1 hx (Region.mem_trace_singleton_iff.2 ⟨hw'.1.2, h3⟩)
      ⟨_, rfl, false, w', mem_closedBall_of_mem_shell hw'.1.1, rfl⟩
  · rw [hf.injective (hf.eq_of_notMem h1)] at hp
    exact disjoint_left.1 hx hp ⟨_, rfl, e, v, hv, rfl⟩

end Tube

/-! ### The position -/

namespace Handlebody

variable {W W' : Handlebody s t}

/-- A family of bands that sweeps out the framed link may be given another parameter. -/
theorem IsSweptBy.comp_add {b : Fin n → ℝ × ℝ → W.region.Front} (h : W.IsSweptBy b) (σ : ℝ) :
    W.IsSweptBy fun i q => b i (q.1 + σ, q.2) where
  isBandFamily := h.isBandFamily.comp_lengthwise (ρ := fun _ x => x + σ)
    (fun _ => contDiff_id.add contDiff_const) (fun _ _ => by ring) fun _ _ => by simp
  link_eq := h.link_eq.trans (bandSet_comp_lengthwise b (ρ := fun _ x => x + σ)
    (fun _ => continuous_id.add continuous_const) fun _ _ => by ring).symm

/-- The value of a relative 2-handlebody is computed after an isotopy of the front face and an
isotopy of the front boundary. -/
theorem HasVal.of_isIsotopyEnd {b : Fin n → ℝ × ℝ → W.region.Front} (hb : W.IsSweptBy b)
    {F : ℝ → Space → Space} (hF : IsFaceIsotopy s t W.height V.height F)
    (hc : W.toOneHandlebody.IsCarriedTo V (F 1)) {U : Set V.region.Front}
    {f : V.region.Front → V.region.Front} (hf : IsIsotopyEnd (𝓡 3) U f)
    (hcI : c ∈ Ioo (1 / 2 : ℝ) 2) (hV : ∀ φ ∈ V.handles, IsUpright φ)
    (hst : V.IsStraightUp (fun i q => f ((hc.isEmbedding hF).map (b i q))) c) {a : Combination s t}
    (ha : V.HasValue (cutRadius fun _ => c) (fun i q => f ((hc.isEmbedding hF).map (b i q))) a) :
    W.HasVal a := by
  have hE := hc.isEmbedding hF
  have hg : IsBandGerm (𝓡 3) fun i q => hE.map (b i q) := isBandGerm_image
    hb.isBandFamily.isBandGerm hE.contMDiff_map hE.injective_map hE.injective_mfderiv_map
  exact ⟨n, b, hb, ⟨V, _, hf.isBandGerm hg⟩, c, .trans _ ⟨V, _, hg⟩ _
    (.rel _ _ (.face (.of_isFaceIsotopy hF hc _)))
    (.rel _ _ (.germ hg (hf.isBandGerm hg) (hf.germIsotopic hg))), ⟨hcI, hV, hst⟩, ha⟩

/-- **The position of a cancelling pair.** -/
theorem IsCancellingPair.exists_isPairPosition (h : W.IsCancellingPair W') :
    ∃ (n : ℕ) (V V' : OneHandlebody s t) (φ : AttachingMap) (c : ℝ)
      (g : Fin n → ℝ × ℝ → V.region.Front) (g' : Fin n → ℝ × ℝ → V'.region.Front)
      (k : ℝ × ℝ → V'.region.Front), IsPairPosition V V' φ c g g' k ∧
        (∀ a, V.HasValue (cutRadius fun _ => c) g a → W.HasVal a) ∧
        ∀ a, V'.HasValue (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k) a →
          W'.HasVal a := by
  obtain ⟨φ₀, hφ₀, hh, hW, hd, k₀, hk₀, ⟨γ, hγ, hrun⟩, hkd, htr⟩ := h
  have hA : W.toOneHandlebody.IsAttached φ₀ W'.toOneHandlebody := ⟨hφ₀, hh, hW⟩
  obtain ⟨n, b, hb⟩ := W.exists_isSweptBy
  have hd₀ : Disjoint (W.region.trace (bandSet b)) (balls {φ₀}) := by
    rw [← hb.link_eq]
    exact hd
  obtain ⟨b', hb', e₀⟩ := Region.exists_bands_trace_eq hA.notMem_feet hA.isFeet rfl subset_rfl
    (subset_insert _ _) (R₂ := W'.region) hA.carrier_eq (hA.feet_eq ▸ subset_insert _ _)
    hA.feet_eq.le hb.isBandFamily hd₀
  have htrb : W'.region.trace (bandSet b') = W.region.trace W.link := by
    rw [Region.trace_bandSet_congr e₀, hb.link_eq]
  have hB : W'.IsSweptBy (Fin.append b' fun _ : Fin 1 => k₀) := by
    refine ⟨hb'.append hk₀ ?_, W'.region.trace_injective (htr.trans ?_)⟩
    · rw [← Region.disjoint_trace_iff, htrb]
      exact hkd
    · rw [bandSet_append, Region.trace_union, htrb]
      rfl
  -- the 1-handles become upright
  obtain ⟨V', F, hup, hF, hc⟩ := W'.toOneHandlebody.exists_isUpright
  obtain ⟨V, φ, hV, hcV, hφF⟩ := hA.exists_isCarriedTo hF hc
  have hFV : IsFaceIsotopy s t W.height V.height F := by
    rw [← hh, ← hV.height_eq]
    exact hF
  have hE := hcV.isEmbedding hFV
  have hE' := hc.isEmbedding hF
  have hBg := isBandGerm_image hB.isBandFamily.isBandGerm hE'.contMDiff_map hE'.injective_map
    hE'.injective_mfderiv_map
  have himg : ∀ x, V.region.trace {hE.map x} = F 1 '' W.region.trace {x} := fun x => by
    rw [← hE.trace_image, image_singleton]
  have himg' : ∀ x, V'.region.trace {hE'.map x} = F 1 '' W'.region.trace {x} := fun x => by
    rw [← hE'.trace_image, image_singleton]
  have hFi := (hF.bijective 1).1
  have hd₁ : ∀ i s t, |t| ≤ 1 → Disjoint (V'.region.trace {hE'.map (b' i (s, t))}) (balls {φ}) := by
    intro i s t ht
    rw [disjoint_left, himg', e₀ i s t ht]
    rintro _ ⟨p, ⟨hp, hpx⟩, rfl⟩ ⟨_, rfl, e, v, hv, hvp⟩
    rw [hφF e hv] at hvp
    exact disjoint_left.1 hd₀ ⟨hp, i, s, t, ht, hpx.symm⟩ ⟨φ₀, rfl, e, v, hv, hFi hvp⟩
  -- the bands become straight
  let x₀ : V'.region.Front := Classical.arbitrary _
  obtain ⟨c, hc1, f', hf', hfp, hft, hst, hleg⟩ := V'.exists_isStraight_page x₀ hBg
    (le_refl (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num)
  have hcI : c ∈ Ioo (1 / 2 : ℝ) 2 := ⟨hc1.1, hc1.2.trans (by norm_num)⟩
  obtain ⟨f, hf, hff⟩ := hV.exists_isIsotopyEnd (r := 3 / 2) (by norm_num) (hf'.mono <|
    iUnion₂_subset fun c' hc' => subset_compl_iff_disjoint_right.2 <| Region.disjoint_pages
      (singleton_subset_iff.2 ⟨hc'.1, hc'.2.trans (by norm_num)⟩) (by norm_num)
      (disjoint_singleton.2 (by linarith [hc'.2] : c' < 3 / 2).ne))
  -- the crossing of the new band with the page
  have hc0 : 0 < c := by linarith [hcI.1]
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, |σ| < 1 / 4 ∧ (2 : ℝ) ^ (4 * σ) = c := by
    have h1 : -1 < Real.logb 2 c := (Real.lt_logb_iff_rpow_lt one_lt_two hc0).2
      (by rw [Real.rpow_neg_one]; linarith [hcI.1])
    have h2 : Real.logb 2 c < 1 := (Real.logb_lt_iff_lt_rpow one_lt_two hc0).2
      (by rw [Real.rpow_one]; exact hcI.2)
    refine ⟨Real.logb 2 c / 4, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [mul_div_cancel₀ _ four_ne_zero, Real.rpow_logb two_pos one_lt_two.ne' hc0]
  have hcross : ∀ s, (∃ v, ‖v‖ = c ∧ φ false v ∈ V'.region.trace {hE'.map (k₀ (s, 0))}) ↔
      ∃ m : ℤ, s = σ + m := by
    have hφ₁ : ∀ s v, ‖v‖ = c → (φ false v ∈ V'.region.trace {hE'.map (k₀ (s, 0))} ↔
        φ₀ false v ∈ W'.region.trace {k₀ (s, 0)}) := fun s v hv => by
      rw [himg', hφF false (mem_closedBall_zero_iff.2 (hv.trans_le hcI.2.le)), comp_apply,
        hFi.mem_set_image]
    have hper : ∀ (s : ℝ) (m : ℤ), k₀ (s + m, 0) = k₀ (s, 0) := fun s m =>
      apply_add_int_of_periodic (hk₀.2.1 0) m s 0
    have hsh : ∀ {v : Space}, ‖v‖ = c → v ∈ shell := fun hv => by
      rw [shell, mem_ofPred_eq, hv]
      exact hcI
    intro s
    constructor
    · rintro ⟨v, hv, hvs⟩
      have hs := abs_sub_round s
      rw [hφ₁ s v hv, ← sub_add_cancel s (round s : ℝ), hper,
        hrun _ 0 hs (by simp) v (hsh hv)] at hvs
      obtain ⟨-, rfl⟩ := hvs
      refine ⟨round s, ?_⟩
      rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg (by positivity), ← hσc,
        Real.rpow_right_inj two_pos one_lt_two.ne'] at hv
      linarith
    · rintro ⟨m, rfl⟩
      have hv : ‖c • γ 0‖ = c := by rw [norm_smul, hγ, mul_one, Real.norm_of_nonneg hc0.le]
      refine ⟨c • γ 0, hv, (hφ₁ _ _ hv).2 ?_⟩
      rw [hper, hrun σ 0 (by linarith) (by simp) _ (hsh hv), hσc]
      exact ⟨hσ, rfl⟩
  -- the parameter of the bands begins at the crossing
  have hG : (Fin.append (fun i (q : ℝ × ℝ) => f' (hE'.map (b' i (q.1 + σ, q.2))))
      fun (_ : Fin 1) (q : ℝ × ℝ) => f' (hE'.map (k₀ (q.1 + σ, q.2)))) = fun i q =>
        f' (hE'.map ((Fin.append b' fun _ : Fin 1 => k₀) i (q.1 + σ, q.2))) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hbg := isBandGerm_image (hb.comp_add σ).isBandFamily.isBandGerm hE.contMDiff_map
    hE.injective_map hE.injective_mfderiv_map
  have hst' := OneHandlebody.IsStraightUp.comp_add (V := V') (c := c) ⟨hst, hleg⟩ σ
    (hf'.isBandGerm (isBandGerm_image (hB.comp_add σ).isBandFamily.isBandGerm hE'.contMDiff_map
      hE'.injective_map hE'.injective_mfderiv_map))
  have hP : IsPairPosition V V' φ c (fun i q => f (hE.map (b i (q.1 + σ, q.2))))
      (fun i q => f' (hE'.map (b' i (q.1 + σ, q.2)))) fun q =>
        f' (hE'.map (k₀ (q.1 + σ, q.2))) :=
    { isAttached := hV
      mem_Ioo := hcI
      isUpright := hup
      isBandGerm := hf.isBandGerm hbg
      isStraightUp := hG ▸ hst'
      trace_eq := fun i s t ht => hff _ _ (by rw [himg, himg', e₀ _ _ _ ht]) (hd₁ _ _ _ ht)
        (disjoint_trace_of_tube hV.mem_feet (le_refl _) (by norm_num) hf' (hft φ hV.mem_feet)
          (hd₁ _ _ _ ht))
      disjoint := fun i s t ht => disjoint_trace_of_tube hV.mem_feet (le_refl _) (by norm_num) hf'
        (hft φ hV.mem_feet) (hd₁ _ _ _ ht)
      exists_iff := fun s => by
        rw [exists_mem_trace_iff (x₀ := x₀) hV.mem_feet (le_refl _) (by norm_num) hc1, hfp,
          hft φ hV.mem_feet, ← exists_mem_trace_iff hV.mem_feet (le_refl _) (by norm_num) hc1,
          hcross]
        exact exists_congr fun m => by rw [add_comm σ, add_left_inj] }
  refine ⟨n, V, V', φ, c, _, _, _, hP, fun a ha => HasVal.of_isIsotopyEnd (hb.comp_add σ) hFV hcV hf
    hcI (fun ψ hψ => hup ψ (hV.handles_eq ▸ mem_insert_of_mem _ hψ)) hP.isStraightUp_left ha,
    fun a ha => HasVal.of_isIsotopyEnd (hB.comp_add σ) hF hc hf' hcI hup hst' (hG ▸ ha)⟩

end Handlebody

end FurtherNotions.RelativeHandlebody

end
