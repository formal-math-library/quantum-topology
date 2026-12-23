import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.MorseNormalise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Morse.HalfRate
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FiberwiseCritical
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.CriticalPoints

/-!
# The band of a bordism in its double

A collared height of a connected bordism with non-empty ends, all critical points of which are
non-degenerate, is copied to a band of a Morse function on the closed double: the part between the
levels `b` and `1 - b` inside the collars becomes a band on which the two functions agree.  So
changes of Morse functions in bands of closed manifolds apply to bordisms.

## Main definitions

* `BordismB.IsBandCopy W f b j g O`: the map `j` makes `O` the band of the bordism.

## Main results

* `FurtherProofs.DInvariant.BordismB.IsCollaredHeight.exists_isBandCopy`: the band in the double.
* `FurtherProofs.DInvariant.BordismB.IsBandCopy.exists_adapted`: a function changed inside the
  band, back on the bordism. -/

open scoped Manifold ContDiff Topology

open Set Function Filter

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

open Canon HandleCalculus

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The map `j` copies the part of `W` where the height `f` is between `b` and `1 - b` to the band
`O` of the Morse function `g`, which agrees there with `f`. -/
structure IsBandCopy (W : BordismB M N) (f : W.carrier → ℝ) (b : ℝ) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
    [IsManifold (𝓡 (m + 1)) ∞ X] (j : W.carrier → X) (g : X → ℝ) (O : Set X) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous j
  /-- The map is injective. -/
  injective : Injective j
  /-- In the interior the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j w
  /-- The band is the copy of the part between the levels. -/
  eq_image : O = j '' {w | f w ∈ Ioo b (1 - b)}
  /-- It is a band of the function. -/
  isBand : HandleCalculus.IsHeightBand (m + 1) g O b (1 - b)
  /-- The function is Morse. -/
  isMorse : IsMorseFunction (𝓡 (m + 1)) g
  /-- Each of its critical points has an index. -/
  exists_index : ∀ p, Canon.IsCriticalPoint (𝓡 (m + 1)) g p → ∃ i, HasMorseIndex (m + 1) g p i
  /-- At the levels the functions agree. -/
  eventuallyEq : ∀ w, f w = b ∨ f w = 1 - b → g ∘ j =ᶠ[𝓝 w] f
  /-- The height has no critical point outside the band. -/
  mem_Ioo : ∀ w, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w → f w ∈ Ioo b (1 - b)
  /-- Between the levels the critical points correspond. -/
  isCriticalPoint_iff : ∀ w, f w ∈ Ioo b (1 - b) →
    (Canon.IsCriticalPoint (𝓡 (m + 1)) g (j w) ↔ Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w)
  /-- At the critical points the values agree. -/
  apply_eq : ∀ w, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w → g (j w) = f w
  /-- At the critical points the indices agree. -/
  morseIndexB_eq : ∀ w i, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w →
    HasMorseIndex (m + 1) g (j w) i → Manifold.morseIndexB (𝓡∂ (m + 1)) f w = i

/-- Functions equal near a point have the same critical points there. -/
private theorem isCriticalPointB_congr {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    Canon.IsCriticalPoint I f x ↔ Canon.IsCriticalPoint I g x :=
  Manifold.isCriticalPoint_congr_of_eventuallyEq h

/-- **The band in the double.** -/
theorem IsCollaredHeight.exists_isBandCopy {W : BordismB M N} [ConnectedSpace W.carrier]
    [Nonempty M.carrier] [Nonempty N.carrier] {f : W.carrier → ℝ} {δ : ℝ}
    (hh : IsCollaredHeight W f δ) (hfs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hfn : ∀ x, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f x →
      Canon.IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) f x)
    (hreg : ∀ x ∈ W.collarNhd δ, ¬Canon.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X) (_ : IsManifold (𝓡 (m + 1)) ∞ X)
      (j : W.carrier → X) (g : X → ℝ) (O : Set X), IsBandCopy W f (δ / 2) j g O := by
  classical
  have hδ := hh.pos
  have hδ8 := hh.le_eighth
  have hfc := hfs.continuous
  obtain ⟨b, hb, hbδ⟩ : ∃ b, b = δ / 2 ∧ b < δ := ⟨δ / 2, rfl, half_lt_self hδ⟩
  obtain ⟨X, _, _, _, _, _, j, r, hj, hr, hrj, hld, hsm⟩ := W.exists_closed_retraction
  have hjinj : Injective j := LeftInverse.injective hrj
  have hcrit : ∀ x, Canon.IsCriticalPoint (𝓡∂ (m + 1)) f x → f x ∈ Ioo b (1 - b) := fun x hx => by
    have hxc : x ∉ W.collarNhd δ := fun h => hreg x h hx
    have := hh.mem_Icc x hxc
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hint : ∀ {x}, f x ∈ Ioo (0 : ℝ) 1 → (𝓡∂ (m + 1)).IsInteriorPoint x := hh.isInteriorPoint
  have hopen : ∀ {U : Set W.carrier}, IsOpen U → (∀ x ∈ U, f x ∈ Ioo (0 : ℝ) 1) →
      IsOpen (j '' U) := fun {U} hU hUint => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    have h := hld w (hint (hUint w hw))
    filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source,
      h.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
        rwa [h.localInverse_left_inv h.localInverse_mem_target]))] with y hy hyU
    exact ⟨_, hyU, h.localInverse_right_inv hy⟩
  have hclosed : ∀ u v : ℝ, IsClosed (j '' {x | f x ∈ Icc u v}) := fun u v =>
    (((isClosed_Icc.preimage hfc).isCompact).image hj).isClosed
  -- a function on the double which is the height between the levels
  obtain ⟨ψ, hψ, hψv, hψe⟩ : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 1) ∧ (∀ t ∈ Icc (δ / 8) (1 - δ / 8), ψ t = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 1 / 2) ∧ ∀ᶠ t in 𝓝 (1 : ℝ), ψ t = 1 / 2 := by
    set s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 16) / (δ / 16)) *
      Real.smoothTransition ((1 - δ / 16 - t) / (δ / 16)) with hs
    have hsn : ∀ t, 0 ≤ s t := fun t =>
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hs1 : ∀ t, s t ≤ 1 := fun t => mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    refine ⟨fun t => 1 / 2 + s t * (t - 1 / 2), contDiff_const.add
      (((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)),
      fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with h | h
      · have : s t = 0 := by
          rw [hs]; simp only
          rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        simp only [this, zero_mul, add_zero]
        norm_num
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · have : s t = 0 := by
          rw [hs]; simp only
          rw [Real.smoothTransition.zero_of_nonpos (x := (1 - δ / 16 - t) / (δ / 16)), mul_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        simp only [this, zero_mul, add_zero]
        norm_num
      constructor <;> nlinarith [hsn t, hs1 t]
    · have h1 : Real.smoothTransition ((t - δ / 16) / (δ / 16)) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith [ht.1])
      have h2 : Real.smoothTransition ((1 - δ / 16 - t) / (δ / 16)) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith [ht.2])
      simp only [hs, h1, h2]
      ring
    · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < δ / 16 by linarith)] with t ht
      have : Real.smoothTransition ((t - δ / 16) / (δ / 16)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [hs, this]
    · filter_upwards [eventually_gt_nhds (show 1 - δ / 16 < (1 : ℝ) by linarith)] with t ht
      have : Real.smoothTransition ((1 - δ / 16 - t) / (δ / 16)) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp [hs, this]
  obtain ⟨hψid, hψ0, hψ1⟩ := hψe
  set G : X → ℝ := fun z => ψ (f (r z))
  have hG : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ G :=
    hsm (ψ ∘ f) (hψ.contMDiff.comp hfs) fun w hw => by
      have hw' : w ∈ (𝓡∂ (m + 1)).boundary W.carrier := hw
      replace hw' : f w = 0 ∨ f w = 1 := by
        rw [W.boundary_eq] at hw'
        rcases hw' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> replace hp : p.1.1 0 = 0 := hp
        · exact Or.inl (by rw [hh.inCollar p (hp.trans_lt hδ), hp])
        · exact Or.inr (by rw [hh.outCollar p (hp.trans_lt hδ), hp, sub_zero])
      rcases hw' with hw' | hw'
      · filter_upwards [hfc.continuousAt.eventually (hw'.symm ▸ hψ0)] with v hv
        simp only [Function.comp_apply, hw', hv, hψ0.self_of_nhds]
      · filter_upwards [hfc.continuousAt.eventually (hw'.symm ▸ hψ1)] with v hv
        simp only [Function.comp_apply, hw', hv, hψ1.self_of_nhds]
  have hGj : ∀ {w}, f w ∈ Ioo (δ / 8) (1 - δ / 8) → G ∘ j =ᶠ[𝓝 w] f := fun {w} hw => by
    filter_upwards [hfc.continuousAt.eventually (Ioo_mem_nhds hw.1 hw.2)] with v hv
    show ψ (f (r (j v))) = f v
    rw [hrj]
    exact hψid _ (Ioo_subset_Icc_self hv)
  have hIoo : ∀ {x : W.carrier} {u : ℝ}, 0 < u → f x ∈ Icc u (1 - u) → f x ∈ Ioo (0 : ℝ) 1 :=
    fun hu hx => ⟨hu.trans_le hx.1, by linarith [hx.2]⟩
  have hcritG : ∀ {w}, f w ∈ Ioo (δ / 8) (1 - δ / 8) →
      (Canon.IsCriticalPoint (𝓡 (m + 1)) G (j w) ↔ Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w) :=
    fun {w} hw => by
      rw [← SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff
        (hld w (hint (hIoo (by linarith) (Ioo_subset_Icc_self hw))))
        (hG.mdifferentiable (by simp) _)]
      exact isCriticalPointB_congr (hGj hw)
  -- Morse everywhere, with Morse charts off the band
  obtain ⟨g₁, hg₁, -, hg₁G⟩ := exists_isMorseFunction_eq_near hG
    (hclosed (δ / 4) (1 - δ / 4))
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact empty_subset _)
    (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := hx
      have hw' : f w ∈ Ioo (δ / 8) (1 - δ / 8) :=
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hmem : j '' {v | f v ∈ Ioo (δ / 8) (1 - δ / 8)} ∈ 𝓝 (j w) :=
        (hopen (isOpen_Ioo.preimage hfc) fun v hv =>
          hIoo (by linarith) (Ioo_subset_Icc_self hv)).mem_nhds ⟨w, hw', rfl⟩
      filter_upwards [hmem] with y hy hyc
      obtain ⟨v, hv, rfl⟩ := hy
      have hl := hld v (hint (hIoo (by linarith) (Ioo_subset_Icc_self hv)))
      have hnd : Canon.IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) f v :=
        hfn v ((hcritG hv).1 hyc)
      have hback : G =ᶠ[𝓝 (j v)] f ∘ hl.localInverse := by
        have h1 : Tendsto hl.localInverse (𝓝 (j v)) (𝓝 v) := by
          have := hl.localInverse_contMDiffAt.continuousAt.tendsto
          rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
        filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
          h1.eventually (hGj hv)] with y hy hy'
        simpa [hl.localInverse_right_inv hy] using hy'
      refine IsNondegenerateCriticalPoint.congr_of_eventuallyEq ?_ hback
      exact IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt
        hl.localInverse_isLocalDiffeomorphAt
        (by rwa [hl.localInverse_left_inv hl.localInverse_mem_target]))
    (fun x _ => hψv _ (hh.mem_unitInterval _))
  obtain ⟨g₂, hg₂, hg₂g, -, hg₂c, -, hg₂chart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hg₁ hg₁.finite_setOf_isCriticalPoint
      (hclosed (δ / 4) (1 - δ / 4))
  have hval₂ : ∀ {w}, f w ∈ Icc (δ / 4) (1 - δ / 4) → g₂ (j w) = f w := fun {w} hw => by
    rw [hg₂g ⟨w, hw, rfl⟩, (hg₁G _ ⟨w, hw, rfl⟩).eq_of_nhds]
    show ψ (f (r (j w))) = f w
    rw [hrj, hψid _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]
  have hgerm₂ : ∀ {w}, f w ∈ Ioo (δ / 4) (1 - δ / 4) → g₂ =ᶠ[𝓝 (j w)] G := fun {w} hw => by
    have hmem : j '' {v | f v ∈ Ioo (δ / 4) (1 - δ / 4)} ∈ 𝓝 (j w) :=
      (hopen (isOpen_Ioo.preimage hfc) fun v hv =>
        hIoo (by linarith) (Ioo_subset_Icc_self hv)).mem_nhds ⟨w, hw, rfl⟩
    filter_upwards [hmem, hg₁G (j w) ⟨w, Ioo_subset_Icc_self hw, rfl⟩] with y hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    exact (hg₂g ⟨v, Ioo_subset_Icc_self hv, rfl⟩).trans hy'
  -- the band between the levels `b` and `1 - b`
  set O : Set X := j '' {x | f x ∈ Ioo b (1 - b)}
  have hO : IsOpen O := hopen (isOpen_Ioo.preimage hfc) fun v hv =>
    hIoo (by linarith) (Ioo_subset_Icc_self hv)
  have hclO : closure O ⊆ j '' {x | f x ∈ Icc b (1 - b)} :=
    closure_minimal (image_mono fun x hx => Ioo_subset_Icc_self hx) (hclosed b (1 - b))
  have hrange : ∀ {w}, f w ∈ Icc b (1 - b) → f w ∈ Ioo (δ / 4) (1 - δ / 4) := fun hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hcurveM : j (W.inCollar (Manifold.halfLineMk b, Classical.arbitrary M.carrier)) ∈ closure O ∧
      f (W.inCollar (Manifold.halfLineMk b, Classical.arbitrary M.carrier)) = b := by
    set γ : ℝ → W.carrier := fun t => W.inCollar (Manifold.halfLineMk t, Classical.arbitrary _)
    have hγ : Continuous γ :=
      W.continuous_inCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
    have hγf : ∀ t ∈ Ico b δ, f (γ t) = t := fun t ht => by
      have e : (Manifold.halfLineMk t).1 0 = t :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith [ht.1])
      rw [hh.inCollar _ (e.symm ▸ ht.2), e]
    refine ⟨map_mem_closure (f := fun t => j (γ t)) (hj.comp hγ)
      (show b ∈ closure (Ioo b δ) from closure_Ioo hbδ.ne ▸ left_mem_Icc.2 hbδ.le) fun t ht =>
      ⟨γ t, ?_, rfl⟩, hγf b ⟨le_rfl, hbδ⟩⟩
    show f (γ t) ∈ Ioo b (1 - b)
    rw [hγf t ⟨ht.1.le, ht.2⟩]
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hcurveN : j (W.outCollar (Manifold.halfLineMk b, Classical.arbitrary N.carrier)) ∈ closure O ∧
      f (W.outCollar (Manifold.halfLineMk b, Classical.arbitrary N.carrier)) = 1 - b := by
    set γ : ℝ → W.carrier := fun t => W.outCollar (Manifold.halfLineMk t, Classical.arbitrary _)
    have hγ : Continuous γ :=
      W.continuous_outCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
    have hγf : ∀ t ∈ Ico b δ, f (γ t) = 1 - t := fun t ht => by
      have e : (Manifold.halfLineMk t).1 0 = t :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith [ht.1])
      rw [hh.outCollar _ (e.symm ▸ ht.2), e]
    refine ⟨map_mem_closure (f := fun t => j (γ t)) (hj.comp hγ)
      (show b ∈ closure (Ioo b δ) from closure_Ioo hbδ.ne ▸ left_mem_Icc.2 hbδ.le) fun t ht =>
      ⟨γ t, ?_, rfl⟩, hγf b ⟨le_rfl, hbδ⟩⟩
    show f (γ t) ∈ Ioo b (1 - b)
    rw [hγf t ⟨ht.1.le, ht.2⟩]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hband₂ : IsHeightBand (m + 1) g₂ O b (1 - b) := by
    refine ⟨hO, (hh.isPreconnected_between hfc (by linarith) hbδ).image j hj.continuousOn,
      by linarith, ?_, fun x hx hxO => ?_, fun x hx hxO hxc => ?_,
      ⟨_, hcurveM.1, ?_⟩, ⟨_, hcurveN.1, ?_⟩⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [hval₂ (Ioo_subset_Icc_self (hrange (Ioo_subset_Icc_self hw)))]
      exact hw
    · obtain ⟨w, hw, rfl⟩ := hclO hx
      rw [hval₂ (Ioo_subset_Icc_self (hrange hw))]
      rcases eq_or_lt_of_le hw.1 with h | h
      · exact Or.inl h.symm
      rcases eq_or_lt_of_le hw.2 with h' | h'
      · exact Or.inr h'
      · exact absurd ⟨w, ⟨h, h'⟩, rfl⟩ hxO
    · obtain ⟨w, hw, rfl⟩ := hclO hx
      have hw' := hrange hw
      rw [isCriticalPoint_iff_of_eventuallyEq (hgerm₂ hw'),
        hcritG ⟨by linarith [hw'.1], by linarith [hw'.2]⟩] at hxc
      exact hxO ⟨w, hcrit w hxc, rfl⟩
    · rw [hval₂ (Ioo_subset_Icc_self (hrange ⟨hcurveM.2.ge, by linarith [hcurveM.2]⟩))]
      exact hcurveM.2
    · rw [hval₂ (Ioo_subset_Icc_self (hrange ⟨by linarith [hcurveN.2], hcurveN.2.le⟩))]
      exact hcurveN.2
  -- Morse charts in the band
  set O' : Set X := j '' {x | f x ∈ Ioo (3 * δ / 4) (1 - 3 * δ / 4)}
  have hO' : IsOpen O' := hopen (isOpen_Ioo.preimage hfc) fun v hv =>
    hIoo (by linarith) (Ioo_subset_Icc_self hv)
  obtain ⟨g₃, hg₃, hg₃g, hg₃H, hg₃c, hg₃v, hg₃chart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite hg₂ hg₂.finite_setOf_isCriticalPoint
      hO'.isClosed_compl
  set K : Set X := j '' {x | f x ∈ Icc (3 * δ / 4) (1 - 3 * δ / 4)}
  have hKO : K ⊆ O := image_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgerm₃ : ∀ x ∉ K, g₃ =ᶠ[𝓝 x] g₂ := fun x hx =>
    eventuallyEq_of_mem ((hclosed _ _).isOpen_compl.mem_nhds hx) fun y hy =>
      hg₃g fun hy' => hy (image_mono (fun z (hz : f z ∈ Ioo _ _) =>
        (Ioo_subset_Icc_self hz : f z ∈ Icc _ _)) hy')
  have hband₃ : IsHeightBand (m + 1) g₃ O b (1 - b) := hband₂.congr hg₃ hKO hgerm₃
    fun x hxO hx => hg₃v x ((hg₃c x).1 hx) ▸ hband₂.mem_Ioo x hxO
  have hcrit₁ : ∀ {w}, f w ∈ Ioo b (1 - b) →
      Canon.IsCriticalPoint (𝓡 (m + 1)) g₂ (j w) → Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w :=
    fun {w} hw hc => by
      have hw' := hrange (Ioo_subset_Icc_self hw)
      rwa [isCriticalPoint_iff_of_eventuallyEq (hgerm₂ hw'),
        hcritG ⟨by linarith [hw'.1], by linarith [hw'.2]⟩] at hc
  have hidx₃ : ∀ p, Canon.IsCriticalPoint (𝓡 (m + 1)) g₃ p →
      ∃ i, HasMorseIndex (m + 1) g₃ p i := fun p hp => by
    have hp₂ := (hg₃c p).1 hp
    obtain ⟨i, χ, hχ⟩ : ∃ i χ, IsMorseChart g₃ p i χ := by
      by_cases hpO : p ∈ O'
      · exact hg₃chart p hp₂ (not_not.2 hpO)
      by_cases hpC : p ∈ j '' {x | f x ∈ Icc (δ / 4) (1 - δ / 4)}
      · exfalso
        obtain ⟨w, hw, rfl⟩ := hpC
        have hne : f w ∉ Ioo (3 * δ / 4) (1 - 3 * δ / 4) := fun h => hpO ⟨w, h, rfl⟩
        have hc : Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w := by
          rwa [← hcritG ⟨by linarith [hw.1], by linarith [hw.2]⟩,
            ← isCriticalPoint_iff_of_eventuallyEq (hg₁G _ ⟨w, hw, rfl⟩), ← hg₂c]
        have := hh.mem_Icc w fun h => hreg w h hc
        exact hne ⟨by linarith [this.1], by linarith [this.2]⟩
      · obtain ⟨i, χ, hχ⟩ := hg₂chart p ((hg₂c p).1 hp₂) hpC
        obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hgerm₃ p fun hpK =>
          hpC (image_mono (fun x (hx : f x ∈ Icc _ _) =>
            (⟨by linarith [hx.1], by linarith [hx.2]⟩ : f x ∈ Icc (δ / 4) (1 - δ / 4))) hpK))
        exact ⟨i, _, hχ.restr hUo hpU hU⟩
    exact ⟨min i (m + 1), min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1,
      fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
  have hback : ∀ {w}, f w ∈ Ioo b (1 - b) → Canon.IsCriticalPoint (𝓡 (m + 1)) g₃ (j w) →
      Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w ∧ g₃ (j w) = f w := fun {w} hw hc =>
    ⟨hcrit₁ hw ((hg₃c _).1 hc), (hg₃v _ ((hg₃c _).1 hc)).trans
      (hval₂ (Ioo_subset_Icc_self (hrange (Ioo_subset_Icc_self hw))))⟩
  subst hb
  have hiff : ∀ {w}, f w ∈ Ioo (δ / 2) (1 - δ / 2) →
      (Canon.IsCriticalPoint (𝓡 (m + 1)) g₃ (j w) ↔ Canon.IsCriticalPoint (𝓡∂ (m + 1)) f w) :=
    fun {w} hw => by
      have hw' := hrange (Ioo_subset_Icc_self hw)
      rw [hg₃c, isCriticalPoint_iff_of_eventuallyEq (hgerm₂ hw'),
        hcritG ⟨by linarith [hw'.1], by linarith [hw'.2]⟩]
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, g₃, O,
    ⟨hj, hjinj, hld, rfl, hband₃, hg₃, hidx₃, fun w hw => ?_, hcrit, fun w hw => hiff hw,
      fun w hw => (hback (hcrit w hw) ((hiff (hcrit w hw)).2 hw)).2, fun w i hw hi => ?_⟩⟩
  · have hw' : f w ∈ Icc (δ / 2) (1 - δ / 2) := by
      rcases hw with e | e <;> rw [e] <;> constructor <;> linarith
    have hwK : j w ∉ K := fun ⟨v, hv, e⟩ => by
      rw [hjinj e, mem_ofPred_eq] at hv
      rcases hw with e' | e' <;> rw [e'] at hv <;> linarith [hv.1, hv.2]
    have hw4 := hrange hw'
    exact (((hgerm₃ _ hwK).trans (hgerm₂ hw4)).comp_tendsto hj.continuousAt).trans
      (hGj ⟨by linarith [hw4.1], by linarith [hw4.2]⟩)
  · have hwb := hcrit w hw
    have hw4 := hrange (Ioo_subset_Icc_self hwb)
    have hl := hld w (hint (hIoo (by linarith) (Ioo_subset_Icc_self hwb)))
    have hg₂w : Canon.IsCriticalPoint (𝓡 (m + 1)) g₂ (j w) := (hg₃c _).1 ((hiff hwb).2 hw)
    rw [← Manifold.morseIndex_congr_of_eventuallyEq
        (((hgerm₂ hw4).comp_tendsto hj.continuousAt).trans
          (hGj ⟨by linarith [hw4.1], by linarith [hw4.2]⟩) : g₂ ∘ j =ᶠ[𝓝 w] f),
      Manifold.morseIndex_comp_of_isLocalDiffeomorphAt hl hg₂.1.contMDiffAt hg₂w
        (hint (hIoo (by linarith) (Ioo_subset_Icc_self hwb)))
        BoundarylessManifold.isInteriorPoint]
    obtain ⟨hi', χ, hχ⟩ := hi
    rw [← Manifold.morseIndexB_eq_of_isMorseChart hi' hχ, Manifold.morseIndexB, Manifold.morseIndexB,
      Export.Manifold3.chartHessianB_eq_chartHessian, Export.Manifold3.chartHessianB_eq_chartHessian,
      hg₃H _ hg₂w]

variable {W : BordismB M N} {f : W.carrier → ℝ} {b δ : ℝ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {j : W.carrier → X} {g : X → ℝ} {O : Set X}

/-- **Back on the bordism.**  A Morse function changed inside the band only is, between the
levels, copied back to an adapted function of the bordism, a collared height of the same width,
with the same indices. -/
theorem IsBandCopy.exists_adapted (hB : IsBandCopy W f b j g O) (hh : IsCollaredHeight W f δ)
    (hfs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hb : 0 < b) (hbδ : b < δ) {g' : X → ℝ}
    (hg' : IsMorseFunction (𝓡 (m + 1)) g') (hband : HandleCalculus.IsHeightBand (m + 1) g' O b (1 - b))
    (hout : ∀ z ∉ O, g' =ᶠ[𝓝 z] g)
    (hinj : InjOn g' ({z | Canon.IsCriticalPoint (𝓡 (m + 1)) g' z} ∩ O)) :
    ∃ F : AdaptedMorseFunction W, IsCollaredHeight W F.toFun b ∧
      (∀ w, f w ∈ Ioo b (1 - b) → F.toFun =ᶠ[𝓝 w] g' ∘ j) ∧
      (∀ w, f w ∉ Ioo b (1 - b) → F.toFun w = f w) ∧
      (∀ w, F.toFun w ∈ Ioo b (1 - b) ↔ f w ∈ Ioo b (1 - b)) ∧
      ∀ w, Canon.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun w →
        f w ∈ Ioo b (1 - b) ∧ Canon.IsCriticalPoint (𝓡 (m + 1)) g' (j w) ∧
        ∀ i, HasMorseIndex (m + 1) g' (j w) i →
          Manifold.morseIndexB (𝓡∂ (m + 1)) F.toFun w = i := by
  classical
  have hfc : Continuous f := hfs.continuous
  have hint : ∀ {w}, f w ∈ Ioo b (1 - b) → (𝓡∂ (m + 1)).IsInteriorPoint w := fun hw =>
    hh.isInteriorPoint ⟨hb.trans hw.1, by linarith [hw.2]⟩
  have hO : ∀ {w}, f w ∈ Ioo b (1 - b) → j w ∈ O := fun {w} hw => hB.eq_image ▸ ⟨w, hw, rfl⟩
  set F : W.carrier → ℝ := fun w => if f w ∈ Ioo b (1 - b) then g' (j w) else f w
  have hFin : ∀ {w}, f w ∈ Ioo b (1 - b) → F =ᶠ[𝓝 w] g' ∘ j := fun {w} hw => by
    filter_upwards [(isOpen_Ioo.preimage hfc).mem_nhds hw] with v hv
    exact if_pos hv
  have hFout : ∀ {w}, f w ∉ Ioo b (1 - b) → F =ᶠ[𝓝 w] f := fun {w} hw => by
    have hev : ∀ᶠ v in 𝓝 w, f v ∈ Ioo b (1 - b) → g' (j v) = f v := by
      by_cases hw' : f w ∈ Icc b (1 - b)
      · have hwO : j w ∉ O := fun h => by
          rw [hB.eq_image] at h
          obtain ⟨v, hv, e⟩ := h
          exact hw (hB.injective e ▸ hv)
        have hends : f w = b ∨ f w = 1 - b := by
          rcases eq_or_lt_of_le hw'.1 with h | h
          · exact Or.inl h.symm
          rcases eq_or_lt_of_le hw'.2 with h' | h'
          · exact Or.inr h'
          · exact absurd ⟨h, h'⟩ hw
        filter_upwards [((hout _ hwO).comp_tendsto hB.continuous.continuousAt).trans
          (hB.eventuallyEq w hends)] with v h1 _ using h1
      · filter_upwards [(isClosed_Icc.preimage hfc).isOpen_compl.mem_nhds hw'] with v hv hv'
        exact absurd (Ioo_subset_Icc_self hv') hv
    filter_upwards [hev] with v hv
    by_cases h : f v ∈ Ioo b (1 - b)
    · exact (if_pos h).trans (hv h)
    · exact if_neg h
  have hval : ∀ {w}, f w ∈ Ioo b (1 - b) → F w ∈ Ioo b (1 - b) := fun {w} hw => by
    rw [(hFin hw).eq_of_nhds]
    exact hband.mem_Ioo _ (hO hw)
  have hiff : ∀ w, F w ∈ Ioo b (1 - b) ↔ f w ∈ Ioo b (1 - b) := fun w =>
    ⟨fun h => by_contra fun hn => hn ((hFout hn).eq_of_nhds ▸ h), hval⟩
  have hFs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ F := fun w => by
    by_cases hw : f w ∈ Ioo b (1 - b)
    · exact ((hg'.1.contMDiffAt).comp w
        (hB.isLocalDiffeomorphAt w (hint hw)).contMDiffAt).congr_of_eventuallyEq (hFin hw)
    · exact hfs.contMDiffAt.congr_of_eventuallyEq (hFout hw)
  have hFcr : ∀ {w}, Canon.IsCriticalPoint (𝓡∂ (m + 1)) F w →
      f w ∈ Ioo b (1 - b) ∧ Canon.IsCriticalPoint (𝓡 (m + 1)) g' (j w) := fun {w} hw => by
    by_cases hwb : f w ∈ Ioo b (1 - b)
    · rw [isCriticalPointB_congr (hFin hwb)] at hw
      exact ⟨hwb, (SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff
        (hB.isLocalDiffeomorphAt w (hint hwb)) (hg'.1.mdifferentiable (by simp) _)).1 hw⟩
    · rw [isCriticalPointB_congr (hFout hwb)] at hw
      exact absurd (hB.mem_Ioo w hw) hwb
  have h01 : ∀ {w}, f w ∈ Ioo b (1 - b) → F w ∈ Ioo (0 : ℝ) 1 := fun hw =>
    ⟨hb.trans (hval hw).1, by linarith [(hval hw).2]⟩
  have hδ8 := hh.le_eighth
  have hz : ∀ w, F w = 0 ↔ f w = 0 := fun w => by
    by_cases hw : f w ∈ Ioo b (1 - b)
    · exact iff_of_false (h01 hw).1.ne' (hb.trans hw.1).ne'
    · rw [(hFout hw).eq_of_nhds]
  have ho : ∀ w, F w = 1 ↔ f w = 1 := fun w => by
    by_cases hw : f w ∈ Ioo b (1 - b)
    · exact iff_of_false (h01 hw).2.ne (by linarith [hw.2] : f w < 1).ne
    · rw [(hFout hw).eq_of_nhds]
  refine ⟨⟨F, hFs, ?_, ?_, fun x => ?_, fun x hx => ?_, fun x hx => hint (hFcr hx).1,
    fun u hu v hv e => ?_⟩, ?_, fun w hw => hFin hw,
    fun w hw => (hFout hw).eq_of_nhds, hiff,
    fun w hw => ⟨(hFcr hw).1, (hFcr hw).2, fun i hi => ?_⟩⟩
  · ext w
    refine (hz w).trans ⟨fun hw => ?_, fun ⟨p, hp, e⟩ => ?_⟩
    · obtain ⟨p, hp, e⟩ := hh.exists_inCollar (x := w) (by rw [hw]; exact hh.pos)
      exact ⟨p, hp.trans hw, e⟩
    · rw [← e, hh.inCollar p (by rw [show p.1.1 0 = 0 from hp]; exact hh.pos)]
      exact hp
  · ext w
    refine (ho w).trans ⟨fun hw => ?_, fun ⟨p, hp, e⟩ => ?_⟩
    · obtain ⟨p, hp, e⟩ := hh.exists_outCollar (x := w) (by linarith [hh.pos])
      exact ⟨p, by rw [mem_ofPred_eq, hp, hw, sub_self], e⟩
    · rw [← e, hh.outCollar p (by rw [show p.1.1 0 = 0 from hp]; exact hh.pos),
        show p.1.1 0 = 0 from hp, sub_zero]
  · by_cases hw : f x ∈ Ioo b (1 - b)
    · exact Ioo_subset_Icc_self (h01 hw)
    · rw [(hFout hw).eq_of_nhds]
      exact hh.mem_unitInterval x
  · obtain ⟨hxb, hxg⟩ := hFcr hx
    refine (Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq (hFin hxb)).2 ?_
    refine (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (hB.isLocalDiffeomorphAt x (hint hxb)) (Eventually.of_forall fun y => hg'.1.contMDiffAt)
      (hint hxb) BoundarylessManifold.isInteriorPoint).2 ⟨(hg'.2 _ hxg).1, hxg, fun u hu => ?_⟩
    by_contra! hv
    refine hu ((hg'.2 _ hxg).2.2.2 u fun v => ?_)
    rw [← Export.Manifold3.chartHessianB_eq_chartHessian]
    exact hv v
  · obtain ⟨hub, hug⟩ := hFcr hu
    obtain ⟨hvb, hvg⟩ := hFcr hv
    rw [(hFin hub).eq_of_nhds, (hFin hvb).eq_of_nhds] at e
    exact hB.injective (hinj ⟨hug, hO hub⟩ ⟨hvg, hO hvb⟩ e)
  · refine ⟨hb, by linarith, fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
    · have e := hh.inCollar p (hp.trans hbδ)
      show F _ = _
      rw [(hFout (fun h => by rw [e] at h; linarith [h.1])).eq_of_nhds, e]
    · have e := hh.outCollar p (hp.trans hbδ)
      show F _ = _
      rw [(hFout (fun h => by rw [e] at h; linarith [h.2])).eq_of_nhds, e]
    · show F x ∈ _
      by_cases hw : f x ∈ Ioo b (1 - b)
      · exact Ioo_subset_Icc_self (hval hw)
      rw [(hFout hw).eq_of_nhds]
      refine ⟨not_lt.1 fun hlt => hx ?_, not_lt.1 fun hlt => hx ?_⟩
      · obtain ⟨p, hp, rfl⟩ := hh.exists_inCollar (hlt.trans hbδ)
        exact Or.inl ⟨p, show p.1.1 0 < b from hp ▸ hlt, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hh.exists_outCollar (x := x) (by linarith)
        exact Or.inr ⟨p, show p.1.1 0 < b by linarith, rfl⟩
  · obtain ⟨hwb, hwg⟩ := hFcr hw
    obtain ⟨hi', χ, hχ⟩ := hi
    show Manifold.morseIndexB (𝓡∂ (m + 1)) F w = i
    rw [Manifold.morseIndex_congr_of_eventuallyEq (hFin hwb),
      Manifold.morseIndex_comp_of_isLocalDiffeomorphAt (hB.isLocalDiffeomorphAt w (hint hwb))
        hg'.1.contMDiffAt hwg (hint hwb) BoundarylessManifold.isInteriorPoint,
      Manifold.morseIndexB_eq_of_isMorseChart hi' hχ]

end FurtherProofs.DInvariant.BordismB

end
