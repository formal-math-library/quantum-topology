/-
Domains around one source and saddles of index one.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.PlanarSystem
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.RoundedFlow
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowPart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# A domain around one source and saddles of index one

In an oriented four-manifold, the sublevel of a cut that holds one source and `k` saddles of index
one fed by it, all orbits of which come from these and those staying in it end in them, is the
image of `Trisection.model k`: it is pushed along the flow onto a planar model.

## Main results

* `HandleCalculus.Trisect.exists_model_image_of_isLowSystem`
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {X : M → E4} {φ : ℝ → M → M} {f : M → ℝ} {p : M} {k : ℕ} {v : Fin k → M}

/-- The sublevel of a cut with the source and the saddles of a low system below, all orbits of
which come from and, if they stay in it, tend to these, is the image of the model. -/
theorem exists_model_image_of_isLowSystem (o : ManifoldOrientation (𝓡 4) M)
    (h : IsLowSystem X φ p v) (hf : IsFlowCut X f) (hp : f p < 0) (hv : ∀ u, f (v u) < 0)
    (hback : ∀ x, f x ≤ 0 → x ∈ lowBasin φ p v)
    (hfwd : ∀ x, (∀ t, f (φ t x) ≤ 0) →
      ∃ q ∈ insert p (range v), Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    ∃ g : E4 → M, IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | f x ≤ 0} := by
  obtain ⟨c, ε, Y, ψ, z, hconf, hinj, hY, hsub, hzero, hout, hin⟩ := Kirby.exists_planarSystem k
  have hYc : Continuous Y :=
    (contMDiff_vectorSpace_iff_contDiff.1 hY.contMDiff_field).continuous
  obtain ⟨ℓ, hℓ, hpos, hball, hneg⟩ :=
    exists_rounded_outward hconf hinj hYc hY.isFlow hout hin
  have hz0 : Rounded.height c ε ℓ 0 < 0 := hneg 0 fun η => (hzero η).1
  set R : Set E4 := {q | Rounded.height c ε ℓ q ≤ 0}
  have hRD : R ⊆ lowBasin ψ 0 z := fun q hq => hsub (hball q hq)
  have hRc : IsCompact R := (Kirby.isCompact_squeezedHollow one_pos le_rfl).of_isClosed_subset
    (isClosed_le (Rounded.contDiff_height c ε ℓ).continuous continuous_const) fun q hq => hball q hq
  have hRo : IsOpen {q | Rounded.height c ε ℓ q < 0} :=
    isOpen_lt (Rounded.contDiff_height c ε ℓ).continuous continuous_const
  obtain ⟨e, e', K, ⟨hto, hfrom, hleft, hright⟩, hDo, hloc, hloc', he0, hev, ⟨hKc, -, hKN, -⟩,
    hcomm, -⟩ := hY.exists_diffeo (m := 3) (by norm_num) h (standardOrientation 4) o
      (hRo.mem_nhds hz0)
  have hec : ∀ q ∈ lowBasin ψ 0 z, ∀ {S : Set E4}, S ∈ 𝓝 q → e '' S ∈ 𝓝 (e q) :=
    fun q hq S hS => by
      obtain ⟨P, hqP, hP⟩ := (hloc q hq).1
      have h1 := P.toOpenPartialHomeomorph.image_mem_nhds hqP
        (inter_mem hS (P.open_source.mem_nhds hqP))
      rw [hP hqP]
      refine mem_of_superset h1 ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, hw.1, hP hw.2⟩
  -- the image of the rounded hollow ball
  have hflow : ∀ {t : ℝ} {x : M}, φ (-t) (φ t x) = x := fun {t x} => h.isFlow.neg_apply t x
  have hD : IsOutwardDomain (𝓡 4) φ (e '' R) := by
    refine ⟨(hRc.image_of_continuousOn fun q hq =>
      (hloc q (hRD hq)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed, fun x hx => ?_⟩
    obtain ⟨q, hq, rfl⟩ : x ∈ e '' R := (hRc.image_of_continuousOn fun q hq =>
      (hloc q (hRD hq)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed.frontier_subset hx
    have hq0 : Rounded.height c ε ℓ q = 0 := (show Rounded.height c ε ℓ q ≤ 0 from hq).eq_or_lt
      |>.resolve_right fun hlt => hx.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset
        (hec q (hRD hq) (hRo.mem_nhds hlt)) (image_mono fun w hw =>
          show Rounded.height c ε ℓ w ≤ 0 from le_of_lt
            (show Rounded.height c ε ℓ w < 0 from hw))))
    have hqK : q ∉ K := fun hK => (show Rounded.height c ε ℓ q < 0 from hKN hK).ne hq0
    refine ⟨fun y => Rounded.height c ε ℓ (e' y),
      (Rounded.contDiff_height c ε ℓ).contMDiff.contMDiffAt.comp (e q)
        (hloc' _ (hto (hRD hq))).contMDiffAt, by simp only [hleft (hRD hq), hq0], ?_, ?_⟩
    · filter_upwards [hec q (hRD hq) (hDo.mem_nhds (hRD hq))] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      refine ⟨(Rounded.contDiff_height c ε ℓ).continuous.continuousAt.comp
        (hloc' _ (hto hw)).contMDiffAt.continuousAt, ⟨fun ⟨r, hr, he⟩ => ?_, fun hle => ?_⟩⟩
      · rw [← he, hleft (hRD hr)]; exact hr
      · rw [hleft hw] at hle; exact ⟨w, hle, rfl⟩
    · obtain ⟨d, hd, hder⟩ := hpos q hq0
      refine ⟨d, hd, hder.congr_of_eventuallyEq ?_⟩
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t q ∈ lowBasin ψ 0 z \ K :=
        ((hY.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 q
          (hY.isFlow.map_zero q)).eventually
            ((hDo.sdiff hKc.isClosed).mem_nhds ⟨hRD hq, hqK⟩)
      filter_upwards [hnear] with t ht
      have key : φ t (e q) = e (ψ t q) := by
        rcases le_total 0 t with h0 | h0
        · exact (hcomm q (hRD hq) hqK t h0).symm
        · have h1 := hcomm _ ht.1 ht.2 (-t) (neg_nonneg.2 h0)
          rw [hY.isFlow.neg_apply] at h1
          rw [h1, h.isFlow.apply_neg]
      rw [key, hleft ht.1]
  -- push it below the cut
  have hE : IsOutwardDomain (𝓡 4) φ {x | f x ≤ 0} := isOutwardDomain_sublevel hf.contMDiff
    fun x hx => by
      have hd := h.isFlow.hasDerivAt_comp (hf.contMDiff.mdifferentiable (by simp)) x 0
      rw [h.isFlow.map_zero] at hd
      exact ⟨_, hf.pos x hx, hd⟩
  have hint : ∀ {x}, f x < 0 → x ∈ interior {y | f y ≤ 0} := fun hx =>
    mem_interior.2 ⟨{y | f y < 0}, fun y (hy : f y < 0) => hy.le,
      isOpen_lt hf.contMDiff.continuous continuous_const, hx⟩
  have hfl := h.isFlow.contMDiff
  have hlimits : ∀ x ∈ e '' R, ∀ᶠ T in atBot, φ T x ∈ interior {y | f y ≤ 0} := by
    rintro _ ⟨q, hq, rfl⟩
    have key : ∀ {a}, f a < 0 → Tendsto (fun t => φ t (e q)) atBot (𝓝 a) →
        ∀ᶠ T in atBot, φ T (e q) ∈ interior {y | f y ≤ 0} := fun ha ht =>
      ht.eventually (isOpen_interior.mem_nhds (hint ha))
    exact (hto (hRD hq)).elim (key hp) fun ⟨u, hu⟩ => key (hv u) hu
  obtain ⟨T, hT⟩ : ∃ T, ∀ x ∈ e '' R, φ T x ∈ interior {y | f y ≤ 0} := by
    refine (((hRc.image_of_continuousOn fun q hq =>
      (hloc q (hRD hq)).1.contMDiffAt.continuousAt.continuousWithinAt)).induction_on
      (p := fun S => ∀ᶠ T in atBot, ∀ x ∈ S, φ T x ∈ interior {y | f y ≤ 0})
      (by simp) (fun S S' hS h' => h'.mono fun T hT x hx => hT x (hS hx))
      (fun S S' h1 h2 => by
        filter_upwards [h1, h2] with T hT hT' x hx
        exact hx.elim (hT x) (hT' x)) fun x hx => ?_).exists
    obtain ⟨t, ht⟩ := (hlimits x hx).exists
    refine ⟨{y | φ t y ∈ interior {y | f y ≤ 0}}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_interior.preimage (h.isFlow.contMDiff_time t).continuous).mem_nhds ht), ?_⟩
    filter_upwards [eventually_lt_atBot t] with s hs y hy
    exact hE.flow_mem_interior_of_lt hfl h.isFlow.map_zero h.isFlow.map_add
      (interior_subset hy) hs
  have himg : φ T '' (e '' R) = φ (-T) ⁻¹' (e '' R) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ by rw [mem_preimage, hflow]; exact hy,
      fun hx => ⟨_, hx, h.isFlow.apply_neg T x⟩⟩
  have hc : Continuous (φ (-T)) := (h.isFlow.contMDiff_time (-T)).continuous
  have hD' : IsOutwardDomain (𝓡 4) φ (φ T '' (e '' R)) := by
    rw [himg]
    refine ⟨hD.isClosed.preimage hc, fun x hx => ?_⟩
    obtain ⟨g, hg, hg0, hgD, d, hd, hder⟩ :=
      hD.exists_defining _ (hc.frontier_preimage_subset _ hx)
    refine ⟨g ∘ φ (-T), hg.comp x (h.isFlow.contMDiff_time (-T) x), hg0,
      ((hc.tendsto x).eventually hgD).mono fun y hy =>
        ⟨hy.1.comp hc.continuousAt, hy.2⟩, d, hd, hder.congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)⟩
    simp only [Function.comp_apply, ← h.isFlow.map_add, add_comm]
  have hzeros : ∀ q ∈ insert p (range v), q ∈ interior (φ T '' (e '' R)) := fun q hq => by
    obtain ⟨w, hwD, hw0, rfl, hwfix⟩ : ∃ w ∈ lowBasin ψ 0 z, Rounded.height c ε ℓ w < 0 ∧
        e w = q ∧ φ T (e w) = e w := by
      rcases hq with rfl | ⟨u, rfl⟩
      · exact ⟨0, .inl hY.tendsto_source, hz0, he0, by rw [he0, h.flow_source]⟩
      · exact ⟨z u, .inr ⟨u, by simp only [hY.flow_saddle]; exact tendsto_const_nhds⟩,
          hneg _ fun η => (hzero η).2 u, hev u, by rw [hev, h.flow_saddle]⟩
    rw [himg, mem_interior_iff_mem_nhds]
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [← hwfix, hflow]
    exact mem_of_superset (hec w hwD (hRo.mem_nhds hw0)) (image_mono fun w' hw' =>
      show Rounded.height c ε ℓ w' ≤ 0 from le_of_lt (show Rounded.height c ε ℓ w' < 0 from hw'))
  obtain ⟨G, hGs, hGi, -⟩ := hD'.exists_partialDiffeomorph hfl h.isFlow.map_zero h.isFlow.map_add
    hE (by rintro _ ⟨x, hx, rfl⟩; exact hT x hx)
    (fun x hx => by
      have key : ∀ {q}, q ∈ insert p (range v) → Tendsto (fun t => φ t x) atBot (𝓝 q) →
          ∃ t, φ t x ∈ interior (φ T '' (e '' R)) := fun hq ht =>
        (ht.eventually (isOpen_interior.mem_nhds (hzeros _ hq))).exists
      exact (hback x hx).elim (key (mem_insert _ _)) fun ⟨u, hu⟩ =>
        key (mem_insert_of_mem _ (mem_range_self u)) hu)
    fun x hx => by
      by_contra! hstay
      obtain ⟨q, hq, ht⟩ := hfwd x hstay
      obtain ⟨s, hs, hs0⟩ := ((ht.eventually (isOpen_interior.mem_nhds (hzeros q hq))).and
        (eventually_gt_atTop (0 : ℝ))).exists
      have hin0 := hD'.flow_mem_interior_of_lt hfl h.isFlow.map_zero h.isFlow.map_add
        (interior_subset hs) hs0
      rw [h.isFlow.map_zero] at hin0
      exact hx.2 hin0
  obtain ⟨-, hε, hlt, hsep⟩ := hconf
  obtain ⟨Ψ, hΨ, -⟩ := Rounded.exists_diffeomorph hε hinj (fun i => hlt _ (mem_range_self i))
    (fun i j hij => hsep _ (mem_range_self i) _ (mem_range_self j) fun h' => hij (hinj h')) hℓ
  have hΨR : ∀ q ∈ Trisection.model k, Ψ q ∈ R := fun q hq => hΨ.subset (mem_image_of_mem Ψ hq)
  have hφD : ∀ q ∈ Trisection.model k, φ T (e (Ψ q)) ∈ G.source := fun q hq =>
    hGs (mem_image_of_mem _ (mem_image_of_mem _ (hΨR q hq)))
  refine ⟨fun q => G (φ T (e (Ψ q))), fun q => ?_, fun q hq r hr he => ?_, ?_⟩
  · exact (((Ψ.isLocalDiffeomorph q.1).comp (K := 𝓡 4) (P := M) (g := e)
      (hg := (hloc _ (hRD (hΨR q.1 q.2))).1)).comp (K := 𝓡 4) (P := M) (g := φ T)
        (hg := h.isFlow.isLocalDiffeomorph_time T _)).comp (K := 𝓡 4) (P := M) (g := G)
          (hg := ⟨G, hφD q.1 q.2, fun _ _ => rfl⟩)
  · have h1 := G.toOpenPartialHomeomorph.injOn (hφD q hq) (hφD r hr) he
    have h2 : e (Ψ q) = e (Ψ r) := by
      have := congrArg (φ (-T)) h1
      rwa [hflow, hflow] at this
    exact Ψ.injective (hleft.injOn (hRD (hΨR q hq)) (hRD (hΨR r hr)) h2)
  · rw [← hGi]
    have hR : Ψ '' Trisection.model k = R := hΨ
    simp only [← hR, image_image]

end HandleCalculus.Trisect

end
