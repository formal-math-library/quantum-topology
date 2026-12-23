/-
Handleslides do not change the compression body.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.IsotopyStep
import Canon.Lemmas.FurtherNotions.CompressionBody.Slide
import Canon.Lemmas.Sutured.Slides.Realise.PlanarReparam
import Canon.Lemmas.Sutured.Slides.Realise.SlideChart

/-!
# Handleslides and compression bodies

A handleslide replaces one boundary circle of a pair of pants by another one, and the third
boundary circle is one over which the circle slides.  The cap of this one closes the pair of pants
to a ring, across which there is an isotopy, and so the compression bodies are equivalent.

## Main results

* `FurtherNotions.CompressionBody.isEquivalent_of_isSmoothHandleslide`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

universe u

/-- A thin round shell in an open set that contains its middle circle. -/
theorem exists_shell {N : Set ℂ} (hN : IsOpen N) {o : ℂ} {R : ℝ} (hR : 0 < R)
    (h : sphere o R ⊆ N) :
    ∃ b : Circle × ℝ → ℂ, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ b ∧ Injective b ∧
      (∀ p, b p ∈ N) ∧ range (fun u => b (u, 0)) = sphere o R := by
  obtain ⟨δ₁, hδ₁, hδN⟩ := (isCompact_sphere o R).exists_cthickening_subset_open hN h
  obtain ⟨f, hf, hfd, hf0, hfm, hfb⟩ :=
    Sutured.Slides.exists_squashedRadius R (lt_min hδ₁ (half_pos hR))
  have hfp : ∀ t, 0 < f t := fun t => by
    linarith [(hfb t).1, min_le_right δ₁ (R / 2)]
  refine ⟨Manifold.shellMap o f, Manifold.isLocalDiffeomorph_shellMap hf hfp fun t => (hfd t).ne',
    Manifold.injective_shellMap hfm.injective hfp, fun p => ?_, ?_⟩
  · refine hδN (mem_cthickening_of_dist_le _ (o + R * p.1) _ _ ?_ ?_)
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hR.le]
    · rw [dist_eq_norm, Manifold.shellMap,
        show o + ((f p.2 : ℝ) : ℂ) * p.1 - (o + R * p.1) = ((f p.2 - R : ℝ) : ℂ) * p.1 by
          push_cast; ring,
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 ⟨by linarith [(hfb p.2).1], by linarith [(hfb p.2).2]⟩).trans
        (min_le_left _ _)
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      rw [mem_sphere_iff_norm, Manifold.norm_shellMap_sub (hfp _).le, hf0]
    · intro hz
      rw [mem_sphere_iff_norm] at hz
      have hz0 : z - o ≠ 0 := norm_pos_iff.1 (hz ▸ hR)
      refine ⟨PlanarDomain.dir (z - o), ?_⟩
      have := PlanarDomain.norm_mul_dir hz0
      rw [hz] at this
      show o + ((f 0 : ℝ) : ℂ) * PlanarDomain.dir (z - o) = z
      rw [hf0, this, add_sub_cancel]

section Tubes

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a : Circle × ℝ → X}

/-- A tube in other coordinates. -/
private theorem tube_comp (ha : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ a)
    (hai : Injective a) {c : Circle → Circle} (hc : c = id ∨ c = fun u => u⁻¹) {f : ℝ → ℝ}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) (hfi : Injective f) (hf0 : f 0 = 0) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun p : Circle × ℝ => a (c p.1, f p.2)) ∧
      Injective (fun p : Circle × ℝ => a (c p.1, f p.2)) ∧
      (range fun u => a (c u, f 0)) = range fun u => a (u, 0) := by
  obtain ⟨d, hd⟩ : ∃ d : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, ∀ u, d u = c u := by
    rcases hc with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩
    · exact ⟨⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩, fun _ => rfl⟩
  obtain rfl : ⇑d = c := funext hd
  refine ⟨fun p => ((d.isLocalDiffeomorph p.1).prodMap (hf p.2)).comp 𝓘(ℝ, ℂ) X (ha _),
    hai.comp (d.injective.prodMap hfi), ?_⟩
  rw [hf0]
  exact d.surjective.range_comp fun u => a (u, 0)

/-- A tube of a circle in a given neighbourhood. -/
private theorem exists_tube_subset (ha : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ a)
    (hai : Injective a) {N : Set X} (hN : IsOpen N) (h : ∀ u, a (u, 0) ∈ N) :
    ∃ a' : Circle × ℝ → X, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ a' ∧ Injective a' ∧
      range a' ⊆ N ∧ range a' ⊆ range a ∧ (range fun u => a' (u, 0)) = range fun u => a (u, 0) := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ u ∈ (univ : Set Circle), a (u, x) ∈ N :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      ((ha.contMDiff.continuous.comp continuous_swap).tendsto ((0 : ℝ), u)).eventually
        (hN.mem_nhds (h u))
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨f, hf, hfd, hf0, hfm, hfb⟩ := Sutured.Slides.exists_squashedRadius 0 hr
  have hfl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun x =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun y => hf.contDiffAt)
      (hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt
      ⟨fun y z hyz => mul_right_cancel₀ (hfd x).ne' (by simpa using hyz), fun y =>
        ⟨y / deriv f x, by simp [div_mul_cancel₀ _ (hfd x).ne']⟩⟩
  obtain ⟨h1, h2, h3⟩ := tube_comp ha hai (Or.inl rfl) hfl hfm.injective hf0
  refine ⟨_, h1, h2, ?_, ?_, h3⟩
  · rintro _ ⟨p, rfl⟩
    refine hrN ?_ p.1 (mem_univ _)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [(hfb p.2).1], by linarith [(hfb p.2).2]⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_range_self _

/-- One tube replaced. -/
private theorem isTubeFamily_update {ι : Type*} [DecidableEq ι] {δ : ι → Circle → X}
    {t : ι → Circle × ℝ → X} (h : IsTubeFamily δ t) {i : ι}
    (ha : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ a) (hai : Injective a)
    (hat : range a ⊆ range (t i)) (ha0 : (range fun u => a (u, 0)) = range fun u => t i (u, 0)) :
    IsTubeFamily δ (update t i a) := by
  have hr : ∀ l, range (update t i a l) ⊆ range (t l) := fun l => by
    rcases eq_or_ne l i with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]
  refine ⟨fun l => ?_, fun l => ?_, fun l k hlk => (h.disjoint hlk).mono (hr l) (hr k),
    fun l => ?_⟩ <;> rcases eq_or_ne l i with rfl | hl
  · rwa [update_self]
  · rw [update_of_ne hl]
    exact h.isLocalDiffeomorph l
  · rwa [update_self]
  · rw [update_of_ne hl]
    exact h.injective l
  · rw [update_self]
    exact ha0.trans (h.range_core l)
  · rw [update_of_ne hl]
    exact h.range_core l

end Tubes

/-- **Handleslides do not change the compression body.** -/
theorem CompressionBody.isEquivalent_of_isSmoothHandleslide {X : Type u} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [SigmaCompactSpace X] {n m : ℕ}
    {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X} (C : CompressionBody γ)
    (C' : CompressionBody γ') (h : FloerAnalysis.IsSmoothHandleslide ∅ γ γ') :
    C.IsEquivalent C' := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨τ, i, j, hij, hl, U, P₀, hU₀, hsub, hinj₀, hP₀, hPd₀, -, hdis, hbd⟩ := h
  obtain ⟨U', P, o, w, R, r, hU, hinj, hP, hPd, hr, hwo, hball, hTU, hTZ, hA, hBC⟩ :=
    Sutured.Slides.exists_slideChart (Z := ⋃ l : {l // l ≠ i ∧ l ≠ j}, range (γ l)) hU₀ hsub hinj₀
      hP₀ hPd₀ hbd (disjoint_iUnion_right.2 fun l => hdis l l.2.1 l.2.2)
  have hT := C.isTubeFamily
  have hcore : ∀ l, IsCompact (range (γ l)) := fun l => by
    rw [← hT.range_core]
    exact isCompact_range ((hT.isLocalDiffeomorph l).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  -- the pair of pants away from the circle over which the other one slides
  have hTγ : ∀ z, ‖z - o‖ ≤ R → 1 / 4 < ‖z‖ → r ≤ ‖z - w‖ → ∀ l : {l // l ≠ j},
      P z ∉ range (γ l) := by
    rintro z h1 h2 h3 ⟨l, hlj⟩ hz
    rcases eq_or_ne l i with rfl | hli
    · rw [show range (γ l) = _ from hA.symm] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      rw [mem_sphere_zero_iff_norm] at hy
      have hyT := hball y (by rw [hy]; norm_num)
      rw [hinj (hTU ⟨hyT.1.le, hy.ge, hyT.2.le⟩) (hTU ⟨h1, h2.le, h3⟩) hyz] at hy
      exact h2.ne' hy
    · exact disjoint_left.1 hTZ ⟨z, ⟨h1, h2.le, h3⟩, rfl⟩ (mem_iUnion.2 ⟨⟨l, hli, hlj⟩, hz⟩)
  have hS : ∀ z ∈ sphere o R ∪ sphere w r, ‖z - o‖ ≤ R ∧ 1 / 2 < ‖z‖ ∧ r ≤ ‖z - w‖ := by
    intro z hz
    have h1 : 1 / 2 < ‖z‖ := by
      by_contra h
      rcases hz with hz | hz <;> rw [mem_sphere_iff_norm] at hz
      · exact (hball z (not_lt.1 h)).1.ne hz
      · exact (hball z (not_lt.1 h)).2.ne' hz
    have h2 : z - o = z - w + (w - o) := by ring
    rcases hz with hz | hz <;> rw [mem_sphere_iff_norm] at hz
    · have := norm_add_le (z - w) (w - o)
      rw [← h2] at this
      exact ⟨hz.le, h1, by linarith⟩
    · have := norm_add_le (z - w) (w - o)
      rw [← h2] at this
      exact ⟨by linarith, h1, hz.ge⟩
  -- disjoint neighbourhoods of the circles that stay and of those that change
  have hK₁ : IsCompact (⋃ l : {l // l ≠ j}, range (γ l)) := isCompact_iUnion fun l => hcore l
  have hK₂ : IsCompact (P '' (sphere o R ∪ sphere w r)) :=
    ((isCompact_sphere o R).union (isCompact_sphere w r)).image_of_continuousOn
      (hP.continuousOn.mono fun z hz =>
        hTU ⟨(hS z hz).1, by linarith [(hS z hz).2.1], (hS z hz).2.2⟩)
  obtain ⟨O₁, O₂, hO₁, hO₂, hKO₁, hKO₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact hK₁ hK₂ (by
    rw [disjoint_left]
    rintro _ hx ⟨z, hz, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    exact hTγ z (hS z hz).1 (by linarith [(hS z hz).2.1]) (hS z hz).2.2 l hl)
  -- tubes of the circles that stay
  choose a ha hai haO haC ha0 using fun l : {l // l ≠ j} =>
    exists_tube_subset (hT.isLocalDiffeomorph l) (hT.injective l) hO₁ fun u =>
      hKO₁ (mem_iUnion.2 ⟨l, hT.range_core l ▸ mem_range_self u⟩)
  have hta : IsTubeFamily (fun l : {l // l ≠ j} => γ l) a := ⟨ha, hai, fun l k hlk =>
    (hT.disjoint (Subtype.val_injective.ne hlk)).mono (haC l) (haC k),
    fun l => (ha0 l).trans (hT.range_core l)⟩
  set i₀ : {l // l ≠ j} := ⟨i, hij⟩
  -- the pair of pants ends in the tube of the circle over which the other one slides
  obtain ⟨F, G, c, s, hc, hs, hF, hG, hFm, hGm, hGF, hFG, hFid, ε, hε, hFe⟩ :=
    Sutured.Slides.exists_planarReparam (w := 0) (r₀ := 1 / 4) (by norm_num) hU (R := 1 / 2)
      (by norm_num) (fun z h1 h2 => by
        rw [sub_zero] at h1 h2
        exact hTU ⟨(hball z h2).1.le, h1, (hball z h2).2.le⟩) hinj hP hPd (ha i₀) (hai i₀)
      fun u => by
        have h1 : P (0 + ((1 / 4 : ℝ) : ℂ) * u) ∈ range (γ i) := by
          rw [← hA]
          refine mem_image_of_mem P ?_
          rw [mem_sphere_zero_iff_norm, zero_add, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_of_nonneg (by norm_num)]
        rw [← hta.range_core i₀] at h1
        obtain ⟨v, hv⟩ := h1
        exact ⟨v, hv.symm⟩
  simp only [zero_add, sub_zero] at hFe hFid hFm hG hGm hFG
  have hs1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_mul] at hs1; exact zero_ne_one hs1
  have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x => s * x := fun x =>
    have hcd : ContDiff ℝ ∞ fun x : ℝ => s * x := contDiff_const.mul contDiff_id
    have hinv : ∀ y ∈ (univ : Set ℝ), s * (s * y) = y := fun y _ => by
      rw [← mul_assoc, hs1, one_mul]
    isLocalDiffeomorphAt_of_invOn isOpen_univ isOpen_univ hcd.contMDiff.contMDiffOn
      hcd.contMDiff.contMDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _) ⟨hinv, hinv⟩ (mem_univ x)
  obtain ⟨hb₁, hb₂, hb₃⟩ := tube_comp (ha i₀) (hai i₀) hc hsl (mul_right_injective₀ hs0)
    (mul_zero s)
  set a' := update a i₀ fun p => a i₀ (c p.1, s * p.2)
  have ht : IsTubeFamily (fun l : {l // l ≠ j} => γ l) a' :=
    isTubeFamily_update hta hb₁ hb₂ (range_comp_subset_range _ (a i₀)) hb₃
  -- the pair of pants with the hole filled
  set K₁ : Set X := ⋃ l : {l // l ≠ j}, range (γ l)
  have hN₁ : IsOpen (U' ∩ P ⁻¹' K₁ᶜ) :=
    hP.continuousOn.isOpen_inter_preimage hU hK₁.isClosed.isOpen_compl
  set V : Set ℂ := ball 0 ε ∪ {0}ᶜ ∩ F ⁻¹' (U' ∩ P ⁻¹' K₁ᶜ)
  have hV : IsOpen V := isOpen_ball.union
    (hF.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hN₁)
  have hVF : ∀ z ∈ V, z ≠ 0 → F z ∈ U' ∩ P ⁻¹' K₁ᶜ := by
    rintro z (hz | hz) hz0
    · rw [mem_ball_zero_iff] at hz
      obtain ⟨h1, h2⟩ := hFe (PlanarDomain.dir z) ‖z‖ (norm_pos_iff.2 hz0) hz
      rw [PlanarDomain.norm_mul_dir hz0] at h1 h2
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      rw [h2, ← hta.range_core l] at hl
      obtain ⟨u, hu⟩ := hl
      obtain rfl : l = i₀ := by
        by_contra hli
        exact disjoint_left.1 (hta.disjoint hli) ⟨_, hu⟩ (mem_range_self _)
      exact mul_ne_zero hs0 (norm_ne_zero_iff.2 hz0) (congrArg Prod.snd (hai _ hu)).symm
    · exact hz.2
  have hPN : ∀ z, ‖z - o‖ ≤ R → 1 / 4 < ‖z‖ → r ≤ ‖z - w‖ → z ∈ U' ∩ P ⁻¹' K₁ᶜ :=
    fun z h1 h2 h3 => ⟨hTU ⟨h1, h2.le, h3⟩, fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact hTγ z h1 h2 h3 l hl⟩
  have hTV : {z | ‖z - o‖ ≤ R ∧ r ≤ ‖z - w‖} ⊆ V := by
    rintro z ⟨h1, h2⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (mem_ball_self hε)
    refine Or.inr ⟨hz0, ?_⟩
    rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
    · rw [mem_preimage, hFid z hz]
      exact hPN z h1 (by linarith) h2
    · have hF1 : 1 / 4 < ‖F z‖ := hFm hz0
      have hF2 : ‖F z‖ < 1 / 2 := by
        by_contra h
        have hF0 : F z ≠ 0 := norm_pos_iff.1 (by linarith)
        have := hGF.injOn hF0 hz0 (hFid _ (not_lt.1 h))
        rw [this] at h
        exact h hz
      exact hPN _ (hball _ hF2.le).1.le hF1 (hball _ hF2.le).2.le
  obtain ⟨L, hL, hLV, Φ, hΦ⟩ := Sutured.Slides.exists_nestedIsotopy (X := ℂ) (Q := id) isOpen_univ
    (injOn_id _) contMDiffOn_id (fun z _ => by rw [mfderiv_id]; exact injective_id) hr hwo
    (subset_univ _) hV (by rwa [image_id])
  rw [image_id, image_id] at hΦ
  have hD : IsIsotopyOn L Φ.map :=
    ⟨Φ.contMDiff_map, Φ.contMDiff_symm, Φ.map_zero, fun s x hx => Φ.map_eq_self s x hx⟩
  -- the pair of pants with the hole filled, as a map into the surface
  have hPl : ∀ z ∈ U', IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z := fun z hz => by
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => hP.contMDiffAt (hU.mem_nhds hy))
      ⟨hPd z hz, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := D.toLinearMap) rfl).1 (hPd z hz)⟩
  have hFl : ∀ z, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z := fun z hz =>
    isLocalDiffeomorphAt_of_invOn isOpen_compl_singleton
      (isOpen_lt continuous_const continuous_norm) hF hG hFm hGm ⟨hGF, hFG⟩ hz
  have hQ : ∀ z ∈ V, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P ∘ F) z :=
    fun z hz hz0 => (hFl z hz0).comp 𝓘(ℝ, ℂ) X (hPl _ (hVF z hz hz0).1)
  have hQi : InjOn (P ∘ F) (V \ {0}) := fun z hz y hy h =>
    hGF.injOn hz.2 hy.2 (hinj (hVF z hz.1 hz.2).1 (hVF y hy.1 hy.2).1 h)
  -- a thin shell about the circle that moves
  have hN₀ : IsOpen ((V ∩ {z | 1 / 2 < ‖z‖}) ∩ P ∘ F ⁻¹' O₂) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hQ z hz.1 fun h => by
      have := hz.2
      rw [h, mem_ofPred_eq, norm_zero] at this
      norm_num at this).contMDiffAt.continuousAt.continuousWithinAt)
      (hV.inter (isOpen_lt continuous_const continuous_norm)) hO₂
  have hPF : ∀ z ∈ sphere o R ∪ sphere w r, (P ∘ F) z = P z := fun z hz =>
    congrArg P (hFid z (hS z hz).2.1.le)
  have hSN : ∀ z ∈ sphere o R ∪ sphere w r, z ∈ (V ∩ {z | 1 / 2 < ‖z‖}) ∩ P ∘ F ⁻¹' O₂ :=
    fun z hz => ⟨⟨hTV ⟨(hS z hz).1, (hS z hz).2.2⟩, (hS z hz).2.1⟩, by
      rw [mem_preimage, hPF z hz]
      exact hKO₂ (mem_image_of_mem P hz)⟩
  obtain ⟨b, hb, hbi, hbN, hb0⟩ := exists_shell
    (hN₀.inter (hN₀.preimage (Φ.map 1).continuous)) (o := o) (R := R)
    (by linarith [norm_nonneg (w - o)]) fun z hz => ⟨hSN z (Or.inl hz), hSN _ (Or.inr (by
      rw [← hΦ]
      exact mem_image_of_mem _ hz))⟩
  have ha' : ∀ l, range (a' l) ⊆ O₁ := fun l => by
    rcases eq_or_ne l i₀ with rfl | hl
    · rw [show a' i₀ = _ from update_self _ _ _]
      exact (range_comp_subset_range _ (a i₀)).trans (haO i₀)
    · rw [show a' l = _ from update_of_ne hl _ _]
      exact haO l
  have hO₂t : ∀ {z}, z ∈ (V ∩ {z | 1 / 2 < ‖z‖}) ∩ P ∘ F ⁻¹' O₂ →
      z ∈ V ∧ 1 / 2 ≤ ‖z‖ ∧ ∀ l, (P ∘ F) z ∉ range (a' l) :=
    fun hz => ⟨hz.1.1, hz.1.2.le, fun l h => disjoint_left.1 hO (ha' l h) hz.2⟩
  obtain ⟨B, B', hBB'⟩ := ht.exists_isEquivalent (i := i₀) hV hQ hQi
    (fun z hz hz0 l h => (hVF z hz hz0).2 (mem_iUnion.2 ⟨l, h⟩)) hε
    (fun u r h1 h2 => by
      rw [show a' i₀ = _ from update_self _ _ _]
      exact (hFe u r h1 h2).2) hL hLV hD hb hbi (fun p => hO₂t (hbN p).1) fun p => hO₂t (hbN p).2
  -- the circles of the two bodies
  have hB : (range fun u => (P ∘ F) (b (u, 0))) = P '' sphere o R := by
    rw [range_comp' (P ∘ F), hb0]
    exact image_congr fun z hz => hPF z (Or.inl hz)
  have hB' : (range fun u => (P ∘ F) (Φ.map 1 (b (u, 0)))) = P '' sphere w r := by
    rw [range_comp' (P ∘ F), range_comp' (Φ.map 1), hb0, hΦ]
    exact image_congr fun z hz => hPF z (Or.inr hz)
  -- bodies of the old and of the new circles
  have key : ∀ {b : Circle → X} (B : CompressionBody fun o : Option {l // l ≠ j} =>
      o.elim b fun l => γ l), (range b = range (γ j) → B.IsEquivalent C) ∧
        (range b = range (γ' (τ j)) → B.IsEquivalent C') := fun B =>
    ⟨fun h => isEquivalent_of_range_eq B C (Equiv.optionSubtypeNe j) (by
        rintro (_ | l)
        exacts [h, rfl]),
      fun h => isEquivalent_of_range_eq B C' ((Equiv.optionSubtypeNe j).trans τ) (by
        rintro (_ | l)
        exacts [h, (hl l l.2).symm])⟩
  rcases pair_eq_pair_iff.1 hBC with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ((key B).1 (hB.trans h1)).symm.trans (hBB'.trans ((key B').2 (hB'.trans h2)))
  · exact ((key B').1 (hB'.trans h2)).symm.trans (hBB'.symm.trans ((key B).2 (hB.trans h1)))

end FurtherNotions

end
