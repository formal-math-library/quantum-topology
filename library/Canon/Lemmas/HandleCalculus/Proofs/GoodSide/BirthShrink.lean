/-
Moving a birth off a closed set into a small ball.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthMove
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Uniqueness

/-!
# Births off a good domain are moved off it

The contraction of an inserted birth towards a nearby point changes the function only in the chart
of the birth. If that chart misses a good domain, all the members of the path keep the germ of the
domain, so the good sides are moved into each other off the domain.

## Main results

* `HandleCalculus.exists_shrink_path`: the path of the contraction;
* `HandleCalculus.IsGoodDomain.exists_shrink`: the birth moved off the domain.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Canon.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- An inserted birth is moved into any neighbourhood of any point near the centre, and centred
there, along a path of Morse functions which are the function without birth outside the chart and
stay within `92` times the scale of it. -/
theorem exists_shrink_path {G G' : M → ℝ} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Space}
    (h : IsBirth G G' s s' a c ψ) (hG : IsMorseFunction (𝓡 3) G) {p : M} (hp : p ∈ ψ.source)
    (hpb : ‖ψ p‖ < 1) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ (F : ℝ → M → ℝ) (ψ' : OpenPartialHomeomorph M Space) (a' c' : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F) ∧
      (∀ t, IsMorseFunction (𝓡 3) (F t)) ∧ (∀ t, ∀ x ∉ ψ.source, F t =ᶠ[𝓝 x] G) ∧
      (∀ t x, |F t x - G x| ≤ 92 * a) ∧
      F 0 = G' ∧ IsBirth G (F 1) s s' a' c' ψ' ∧ ψ'.source ⊆ ψ.source ∩ W ∧ ψ'.symm 0 = p ∧
      (0 : Space) ∈ ψ'.target := by
  set q₀ := flatCoord s s' (ψ p)
  set O := ψ.target ∩ ψ.symm ⁻¹' interior W
  have hO : O ∈ 𝓝 (ψ p) := by
    refine (ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨ψ.map_source hp, ?_⟩
    rw [mem_preimage, ψ.left_inv hp]
    exact mem_interior_iff_mem_nhds.2 hW
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space) 128,
      (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ O :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ O) fun z _ => by
      have hc : Continuous fun w : ℝ × Space =>
          (flatCoord s s').symm (w.1 • flatCoord s s' w.2 + q₀) := by
        fun_prop
      refine (hc.tendsto (0, z)).eventually
        (?_ : O ∈ 𝓝 ((flatCoord s s').symm ((0 : ℝ) • flatCoord s s' z + q₀)))
      simpa [q₀] using hO
  obtain ⟨k₁, ⟨hk₁O', hk₁h⟩, hk₁⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hk₁ : 0 < k₁ := hk₁
  have hk₁l : k₁ ≤ 1 := by linarith
  set q := (1 - k₁)⁻¹ • q₀
  have hq : q ∈ shrinkBox := smul_flatCoord_mem_shrinkBox h.sq h.sq' hpb.le (by
    rw [abs_inv, abs_of_pos (by linarith : 0 < 1 - k₁), inv_le_comm₀ (by linarith) two_pos]
    linarith)
  have hcontract : ∀ z, contract s s' q k₁ z = (flatCoord s s').symm (k₁ • flatCoord s s' z + q₀) :=
    fun z => by
    rw [contract, smul_smul, mul_inv_cancel₀ (by linarith : (1 - k₁) ≠ 0), one_smul]
  have hk₁O : ∀ z ∈ closedBall (0 : Space) 128, contract s s' q k₁ z ∈ O := fun z hz =>
    (hcontract z).symm ▸ hk₁O' z hz
  set k : ℝ → ℝ := fun t => 1 - smoothTransition t * (1 - k₁)
  have hk0 : ∀ t, 0 < k t := fun t => by
    simp only [k]
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [smoothTransition.nonneg t]
  set F : ℝ → M → ℝ := fun t x => G x + ψ.source.indicator (fun x => bump s s' a q (k t) (ψ x)) x
  obtain ⟨hF, hout⟩ := contMDiff_shrinkFamily h.sq h.sq' h.mem_atlas h.closedBall_subset hG.1 hq
    (show ContDiff ℝ ∞ k from
      contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const)) hk0 hk1 (a := a)
  have hoff : ∀ t, ∀ x ∉ ψ.source, F t =ᶠ[𝓝 x] G := fun t x hx =>
    (hout t x hx).mono fun x' hx' => by simp [F, hx']
  have heq : ∀ t, ∀ x ∈ ψ.source, F t x =
      a * k t * height s s' 0 (dilate s s' q (k t) (ψ x)) + (c + a * (1 - k t) * q 0) :=
    fun t x hx => by
    simp only [F, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx]
    field_simp [(hk0 t).ne']
    ring
  have hatlas : ∀ {e : OpenPartialHomeomorph M Space} {r : ℝ} (hr : r ≠ 0),
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      e.transHomeomorph (dilation s s' q hr) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    fun {e r} hr he => transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').sub contDiff_const).const_smul r⁻¹))
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').const_smul r).add contDiff_const))
  have hm : ∀ t, IsMorseFunction (𝓡 3) (F t) := fun t =>
    isMorseFunction_of_height h.sq h.sq' (mul_pos h.scale_pos (hk0 t)).ne'
      (hatlas (hk0 t).ne' h.mem_atlas) (hF.comp (contMDiff_const.prodMk contMDiff_id)) hG
      (fun x hx => heq t x hx) (hoff t)
  have hdiff : ∀ y : Space, |height s s' 0 y - flat s s' y| ≤ 92 := fun y => by
    by_cases hy : 2048 ≤ ‖y‖ ^ 2
    · simp [height_zero_eq_flat s s' hy]
    · have h0 : |y 0| ≤ 46 := (PiLp.norm_apply_le y 0).trans (by nlinarith [norm_nonneg y])
      have e : height s s' 0 y - flat s s' y = -(2 * cutoff y * y 0) := by
        simp [height, flat, coeff]
        ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith [(cutoff_mem_Icc y).1])]
      nlinarith [(cutoff_mem_Icc y).1, (cutoff_mem_Icc y).2, abs_nonneg (y 0)]
  have hsmall : ∀ t x, |F t x - G x| ≤ 92 * a := fun t x => by
    simp only [F, add_sub_cancel_left]
    by_cases hx : x ∈ ψ.source
    · rw [indicator_of_mem hx, bump, abs_mul, abs_of_pos (mul_pos h.scale_pos (hk0 t))]
      calc a * k t * |height s s' 0 (dilate s s' q (k t) (ψ x)) -
            flat s s' (dilate s s' q (k t) (ψ x))| ≤ a * 1 * 92 := by
              gcongr
              exacts [mul_nonneg h.scale_pos.le zero_le_one, h.scale_pos.le, hk1 t, hdiff _]
        _ = 92 * a := by ring
    · rw [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg (by norm_num) h.scale_pos.le
  have hF0 : F 0 = G' := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, smoothTransition.zero, dilate_one]
    · simp [F, hx, h.eq_outside x hx]
  have hkone : k 1 = k₁ := by simp [k, smoothTransition.one]
  set ψ' := (ψ.restr (interior W)).transHomeomorph (dilation s s' q (k := k₁) hk₁.ne')
  have hsrc : ψ'.source = ψ.source ∩ interior W := ψ.restr_source' _ isOpen_interior
  refine ⟨F, ψ', a * k₁, c + a * (1 - k₁) * q 0, hF, hm, hoff, hsmall, hF0,
    ⟨h.sq, h.sq', mul_pos h.scale_pos hk₁,
      hatlas _ (restr_mem_maximalAtlas _ h.mem_atlas isOpen_interior), fun z hz => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hsrc.subset.trans (inter_subset_inter_right _ interior_subset), ?_, ?_⟩
  · change contract s s' q k₁ z ∈ (ψ.restr (interior W)).target
    simpa [O] using hk₁O z hz
  · rw [hsrc] at hx
    change G x = a * k₁ * flat s s' (dilate s s' q k₁ (ψ x)) + (c + a * (1 - k₁) * q 0)
    rw [flat_dilate, h.eq_flat x hx.1]
    field_simp [hk₁.ne']
    ring
  · rw [hsrc] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc] at hx
    simp only [F, hkone, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    have h46 := (flatCoord_mem_of_bump_ne_zero h.sq h.sq' hq hk₁ hk₁l hb).1
    have := hk₁O _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk₁.ne',
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply] at this
    exact hx ⟨hxs, by simpa [ψ.left_inv hxs] using this.2⟩
  · change ψ.symm (contract s s' q k₁ 0) = p
    rw [hcontract, flatCoord_zero, smul_zero, zero_add, Homeomorph.symm_apply_apply, ψ.left_inv hp]
  · change contract s s' q k₁ 0 ∈ (ψ.restr (interior W)).target
    simpa [O] using hk₁O 0 (mem_closedBall_self (by norm_num))

variable [CompactSpace M] {g : M → ℝ} {N : Set M}

/-- A birth inserted off a good domain is moved near any point near its centre without changing
the good sides but by flows off the domain. -/
theorem IsGoodDomain.exists_shrink (hg : IsGoodDomain g N) {G G' : M → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M Space} (h : IsBirth G G' s s' a c ψ)
    (hG : IsMorseFunction (𝓡 3) G) (hGg : ∀ x ∈ N, G =ᶠ[𝓝 x] g) (hψ : Disjoint ψ.source N)
    {p : M} (hp : p ∈ ψ.source) (hpb : ‖ψ p‖ < 1) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ ψ' a' c' G'', IsBirth G G'' s s' a' c' ψ' ∧ ψ'.source ⊆ ψ.source ∩ W ∧ ψ'.symm 0 = p ∧
      (0 : Space) ∈ ψ'.target ∧ IsMorseFunction (𝓡 3) G'' ∧ (∀ x ∈ N, G'' =ᶠ[𝓝 x] g) ∧
      ∀ U V, IsSplittingSet G' U → IsSplittingSet G'' V → N ⊆ U → N ⊆ V →
        IsFlowMovableOff 3 N U V := by
  obtain ⟨F, ψ', a', c', hF, hm, hoff, -, hF0, hb, hsub, hctr, h0⟩ :=
    exists_shrink_path h hG hp hpb hW
  have hgerm : ∀ t, ∀ x ∈ N, F t =ᶠ[𝓝 x] g := fun t x hx =>
    (hoff t x (disjoint_right.1 hψ hx)).trans (hGg x hx)
  exact ⟨ψ', a', c', F 1, hb, hsub, hctr, h0, hm 1, hgerm 1, fun U V hU hV hNU hNV =>
    hg.isFlowMovableOff_of_path isPreconnected_univ hF (fun t _ => hm t) (fun t _ => hgerm t)
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (hF0.symm ▸ hU) hV hNU hNV⟩

end HandleCalculus

end
