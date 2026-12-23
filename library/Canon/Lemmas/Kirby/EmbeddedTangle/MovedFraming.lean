/-
The framing of a tangle that an isotopy of the box moves.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Framed tangles in a moving box

An isotopy of the box carries a framed tangle along.  If at its end the half planes of the framing
contain the vectors `(0, -1, 0)`, then the framings can be chosen so that the last one is the
blackboard framing.

## Main results

* `Kirby.exists_isSmoothFamily_isBlackboard`: the family of framed tangles.
-/

open Function Metric Set TangleB IsotopyExtension
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c : ℕ}

/-- A map that fixes the boundary of the box keeps the direction of the `y`-axis at the end
lines. -/
theorem fderiv_apply_of_mem_endLines {w h : ℝ} (hh : 0 < h) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : Differentiable ℝ Φ) (hfr : ∀ x ∈ frontier (closedBox w h), Φ x = x) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines w h) : fderiv ℝ Φ p (0, -1, 0) = (0, -1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) (0, -1, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add p
  have h2 := (hΦ (p + (0 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds neg_one_lt_zero (zero_lt_one (α := ℝ))] with t ht
  obtain ⟨x, y, z⟩ := p
  obtain ⟨h3, h4, rfl : y = 0, h5⟩ := hp
  have e : (x, (0 : ℝ), z) + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (x, -t, z) := by simp
  refine hfr _ ?_
  simp only
  rw [e, frontier_closedBox, mem_sdiff, mem_closedBox]
  refine ⟨⟨h3.le, h4.le, by linarith [ht.2], by linarith [ht.1], ?_, ?_⟩, fun hq => ?_⟩
  · rcases h5 with h5 | h5 <;> simp only at h5 <;> linarith
  · rcases h5 with h5 | h5 <;> simp only at h5 <;> linarith
  · obtain ⟨-, -, -, -, h6, h7⟩ := hq
    rcases h5 with h5 | h5 <;> simp only at h5 h6 h7 <;> linarith

/-- **Framed tangles in a moving box.**  An isotopy of the box that carries the half planes of a
framed tangle to half planes containing `(0, -1, 0)` carries it, through framed tangles, to one with
the blackboard framing. -/
theorem exists_isSmoothFamily_isBlackboard {T : FramedTangleB a c}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsAmbientIsotopyRel (closedBox T.width T.height) H)
    (h : ∀ p ∈ T.carrier, (H 1 p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ pushPair (H 1) '' halfPlanes T) :
    ∃ F : ℝ → FramedTangleB a c, FramedTangleB.IsSmoothFamily F ∧ F 0 = T ∧
      (∀ s i t, (F s).arc i t = H s (T.arc i t)) ∧
      (∀ s j t, (F s).circle j t = H s (T.circle j t)) ∧ (F 1).IsBlackboard := by
  obtain ⟨⟨K, hK, hKl, hKr⟩, -⟩ := hH.2.2 1
  have hHs : ∀ s, ContDiff ℝ ∞ (H s) := fun s => hH.1.comp (contDiff_const.prodMk contDiff_id)
  have hHd : ∀ s, Differentiable ℝ (H s) := fun s => (hHs s).differentiable (by simp)
  have hbij : ∀ s p, Injective (fderiv ℝ (H s) p) := fun s p => by
    obtain ⟨⟨K', hK', hl, -⟩, -⟩ := hH.2.2 s
    have e : (fderiv ℝ K' (H s p)).comp (fderiv ℝ (H s) p) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp p (hK'.differentiable (by simp) _) (hHd s p), hl.comp_eq_id, fderiv_id]
    exact LeftInverse.injective (g := fderiv ℝ K' (H s p)) fun v => DFunLike.congr_fun e v
  -- the vectors that are carried to `(0, -1, 0)`
  let W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => fderiv ℝ K (H 1 p) (0, -1, 0)
  have hW : ContDiff ℝ ∞ W :=
    ((hK.fderiv_right (by simp)).comp (hHs 1)).clm_apply contDiff_const
  have hHW : ∀ p, fderiv ℝ (H 1) p (W p) = (0, -1, 0) := fun p => by
    have e : (fderiv ℝ (H 1) (K (H 1 p))).comp (fderiv ℝ K (H 1 p)) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp _ (hHd 1 _) (hK.differentiable (by simp) _), hKr.comp_eq_id, fderiv_id]
    rw [hKl p] at e
    exact DFunLike.congr_fun e _
  have hWe : ∀ p ∈ endLines T.width T.height, W p = (0, -1, 0) := fun p hp =>
    hbij 1 p ((hHW p).trans
      (fderiv_apply_of_mem_endLines T.height_pos (hHd 1) (hH.2.2 1).2.1 hp).symm)
  have hWT : ∀ {p ν}, (p, ν) ∈ T.framing → ∃ v, (p, v) ∈ T.orientedCarrier ∧
      ∃ s r : ℝ, 0 < s ∧ W p = s • ν + r • v := fun {p ν} hν => by
    obtain ⟨⟨p', u⟩, ⟨ν', v, hν', hv, s, r, hs, e⟩, e'⟩ := h p (T.fst_mem_carrier_of_mem_framing hν)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    obtain rfl : p' = p := hKl.injective e₁
    obtain rfl : ν' = ν := (Prod.mk.inj (T.eq_of_mem_framing_of_fst_eq hν' hν rfl)).2
    exact ⟨v, hv, s, r, hs, (hbij 1 p' (e₂.trans (hHW p').symm)).symm.trans e⟩
  let τ := Real.smoothTransition
  let G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun s q =>
    fderiv ℝ (H s) q.1 ((1 - τ s) • q.2 + τ s • W q.1)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hG : ContDiff ℝ ∞ (uncurry G) := by
    refine (ContDiff.fderiv (f := fun x : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => H x.1)
      (g := fun x => x.2.1) (m := ∞) (hH.1.comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd.fst (by simp)).clm_apply ?_
    exact ((contDiff_const.sub (hτ.comp contDiff_fst)).smul contDiff_snd.snd).add
      ((hτ.comp contDiff_fst).smul (hW.comp contDiff_snd.fst))
  have hGe : ∀ s, ∀ p ∈ endLines T.width T.height, G s (p, (0, -1, 0)) = (0, -1, 0) := by
    intro s p hp
    simp only [G, hWe p hp, ← add_smul, sub_add_cancel, one_smul]
    exact fderiv_apply_of_mem_endLines T.height_pos (hHd s) (hH.2.2 s).2.1 hp
  have hc : ∀ s, T.IsCarriedBy (H s) (G s) := fun s =>
    { toTangleB :=
        { contDiff := hHs s
          injOn := by
            obtain ⟨⟨K', -, hl, -⟩, -⟩ := hH.2.2 s
            exact hl.injective.injOn
          fderiv_ne_zero := fun q hq h0 => by
            have h1 := hbij s q.1 (h0.trans (map_zero _).symm)
            rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
            exacts [smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht) h1,
              smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t) h1]
          mem_openBox := fun p _ hp => by
            obtain ⟨⟨K', -, hl, -⟩, hfr, hm, -⟩ := hH.2.2 s
            exact mapsTo_openBox_of_injOn hl.injective.injOn hm hfr hp
          arc_zero := fun i =>
            (hH.2.2 s).2.1 _ (endLines_subset_frontier T.height_pos (T.arc_zero_mem i))
          arc_one := fun i =>
            (hH.2.2 s).2.1 _ (endLines_subset_frontier T.height_pos (T.arc_one_mem i)) }
      contDiff := hG.comp (contDiff_const.prodMk contDiff_id)
      not_tangent := fun p ν v hν hv r e => by
        obtain ⟨v', hv', k, r', hk, e'⟩ := hWT hν
        obtain ⟨k', -, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv hv'
        have h1 : (1 - τ s) • ν + τ s • W p = r • v := hbij s p (e.trans (map_smul _ _ _).symm)
        have h2 : 0 < 1 - τ s + τ s * k := by
          have h3 := Real.smoothTransition.nonneg s
          rcases (Real.smoothTransition.le_one s).lt_or_eq with h4 | h4
          · exact add_pos_of_pos_of_nonneg (sub_pos.2 h4) (mul_nonneg h3 hk.le)
          · simpa [τ, h4] using hk
        refine T.ne_smul_of_mem_framing hν hv ((1 - τ s + τ s * k)⁻¹ * (r - τ s * (r' * k'))) ?_
        rw [mul_smul, eq_inv_smul_iff₀ h2.ne', sub_smul, ← h1, e']
        module
      arc_zero := fun i => hGe s _ (T.arc_zero_mem i)
      arc_one := fun i => hGe s _ (T.arc_one_mem i) }
  refine ⟨fun s => (hc s).image, ⟨⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => ?_⟩,
    fun i => ?_, fun j => ?_⟩, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i t ht => ?_,
    fun j t => ?_⟩
  · exact hH.1.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd))
  · exact hH.1.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd))
  · exact hG.comp (contDiff_fst.prodMk
      (((T.arc_contDiff i).prodMk (T.arcFrame_contDiff i)).comp contDiff_snd))
  · exact hG.comp (contDiff_fst.prodMk
      (((T.circle_contDiff j).prodMk (T.circleFrame_contDiff j)).comp contDiff_snd))
  · have h0 : H 0 = fun p => p := funext hH.2.1
    have hG0 : ∀ p ν, G 0 (p, ν) = ν := fun p ν => by
      simp [G, τ, h0]
    exact FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i t => hH.2.1 _) fun j t => hH.2.1 _)
      (fun i t => hG0 _ _) fun j t => hG0 _ _
  all_goals
    show G 1 (_, _) = _
    simp only [G, τ, Real.smoothTransition.one, sub_self, zero_smul, zero_add, one_smul, hHW]

end Kirby

end
