/-
A space cut and glued again along a surface, seen in another collar of the surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides

/-!
# Change of the collar

A space that is cut along the middle of a collar and glued again is also cut and glued again along
the middle of every other collar of the same surface with the same sides.

## Main results

* `InstantonKnot.IsReglued.exists_isReglued_of_isDual`
-/

open Set Topology Filter

namespace FurtherProofs.InstantonKnot

namespace IsReglued

variable {S Y Z : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace Y]
  [TopologicalSpace Z] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z} {θ : Y → ℂ}
  {η : Z → ℂ}

/-- Near the middle a regluing keeps the sides. -/
theorem eventually_im_iff (h : IsReglued u v φ Ψ) (hu : IsDual θ u) (hv : IsDual η v) (p : S) :
    ∀ᶠ y in 𝓝 (u (p, 0)), ((η (Ψ y)).im < 0 ↔ (θ y).im < 0) ∧
      (0 < (η (Ψ y)).im ↔ 0 < (θ y).im) := by
  obtain ⟨δ, hδ, h1⟩ := hu.exists_band h.isOpenEmbedding_source
  obtain ⟨ε, hε, h2⟩ := hv.exists_band h.isOpenEmbedding_target
  rw [← h.isOpenEmbedding_source.map_nhds_eq, eventually_map]
  filter_upwards [continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
    (show |((p, 0) : S × ℝ).2| < min δ ε by simp [hδ, hε])] with w hw
  have h3 := h1 w.1 w.2 (hw.trans_le (min_le_left _ _))
  have h4 := fun q => h2 q w.2 (hw.trans_le (min_le_right _ _))
  rw [h3.1, h3.2]
  rcases le_or_gt w.2 0 with h5 | h5
  · rw [h.apply_of_nonpos w.1 w.2 h5]
    exact h4 _
  · rw [h.apply_of_pos w.1 w.2 h5]
    exact h4 _

/-- The values of a regluing near the middle, on the lower side. -/
theorem tendsto_lower (h : IsReglued u v φ Ψ) (hu : IsDual θ u) (p : S) :
    Tendsto Ψ (𝓝[{y | ¬0 < (θ y).im}] u (p, 0)) (𝓝 (v (p, 0))) := by
  obtain ⟨δ, hδ, h1⟩ := hu.exists_band h.isOpenEmbedding_source
  intro O hO
  rw [mem_map, mem_nhdsWithin_iff_eventually, ← h.isOpenEmbedding_source.map_nhds_eq,
    eventually_map]
  filter_upwards [continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
    (show |((p, 0) : S × ℝ).2| < δ by simpa using hδ),
    h.isOpenEmbedding_target.continuous.continuousAt.preimage_mem_nhds hO] with w hw hwO hwθ
  rw [mem_preimage, h.apply_of_nonpos w.1 w.2 (not_lt.1 ((h1 w.1 w.2 hw).2.not.1 hwθ))]
  exact hwO

/-- The values of a regluing near the middle, on the upper side. -/
theorem tendsto_upper (h : IsReglued u v φ Ψ) (hu : IsDual θ u) (p : S) :
    Tendsto Ψ (𝓝[{y | 0 < (θ y).im}] u (p, 0)) (𝓝 (v (φ p, 0))) := by
  obtain ⟨δ, hδ, h1⟩ := hu.exists_band h.isOpenEmbedding_source
  intro O hO
  have hφ : Continuous fun w : S × ℝ => v (φ w.1, w.2) :=
    h.isOpenEmbedding_target.continuous.comp (by fun_prop)
  rw [mem_map, mem_nhdsWithin_iff_eventually, ← h.isOpenEmbedding_source.map_nhds_eq,
    eventually_map]
  filter_upwards [continuous_snd.abs.continuousAt.eventually_lt continuousAt_const
    (show |((p, 0) : S × ℝ).2| < δ by simpa using hδ),
    hφ.continuousAt.preimage_mem_nhds (x := (p, 0)) hO] with w hw hwO hwθ
  rw [mem_preimage, h.apply_of_pos w.1 w.2 ((h1 w.1 w.2 hw).2.1 hwθ)]
  exact hwO

omit [CompactSpace S] in
/-- Off the middle a regluing is a homeomorphism. -/
theorem map_nhds_eq (h : IsReglued u v φ Ψ) (hu : IsDual θ u) {y : Y} (hy : θ y ≠ 1) :
    map Ψ (𝓝 y) = 𝓝 (Ψ y) := by
  have h1 := (hu.eq_one_iff y).not.1 hy
  refine le_antisymm (h.continuousAt y h1) ?_
  have h2 := map_mono (m := Ψ) (h.continuousAt_symm _ ((h.apply_mem_iff y).not.2 h1))
  rwa [map_map, Ψ.self_comp_symm, map_id, Ψ.symm_apply_apply] at h2

/-- **Change of the collar.**  A space that is cut and glued again along the middle of `u` is cut
and glued again along the middle of every other collar of the same surface. -/
theorem exists_isReglued_of_isDual {S' : Type*} [TopologicalSpace S'] [CompactSpace S']
    (h : IsReglued u v φ Ψ) (hu : IsDual θ u) (hv : IsDual η v) {u' : S' × ℝ → Y}
    (hu' : IsOpenEmbedding u') (hd : IsDual θ u') :
    ∃ (v' : S' × ℝ → Z) (φ' : S' ≃ₜ S'), IsReglued u' v' φ' Ψ ∧ IsDual η v' := by
  have hi : IsEmbedding fun p : S => u (p, 0) :=
    h.isOpenEmbedding_source.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hi' : IsEmbedding fun p : S' => u' (p, 0) := hu'.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : range (fun p => u' (p, 0)) = range fun p => u (p, 0) :=
    Set.ext fun y => (hd.eq_one_iff y).symm.trans (hu.eq_one_iff y)
  let σ : S' ≃ₜ S :=
    hi'.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hi.toHomeomorph.symm)
  have hσ : ∀ p, u (σ p, 0) = u' (p, 0) := fun p =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)
  let φ' : S' ≃ₜ S' := σ.trans (φ.trans σ.symm)
  have hσφ : ∀ p, φ (σ (φ'.symm p)) = σ p := fun p => by simp [φ']
  obtain ⟨δ, hδ, hb⟩ := hd.exists_band hu'
  let v' : S' × ℝ → Z := fun w => if w.2 ≤ 0 then Ψ (u' w) else Ψ (u' (φ'.symm w.1, w.2))
  have hv0 : ∀ p, v' (p, 0) = v (σ p, 0) := fun p => by
    rw [← h.apply_of_nonpos (σ p) 0 le_rfl, hσ]
    exact if_pos le_rfl
  have hv1 : ∀ w : S' × ℝ, w.2 ≤ 0 → v' w = Ψ (u' w) := fun w hw => if_pos hw
  have hv2 : ∀ w : S' × ℝ, 0 < w.2 → v' w = Ψ (u' (φ'.symm w.1, w.2)) := fun w hw =>
    if_neg hw.not_ge
  let κ : S' × ℝ ≃ₜ S' × ℝ := φ'.symm.prodCongr (.refl ℝ)
  have hθ : ∀ w : S' × ℝ, w.2 ≠ 0 → θ (u' w) ≠ 1 := fun w hw e => by
    obtain ⟨p, hp⟩ := (hd.eq_one_iff _).1 e
    exact hw (congrArg Prod.snd (hu'.injective hp)).symm
  have hmap : ∀ w, map v' (𝓝 w) = 𝓝 (v' w) := by
    rintro ⟨p, t⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : v' =ᶠ[𝓝 (p, t)] Ψ ∘ u' :=
        (continuous_snd.continuousAt.eventually_lt continuousAt_const ht).mono fun w hw =>
          hv1 w (le_of_lt hw)
      rw [map_congr h1, ← map_map, hu'.map_nhds_eq, h.map_nhds_eq hu (hθ _ ht.ne), hv1 _ ht.le]
    · have hδ' : ∀ q : S', ∀ᶠ w : S' × ℝ in 𝓝 (q, 0), |w.2| < δ := fun q =>
        continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
      rw [hv0]
      refine le_antisymm (fun O hO => ?_) fun O hO => ?_
      · have h1 := eventually_nhdsWithin_iff.1 (h.tendsto_lower hu (σ p) hO)
        have h2 := eventually_nhdsWithin_iff.1
          (h.tendsto_upper hu (σ (φ'.symm p)) ((hσφ p).symm ▸ hO))
        rw [hσ] at h1 h2
        show ∀ᶠ w in 𝓝 (p, (0 : ℝ)), v' w ∈ O
        filter_upwards [hδ' p, (hu'.continuous.tendsto (p, 0)).eventually h1,
          ((hu'.continuous.comp κ.continuous).tendsto (p, 0)).eventually h2] with w hw h3 h4
        rcases le_or_gt w.2 0 with h5 | h5
        · exact (hv1 w h5).symm ▸ h3 ((hb w.1 w.2 hw).2.not.2 h5.not_gt)
        · exact (hv2 w h5).symm ▸ h4 ((hb (φ'.symm w.1) w.2 hw).2.2 h5)
      · have h1 := eventually_nhdsWithin_iff.1 (h.symm.tendsto_lower hv (σ p)
          ((hσ p).symm ▸ hu'.isOpenMap.image_mem_nhds ((hδ' p).and hO)))
        have h2 := eventually_nhdsWithin_iff.1 (h.symm.tendsto_upper hv (σ p)
          ((show u (φ.symm (σ p), 0) = u' (κ (p, 0)) by
            rw [← hσφ p, φ.symm_apply_apply, hσ]; rfl).symm ▸
            hu'.isOpenMap.image_mem_nhds ((hδ' (φ'.symm p)).and
              (κ.symm.continuous.continuousAt.preimage_mem_nhds (x := κ (p, 0))
                ((κ.symm_apply_apply (p, 0)).symm ▸ hO)))))
        filter_upwards [h1, h2, h.symm.eventually_im_iff hv hu (σ p)] with z h3 h4 h5
        by_cases h6 : 0 < (η z).im
        · obtain ⟨w, ⟨hw, hwO⟩, e⟩ := h4 h6
          have h7 : 0 < w.2 := (hb w.1 w.2 hw).2.1 (e ▸ h5.2.2 h6)
          have h8 : v' (κ.symm w) = z := by
            rw [hv2 (κ.symm w) h7, ← Ψ.eq_symm_apply, ← e]
            exact congrArg u' (κ.apply_symm_apply w)
          exact h8 ▸ hwO
        · obtain ⟨w, ⟨hw, hwO⟩, e⟩ := h3 h6
          have h7 : ¬0 < w.2 := (hb w.1 w.2 hw).2.not.1 (e ▸ h5.2.not.2 h6)
          have h8 : v' w = z := by rw [hv1 _ (not_lt.1 h7), ← Ψ.eq_symm_apply, ← e]
          exact h8 ▸ hwO
    · have h1 : v' =ᶠ[𝓝 (p, t)] Ψ ∘ u' ∘ κ :=
        (continuousAt_const.eventually_lt continuous_snd.continuousAt ht).mono fun w hw => hv2 w hw
      rw [map_congr h1, ← map_map, ← map_map, κ.map_nhds_eq, hu'.map_nhds_eq,
        h.map_nhds_eq hu (hθ _ ht.ne'), hv2 _ ht]
      rfl
  have hinj : Function.Injective v' := by
    have h1 : ∀ w w' : S' × ℝ, w.2 ≤ 0 → 0 < w'.2 → v' w ≠ v' w' := fun w w' hw hw' e => by
      rw [hv1 w hw, hv2 w' hw'] at e
      have := congrArg Prod.snd (hu'.injective (Ψ.injective e))
      exact (this ▸ hw).not_gt hw'
    intro w w' e
    rcases le_or_gt w.2 0 with hw | hw <;> rcases le_or_gt w'.2 0 with hw' | hw'
    · rw [hv1 w hw, hv1 w' hw'] at e
      exact hu'.injective (Ψ.injective e)
    · exact (h1 w w' hw hw' e).elim
    · exact (h1 w' w hw' hw e.symm).elim
    · rw [hv2 w hw, hv2 w' hw'] at e
      exact κ.injective (hu'.injective (Ψ.injective e))
  have ho : IsOpenEmbedding v' := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun w => (hmap w).le) hinj
    (isOpenMap_iff_nhds_le.2 fun w => (hmap w).ge)
  have hr' : range (fun p => v' (p, 0)) = range fun p => v (p, 0) := by
    simp only [hv0]
    exact σ.surjective.range_comp fun p => v (p, 0)
  have hside : ∀ p, ∀ᶠ t in 𝓝 (0 : ℝ), ((η (Ψ (u' (p, t)))).im < 0 ↔ (θ (u' (p, t))).im < 0) ∧
      (0 < (η (Ψ (u' (p, t)))).im ↔ 0 < (θ (u' (p, t))).im) := fun p =>
    ((hu'.continuous.comp (Continuous.prodMk_right p)).tendsto 0).eventually
      (hσ p ▸ h.eventually_im_iff hu hv (σ p))
  refine ⟨v', φ', ⟨hu', ho, fun p t ht => (hv1 (p, t) ht).symm, fun p t ht => ?_, fun y hy => ?_,
    fun z hz => ?_⟩, hv.continuous, hv.norm_eq_one, fun z => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hv2 _ ht, φ'.symm_apply_apply]
  · exact h.continuousAt y (hr ▸ hy)
  · exact h.continuousAt_symm z (hr' ▸ hz)
  · rw [hv.eq_one_iff, hr']
  · filter_upwards [(hside (φ'.symm p)).filter_mono nhdsWithin_le_nhds, hd.im_pos (φ'.symm p),
      self_mem_nhdsWithin] with t h1 h2 (h3 : 0 < t)
    rw [hv2 _ h3]
    exact h1.2.2 h2
  · filter_upwards [(hside p).filter_mono nhdsWithin_le_nhds, hd.im_neg p,
      self_mem_nhdsWithin] with t h1 h2 (h3 : t < 0)
    rw [hv1 _ h3.le]
    exact h1.1.2 h2

end IsReglued

end FurtherProofs.InstantonKnot
