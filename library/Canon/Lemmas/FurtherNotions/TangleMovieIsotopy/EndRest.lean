/-
Isotopies over a region that also rest near the first and near the last time.
-/
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Canon.Lemmas.Knot.Cobordism.TimeChangeNormal
import Canon.FurtherNotions.TangleMovieIsotopy

/-!
# Isotopies that rest near the ends

Near the first and near the last time a link cobordism is a product.  A change of the time that
moves only these parts, into themselves, therefore keeps it, and it turns an isotopy relative to the
boundary into one that rests near the boundary.

## Main results

* `FurtherNotions.exists_endStretch`: a change of the time that moves only times near `0` and `1`, and
  some of them out of the unit interval.
* `FurtherNotions.isPositiveChart_timeMap_self`: it keeps a link cobordism and its orientation.
* `FurtherNotions.IsotopicOver.exists_restingNearEnds`: an isotopy over a region may be taken to rest
  near the first and near the last time.
-/

open Knot Set Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions

/-- A change of the time that is the identity in the middle and moves the times near `0` and `1`
out of the unit interval. -/
theorem exists_endStretch {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ Function.Surjective θ ∧
      (∀ t ≤ δ, θ t ≤ 0) ∧ (∀ t, 1 - δ ≤ t → 1 ≤ θ t) ∧ (∀ t ≤ 1 - 2 * δ, θ t ≤ t) ∧
      ∀ t, 2 * δ ≤ t → t ≤ θ t := by
  have h1 : δ < 2 * δ := by linarith
  have h2 : 1 - 2 * δ < 1 - δ := by linarith
  have ha : ∀ a b t, 0 ≤ δ * smoothStep a b t ∧ δ * smoothStep a b t ≤ δ := fun a b t =>
    ⟨mul_nonneg hδ.le (smoothStep_nonneg _ _ _),
      mul_le_of_le_one_right hδ.le (smoothStep_le_one _ _ _)⟩
  let θ : ℝ → ℝ := fun t => t - δ + (δ * smoothStep δ (2 * δ) t +
    δ * smoothStep (1 - 2 * δ) (1 - δ) t)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_id.sub contDiff_const).add
    ((contDiff_const.mul (contDiff_smoothStep _ _)).add
      (contDiff_const.mul (contDiff_smoothStep _ _)))
  refine ⟨θ, hθ, fun t => ?_, hθ.continuous.surjective ?_ ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have hd : ∀ a b, HasDerivAt (smoothStep a b) (deriv (smoothStep a b) t) t := fun a b =>
      ((contDiff_smoothStep a b).differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt θ (1 + (δ * deriv (smoothStep δ (2 * δ)) t +
        δ * deriv (smoothStep (1 - 2 * δ) (1 - δ)) t)) t :=
      ((hasDerivAt_id t).sub_const δ).add (((hd _ _).const_mul δ).add ((hd _ _).const_mul δ))
    rw [h3.deriv]
    have h4 : 0 ≤ deriv (smoothStep δ (2 * δ)) t := (monotone_smoothStep h1).deriv_nonneg
    have h5 : 0 ≤ deriv (smoothStep (1 - 2 * δ) (1 - δ)) t :=
      (monotone_smoothStep h2).deriv_nonneg
    positivity
  · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-δ) tendsto_id)
    exact le_add_of_nonneg_right (add_nonneg (ha _ _ _).1 (ha _ _ _).1)
  · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ δ tendsto_id)
    have h3 := (ha δ (2 * δ) t).2
    have h4 := (ha (1 - 2 * δ) (1 - δ) t).2
    simp only [θ, id]
    linarith
  · simp only [θ, smoothStep_of_le h1 ht, smoothStep_of_le h2 (show t ≤ 1 - 2 * δ by linarith)]
    linarith
  · simp only [θ, smoothStep_of_ge h1 (show 2 * δ ≤ t by linarith), smoothStep_of_ge h2 ht]
    linarith
  · have h3 := (ha δ (2 * δ) t).2
    simp only [θ, smoothStep_of_le h2 ht]
    linarith
  · have h3 := (ha (1 - 2 * δ) (1 - δ) t).1
    simp only [θ, smoothStep_of_ge h1 ht]
    linarith

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {D : Set (EuclideanSpace ℝ (Fin 2))} {S S' : LinkCobordism L₀ L₁}

/-- **A change of the time near the ends** keeps a link cobordism and its orientation: every time
either does not move, or it moves inside one of the intervals where the cobordism is a product. -/
theorem isPositiveChart_timeMap_self {ε : ℝ}
    (h₀ : IsCollarOn S.carrier S.coframe (Iio ε) L₀)
    (h₁ : IsCollarOn S.carrier S.coframe (Ioi (1 - ε)) L₁) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ∀ t, 0 < deriv θ t) (hs : Function.Surjective θ)
    (hmove : ∀ t, θ =ᶠ[𝓝 t] id ∨ (t < ε ∧ θ t < ε) ∨ 1 - ε < t ∧ 1 - ε < θ t) :
    (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' S.carrier = S.carrier ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S.carrier S.coframe V fun q => ((φ q).1, θ (φ q).2) := by
  have hiff : ∀ x t, (x, θ t) ∈ S.carrier ↔ (x, t) ∈ S.carrier := fun x t => by
    rcases hmove t with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h.eq_of_nhds, id]
    · rw [(h₀ _ h').1, (h₀ _ h).1]
    · rw [(h₁ _ h').1, (h₁ _ h).1]
  have himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' S.carrier = S.carrier := by
    refine subset_antisymm (image_subset_iff.2 fun p hp => (hiff _ _).2 hp) fun p hp => ?_
    obtain ⟨t, ht⟩ := hs p.2
    exact ⟨(p.1, t), (hiff _ _).1 (ht ▸ hp), Prod.ext rfl ht⟩
  -- on the products the orientation is the same at all times
  have hcollar : ∀ {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {I : Set ℝ}, IsOpen I → IsCollarOn S.carrier S.coframe I L → ∀ p ∈ S.carrier, p.2 ∈ I →
        θ p.2 ∈ I → ∃ W ξ r, IsPositiveChart S.carrier S.coframe W ξ ∧ r ∈ W ∧ ξ r = p ∧
          0 < wedge (S.coframe (p.1, θ p.2)) (timeScale (deriv θ p.2) (fderiv ℝ ξ r (1, 0)))
            (timeScale (deriv θ p.2) (fderiv ℝ ξ r (0, 1))) := by
    intro n L I hI h p hp hpI hpI'
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((h _ hpI).1 p.1).1 hp)
    refine ⟨_, _, (s, p.2), h.isPositiveChart_cylinderMap hI i s,
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpI⟩, Prod.ext hs rfl, ?_⟩
    rw [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd, wedge_timeScale_upward, ← hs,
      (h _ hpI').2]
    exact mul_pos (hθ' _) (wedge_collarCoframe_pos (L.deriv_ne_zero i s))
  refine ⟨himg, fun V φ hφ => isPositiveChart_timeMap hθ hθ' hs himg (fun p hp => ?_) hφ⟩
  rcases hmove p.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨W, ξ, hξ, r, hr, hrp⟩ := S.exists_chart' p hp
    refine ⟨W, ξ, r, hξ, hr, hrp, ?_⟩
    rw [h.eq_of_nhds, h.deriv_eq, deriv_id, id, timeScale_one, timeScale_one, ← hrp]
    exact hξ.wedge_pos hr
  · exact hcollar isOpen_Iio h₀ p hp h h'
  · exact hcollar isOpen_Ioi h₁ p hp h h'

/-- **Isotopies may rest near the ends.**  An isotopy of link cobordisms that rests outside a region
may be taken to rest near the first and near the last time too. -/
theorem IsotopicOver.exists_restingNearEnds (h : IsotopicOver D S S') :
    ∃ δ > 0, ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        (∀ p, ψ 0 p = p) ∧ (∀ u, ∀ p ∉ vertCylinder D ×ˢ Icc δ (1 - δ), ψ u p = p) ∧
        ψ 1 '' S.carrier = S'.carrier ∧
        ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
          IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ) := by
  obtain ⟨-, ψ, hsm, h0, hfix, himg, hch⟩ := h
  obtain ⟨a, ha, hSa⟩ := S.exists_isCollarOn_bottom
  obtain ⟨b, hb, hSb⟩ := S.exists_isCollarOn_top
  obtain ⟨a', ha', hSa'⟩ := S'.exists_isCollarOn_bottom
  obtain ⟨b', hb', hSb'⟩ := S'.exists_isCollarOn_top
  obtain ⟨ε, hε, hε1, hεa, hεb, hεa', hεb'⟩ :
      ∃ ε > 0, ε ≤ 1 ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ a' ∧ ε ≤ b' :=
    ⟨min 1 (min (min a b) (min a' b')), by positivity, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨θ, hθ, hθ', hs, hθ0, hθ1, hle, hge⟩ :=
    exists_endStretch (δ := ε / 4) (by positivity) (by linarith)
  have hmove : ∀ t, θ =ᶠ[𝓝 t] id ∨ (t < ε ∧ θ t < ε) ∨ 1 - ε < t ∧ 1 - ε < θ t := fun t => by
    rcases le_or_gt t (2 * (ε / 4)) with h | h
    · exact .inr (.inl ⟨by linarith, (hle t (by linarith)).trans_lt (by linarith)⟩)
    rcases le_or_gt (1 - 2 * (ε / 4)) t with h' | h'
    · exact .inr (.inr ⟨by linarith, lt_of_lt_of_le (by linarith) (hge t h.le)⟩)
    · refine .inl ?_
      filter_upwards [Ioo_mem_nhds h h'] with s hs
      exact le_antisymm (hle s hs.2.le) (hge s hs.1.le)
  obtain ⟨hS, hSch⟩ := isPositiveChart_timeMap_self (hSa.mono (Iio_subset_Iio hεa))
    (hSb.mono (Ioi_subset_Ioi (by linarith))) hθ hθ' hs hmove
  obtain ⟨hS', hSch'⟩ := isPositiveChart_timeMap_self (hSa'.mono (Iio_subset_Iio hεa'))
    (hSb'.mono (Ioi_subset_Ioi (by linarith))) hθ hθ' hs hmove
  obtain ⟨e, he, hes⟩ := exists_equiv_of_deriv_pos hθ hθ' hs
  have hec : ContDiff ℝ ∞ e := by rwa [show ⇑e = θ from funext he]
  let T := timeDiffeo (F := EuclideanSpace ℝ (Fin 3)) e hec hes
  have hT : ⇑T = fun p => (p.1, θ p.2) := funext fun p => Prod.ext rfl (he _)
  rw [← hT] at hS hS'
  refine ⟨ε / 4, by positivity, fun u => (T.trans (ψ u)).trans T.symm, ?_, fun p => ?_,
    fun u p hp => ?_, ?_, fun V φ hφ => ?_⟩
  · exact T.symm.contMDiff.contDiff.comp (hsm.comp (contDiff_fst.prodMk
      (T.contMDiff.contDiff.comp contDiff_snd)))
  · change T.symm (ψ 0 (T p)) = p
    rw [h0, T.symm_apply_apply]
  · have h1 : (T p).2 = θ p.2 := he p.2
    change T.symm (ψ u (T p)) = p
    rw [hfix u (T p) fun h => hp ⟨h.1, ?_, ?_⟩, T.symm_apply_apply]
    · by_contra hlt
      exact (hθ0 _ (not_le.1 hlt).le).not_gt (h1 ▸ h.2.1)
    · by_contra hlt
      exact (hθ1 _ (not_le.1 hlt).le).not_gt (h1 ▸ h.2.2)
  · change (fun p => T.symm (ψ 1 (T p))) '' S.carrier = _
    rw [← image_image (fun q => T.symm (ψ 1 q)) T, hS, ← image_image T.symm (ψ 1), himg]
    conv_lhs => rw [← hS', image_image]
    simp
  · exact LinkCobordism.isPositiveChart_symm_comp T hS' (fun V φ hφ => hT ▸ hSch' V φ hφ)
      (hch V _ (hT ▸ hSch V φ hφ))

end FurtherNotions
