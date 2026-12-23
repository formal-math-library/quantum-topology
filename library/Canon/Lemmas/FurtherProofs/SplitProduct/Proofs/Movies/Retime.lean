/-
Cobordisms with the clock of a piece between two products.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Enlarged
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Canon.Lemmas.Knot.Cobordism.TimeChangeNormal

/-!
# The clock of a sandwich

A cobordism is isotopic to one that runs through the same levels, at the times at which a piece
between two products runs through those of the piece: near the ends the levels do not change, so
the corners of that clock may be rounded there.

## Main results

* `FurtherProofs.SplitProduct.exists_timeChanged`: a cobordism pulled back along a clock.
* `FurtherProofs.SplitProduct.exists_sandwichTime`: **the clock of the sandwich.**
-/

open Knot Set
open FloerLinks FloerLinks.EventValues
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A cobordism pulled back along an increasing diffeomorphism of the time that is the identity
outside the unit interval is isotopic to it. -/
theorem exists_timeChanged (E : LinkCobordism L₀ L₁) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) (hid : ∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) :
    ∃ E' : LinkCobordism L₀ L₁, E.IsotopicB E' ∧
      ∀ t x, (x, t) ∈ E'.carrier ↔ (x, θ t) ∈ E.carrier := by
  have h0 : ∀ t ≤ 0, θ t = t := fun t ht => hid t (Or.inl ht)
  have h1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => hid t (Or.inr ht)
  have hmono : StrictMono θ := strictMono_of_deriv_pos hpos
  obtain ⟨e, he, hesymm⟩ :=
    exists_equiv_of_deriv_pos hθ hpos (surjective_of_eq_id_outside hθ.continuous h0 h1)
  have hec : ContDiff ℝ ∞ e := by rwa [show ⇑e = θ from funext he]
  have he' : ∀ t, θ (e.symm t) = t := fun t => (he _).symm.trans (e.apply_symm_apply t)
  set Φ := (timeDiffeo (F := EuclideanSpace ℝ (Fin 3)) e hec hesymm).toHomeomorph.symm with hΦdef
  have hΦ : ∀ p, Φ p = (p.1, e.symm p.2) := fun _ => rfl
  have himg : Φ '' E.carrier = {p | (p.1, θ p.2) ∈ E.carrier} := by
    ext p
    refine ⟨?_, fun hp => ⟨(p.1, θ p.2), hp, ?_⟩⟩
    · rintro ⟨q, hq, rfl⟩
      show ((Φ q).1, θ (Φ q).2) ∈ E.carrier
      rwa [hΦ, he']
    · rw [hΦ, ← he, e.symm_apply_apply]
  let C : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | (p.1, θ p.2) ∈ E.carrier}
  let k : EuclideanSpace ℝ (Fin 3) × ℝ → _ := fun p =>
    rescaleCoframe (deriv θ p.2) (E.coframe (p.1, θ p.2))
  have hch : ∀ p ∈ C, ∃ V φ, IsPositiveChart C k V φ ∧ p ∈ φ '' V := fun p hp => by
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := E.exists_chart' _ hp
    refine ⟨V, Φ ∘ φ, ?_, q, hq, ?_⟩
    · show IsPositiveChart {p | (p.1, θ p.2) ∈ E.carrier} k V (Φ ∘ φ)
      rw [← himg]
      refine hφ.comp_homeomorph Φ ?_ fun r hr => ?_
      · rw [show ⇑Φ = fun p => (p.1, e.symm p.2) from funext hΦ]
        exact contDiff_fst.prodMk (hesymm.comp contDiff_snd)
      have hd : HasDerivAt e.symm (deriv θ (e.symm (φ r).2))⁻¹ (φ r).2 :=
        HasDerivAt.of_local_left_inverse hesymm.continuous.continuousAt
          ((hθ.differentiable (by simp)).differentiableAt.hasDerivAt) (hpos _).ne'
          (Filter.Eventually.of_forall he')
      rw [show ⇑Φ = fun p => (p.1, e.symm p.2) from funext hΦ,
        (hasFDerivAt_prodMk_fst_comp_snd hd).fderiv]
      show 0 < wedge (rescaleCoframe (deriv θ (e.symm (φ r).2))
        (E.coframe ((φ r).1, θ (e.symm (φ r).2)))) _ _
      rw [he', wedge_rescaleCoframe, timeScale_timeScale, timeScale_timeScale,
        mul_inv_cancel₀ (hpos _).ne', timeScale_one, timeScale_one]
      exact mul_pos (inv_pos.2 (hpos _)) (hφ.wedge_pos hr)
    · rw [Function.comp_apply, hqp, hΦ, ← he, e.symm_apply_apply]
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  let E' : LinkCobordism L₀ L₁ :=
    { carrier := C
      coframe := k
      exists_chart' := hch
      isCompact' := by
        have e' : C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
            Φ '' (E.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
          rw [image_inter Φ.injective, himg]
          congr 1
          ext p
          refine ⟨fun hp => ⟨(p.1, θ p.2), ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact (h0 0 le_rfl).ge.trans (hmono.monotone hp.1)
          · exact (hmono.monotone hp.2).trans (h1 1 le_rfl).le
          · rw [hΦ, ← he, e.symm_apply_apply]
          · rintro ⟨q, hq, rfl⟩
            rw [hΦ]
            refine ⟨hmono.le_iff_le.1 ?_, hmono.le_iff_le.1 ?_⟩
            · rw [he', h0 0 le_rfl]; exact hq.1
            · rw [he', h1 1 le_rfl]; exact hq.2
        rw [e']
        exact E.isCompact'.image Φ.continuous
      bottom' := by
        refine ⟨e.symm ε₀, hmono.lt_iff_lt.1 (by rwa [he', h0 0 le_rfl]), fun t ht => ?_⟩
        have ht' : θ t < ε₀ := he' ε₀ ▸ hmono ht
        exact ⟨(hbot _ ht').1, fun i s => by
          show rescaleCoframe (deriv θ t) (E.coframe (L₀ i s, θ t)) = _
          rw [(hbot _ ht').2, rescaleCoframe_collarCoframe (hpos t).ne']⟩
      top' := by
        have hlt : e.symm (1 - ε₁) < 1 :=
          hmono.lt_iff_lt.1 (by rw [he', h1 1 le_rfl]; linarith)
        refine ⟨1 - e.symm (1 - ε₁), sub_pos.2 hlt, fun t ht => ?_⟩
        have ht' : 1 - ε₁ < θ t := he' (1 - ε₁) ▸ hmono (by linarith)
        exact ⟨(htop _ ht').1, fun i s => by
          show rescaleCoframe (deriv θ t) (E.coframe (L₁ i s, θ t)) = _
          rw [(htop _ ht').2, rescaleCoframe_collarCoframe (hpos t).ne']⟩ }
  have hchange : E'.IsTimeChange E := LinkCobordism.isTimeChange_of_rescale θ hθ hpos h0 h1
    (fun _ _ => Iff.rfl) fun _ _ _ => rfl
  exact ⟨E', hchange.symm.isotopicB, fun _ _ => Iff.rfl⟩

/-- **The clock of a sandwich.**  For every small height of the bands a cobordism is isotopic to
one with the levels of the sandwich. -/
theorem exists_sandwichTime (E : LinkCobordism L₀ L₁) :
    ∃ δ₁ > 0, ∀ δ, δ ∈ Ioo (0 : ℝ) (1 / 8) → δ ≤ δ₁ →
      ∃ E' : LinkCobordism L₀ L₁, E.IsotopicB E' ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E'.carrier ↔ (x, sandwichLevel δ t) ∈ E.carrier := by
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  refine ⟨min ε₀ ε₁ / 2, by positivity, fun δ hδ hle => ?_⟩
  have hlo : δ < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hhi : δ < ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  have hd : ∀ t, deriv (fun t : ℝ => 4 * t - 2) t = 4 := fun t => by simp
  obtain ⟨g, hg, hg', hga, hgb⟩ := exists_glue_affine_left (f := fun t : ℝ => 4 * t - 2)
    (by fun_prop) (fun t => by rw [hd]; norm_num) (m := 1) one_pos 0 (a := 0)
    (b := 1 / 2 + δ / 4) (by linarith) (by linarith)
  obtain ⟨θ, hθ, hθ', hθa, hθb⟩ := exists_glue_affine hg hg' (m := 1) one_pos 0
    (a := 3 / 4 - δ / 4) (b := 1) (by linarith) (by rw [hgb _ (by linarith)]; linarith)
  have hmid : ∀ t ∈ Icc (1 / 2 + δ / 4) (3 / 4 - δ / 4), θ t = 4 * t - 2 := fun t ht =>
    (hθa t ht.2).trans (hgb t ht.1)
  obtain ⟨E', hiso, hE'⟩ := exists_timeChanged E hθ hθ' fun t ht => by
    rcases ht with ht | ht
    · rw [hθa t (by linarith), hga t ht]; ring
    · rw [hθb t ht]; ring
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθ'
  refine ⟨E', hiso, fun t ht x => (hE' t x).trans ?_⟩
  rcases sandwichLevel_cases ⟨hδ₀, hδ₁⟩ ht with ⟨h, hl⟩ | ⟨h, h', e⟩ | ⟨h, hl⟩
  · have hθt : θ t ≤ δ := (hmono.monotone h).trans
      (by rw [hmid _ ⟨le_rfl, by linarith⟩]; linarith)
    exact ((hbot _ (hθt.trans_lt hlo)).1 x).trans ((hbot _ (hl.2.trans_lt hlo)).1 x).symm
  · rw [hmid t ⟨h.le, h'.le⟩, e]
  · have hθt : 1 - δ ≤ θ t := le_trans
      (by rw [hmid _ ⟨by linarith, le_rfl⟩]; linarith) (hmono.monotone h)
    exact ((htop _ (lt_of_lt_of_le (by linarith) hθt)).1 x).trans
      ((htop _ (lt_of_lt_of_le (by linarith) hl.1)).1 x).symm

end FurtherProofs.SplitProduct

end
