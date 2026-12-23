/-
Cobordisms with a prescribed time moved to another one.
-/
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Canon.Lemmas.Knot.Cobordism.TimeChangeNormal

/-!
# Moving a time

An increasing diffeomorphism of the time that is the identity outside the unit interval carries a
given time inside to any other, and pulls a cobordism back to an isotopic one.

## Main results

* `FloerLinks.MorseFlat.exists_timeMap`: the diffeomorphism of the time.
* `FloerLinks.MorseFlat.exists_retimed`: the cobordism pulled back.
-/

open Knot Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

/-- An increasing diffeomorphism of the line, the identity outside the unit interval, with a given
value at a given time inside. -/
theorem exists_timeMap {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) ∧
      θ a = b := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨μ, hμ, hlo, hhi⟩ : ∃ μ, 0 < μ ∧ μ * a < b ∧ μ * (1 - a) < 1 - b :=
    ⟨min b (1 - b) / 2, by have := lt_min hb0 (sub_pos.2 hb1); linarith,
      by nlinarith [min_le_left b (1 - b), lt_min hb0 (sub_pos.2 hb1)],
      by nlinarith [min_le_right b (1 - b), lt_min hb0 (sub_pos.2 hb1)]⟩
  set f : ℝ → ℝ := fun t => b + μ * (t - a)
  have hfd : ∀ t, HasDerivAt f μ t := fun t => by
    simpa [f] using ((((hasDerivAt_id t).sub_const a).const_mul μ).const_add b :
      HasDerivAt f (μ * 1) t)
  obtain ⟨g, hg, hg', hg0, hgf⟩ := exists_glue_affine_left (f := f) (by fun_prop)
    (fun t => (hfd t).deriv ▸ hμ) (m := 1) one_pos 0 (a := 0) (b := a / 2) (by linarith)
    (by simp only [f]; nlinarith)
  obtain ⟨θ, hθ, hθ', hθg, hθ1⟩ := exists_glue_affine hg hg' (m := 1) one_pos 0
    (a := (a + 1) / 2) (b := 1) (by linarith) (by
      rw [hgf _ (by linarith)]
      simp only [f]
      nlinarith)
  refine ⟨θ, hθ, hθ', fun t ht => ?_, ?_⟩
  · rcases ht with ht | ht
    · rw [hθg t (by linarith), hg0 t ht]
      ring
    · rw [hθ1 t ht]
      ring
  · rw [hθg a (by linarith), hgf a (by linarith)]
    simp [f]

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- **A cobordism pulled back along a diffeomorphism of the time is isotopic to it.** -/
theorem exists_retimed (E : LinkCobordism L₀ L₁) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ (E' : LinkCobordism L₀ L₁) (θ : ℝ → ℝ), E.IsotopicB E' ∧ Continuous θ ∧ StrictMono θ ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧ θ a = b ∧ ∀ t x, (x, t) ∈ E'.carrier ↔ (x, θ t) ∈ E.carrier := by
  obtain ⟨θ, hθ, hpos, hid, hab⟩ := exists_timeMap ha hb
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
  exact ⟨E', θ, hchange.symm.isotopicB, hθ.continuous, hmono, h0 0 le_rfl, h1 1 le_rfl, hab,
    fun _ _ => Iff.rfl⟩

end FloerLinks.MorseFlat

end
