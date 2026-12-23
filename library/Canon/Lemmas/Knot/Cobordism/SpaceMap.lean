/-
The image of a link cobordism under a diffeomorphism of space, taken height by height.
-/
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Cobordism.Relabel
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Cobordisms moved by diffeomorphisms of space

A diffeomorphism `h` of space carries a link cobordism between `L₀` and `L₁`, height by height, to
one between the images of `L₀` and `L₁`: its carrier is the image under `h × id`.  The forms near
the two ends are those of the collars over the images.

## Main results

* `Knot.spaceProd h`: the diffeomorphism `h × id` of space times time.
* `Knot.LinkCobordism.exists_spaceMap`: the image cobordism.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The diffeomorphism `(x, t) ↦ (h x, t)` of space times time. -/
def spaceProd (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) :
    (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ) where
  toEquiv := h.toEquiv.prodCongr (Equiv.refl ℝ)
  contMDiff_toFun := contMDiff_iff_contDiff.2
    ((h.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  contMDiff_invFun := contMDiff_iff_contDiff.2
    ((h.symm.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd)

@[simp] theorem spaceProd_apply (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (p : E3 × ℝ) :
    spaceProd h p = (h p.1, p.2) := rfl

@[simp] theorem spaceProd_symm_apply (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (p : E3 × ℝ) :
    (spaceProd h).symm p = (h.symm p.1, p.2) := rfl

/-- The differential of `h × id`. -/
theorem fderiv_spaceProd (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (p v : E3 × ℝ) :
    fderiv ℝ (spaceProd h) p v = (fderiv ℝ h p.1 v.1, v.2) := by
  have h1 : HasFDerivAt (fun q : E3 × ℝ => (h q.1, q.2))
      (((fderiv ℝ h p.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)).prod
        (ContinuousLinearMap.snd ℝ E3 ℝ)) p :=
    (((h.contMDiff.contDiff.differentiable (by simp) p.1).hasFDerivAt).comp p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show (spaceProd h : E3 × ℝ → E3 × ℝ) = fun q : E3 × ℝ => (h q.1, q.2) from rfl, h1.fderiv]
  rfl

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ L₀' : Link 𝓘(ℝ, E3) E3 n₀} {L₁ L₁' : Link 𝓘(ℝ, E3) E3 n₁}

/-- The velocities of the image of a link. -/
theorem deriv_image_link {n : ℕ} {L L' : Link 𝓘(ℝ, E3) E3 n} (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (he : ∀ i s, L' i s = h (L i s)) (i : Fin n) (s : ℝ) :
    deriv (L' i) s = fderiv ℝ h (L i s) (deriv (L i) s) := by
  have e : L' i = h ∘ L i := funext (he i)
  rw [e]
  exact ((h.contMDiff.contDiff.differentiable (by simp) (L i s)).hasFDerivAt.comp_hasDerivAt s
    ((L.contDiff i).differentiable (by simp) s).hasDerivAt).deriv

/-- The carrier of the image of a link is the image of its carrier. -/
theorem mem_carrier_image_link {n : ℕ} {L L' : Link 𝓘(ℝ, E3) E3 n} (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (he : ∀ i s, L' i s = h (L i s)) (x : E3) : x ∈ L'.carrier ↔ h.symm x ∈ L.carrier := by
  simp only [Link.carrier, mem_iUnion, mem_range, he]
  constructor <;> rintro ⟨i, s, hs⟩ <;> refine ⟨i, s, ?_⟩
  · rw [← hs, h.symm_apply_apply]
  · rw [hs, h.apply_symm_apply]

/-- **The image of a cobordism under a diffeomorphism of space**, height by height. -/
theorem exists_spaceMap (S : LinkCobordism L₀ L₁) (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (h₀ : ∀ i s, L₀' i s = h (L₀ i s)) (h₁ : ∀ i s, L₁' i s = h (L₁ i s)) :
    ∃ S' : LinkCobordism L₀' L₁', S'.carrier = spaceProd h '' S.carrier := by
  classical
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hεpos : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hε0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεh : ε ≤ 1 / 2 := min_le_right _ _
  set Φ := spaceProd h
  set c₀ : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun y =>
    ((S.coframe (Φ.symm y)).1.comp (fderiv ℝ Φ.symm y),
      (S.coframe (Φ.symm y)).2.comp (fderiv ℝ Φ.symm y))
  set c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun y =>
    if y.2 < ε / 2 then collarCoframe (L₀'.velocityAt y.1)
    else if 1 - ε / 2 < y.2 then collarCoframe (L₁'.velocityAt y.1) else c₀ y
  have hΦs : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hv : ∀ p v, fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := fun p v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p
        (Φ.symm.contMDiff.contDiff.differentiable (by simp) _) (hΦs.differentiable (by simp) p),
      show (Φ.symm ∘ Φ : _ → _) = id from funext Φ.symm_apply_apply, fderiv_id]
    rfl
  have hw : ∀ p u w, wedge (c₀ (Φ p)) (fderiv ℝ Φ p u) (fderiv ℝ Φ p w) =
      wedge (S.coframe p) u w := fun p u w => by
    simp only [wedge, c₀, ContinuousLinearMap.comp_apply, Diffeomorph.symm_apply_apply, hv]
  have hsl : ∀ t x, (x, t) ∈ Φ '' S.carrier ↔ (h.symm x, t) ∈ S.carrier := fun t x =>
    ⟨fun ⟨p, hp, e⟩ => by
        have : Φ.symm (x, t) = p := by rw [← e, Φ.symm_apply_apply]
        show Φ.symm (x, t) ∈ S.carrier
        rwa [this],
      fun hp => ⟨_, hp, Φ.apply_symm_apply (x, t)⟩⟩
  -- charts over heights where the surface is a cylinder
  have hcyl : ∀ (I : Set ℝ) (n : ℕ) (L L' : Link 𝓘(ℝ, E3) E3 n), IsOpen I →
      (∀ i s, L' i s = h (L i s)) → IsCollarOn S.carrier S.coframe I L →
      (∀ τ ∈ I, ∀ i s, c (L' i s, τ) = collarCoframe (deriv (L' i) s) ∨
        c (L' i s, τ) = c₀ (L' i s, τ)) →
      ∀ p ∈ Φ '' S.carrier, p.2 ∈ I →
        ∃ V φ, IsPositiveChart (Φ '' S.carrier) c V φ ∧ p ∈ φ '' V := by
    intro I n L L' hI he hcol hc p hp hpI
    have hcar : ∀ t ∈ I, ∀ x, (x, t) ∈ Φ '' S.carrier ↔ x ∈ L'.carrier := fun t ht' x => by
      rw [hsl, (hcol t ht').1, mem_carrier_image_link h he]
    obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 ((hcar p.2 hpI p.1).1 hp)
    have hch : IsPositiveChart {q : E3 × ℝ | q.1 ∈ L'.carrier} c
        (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (L' i q.1, q.2)) := by
      refine isPositiveChart_cylinderMap L' c i hI s₀ le_rfl fun τ hτ s => ?_
      rcases hc τ hτ i s with e | e <;> rw [e]
      · exact wedge_collarCoframe_pos (L'.deriv_ne_zero i s)
      · have e1 : ((deriv (L' i) s, 0) : E3 × ℝ) =
            fderiv ℝ Φ (L i s, τ) (deriv (L i) s, 0) := by
          rw [fderiv_spaceProd, deriv_image_link h he]
        have e2 : ((0, 1) : E3 × ℝ) = fderiv ℝ Φ (L i s, τ) (0, 1) := by
          rw [fderiv_spaceProd, map_zero]
        have e3 : ((L' i s, τ) : E3 × ℝ) = Φ (L i s, τ) := by simp [Φ, he]
        rw [e1, e2, e3, hw, (hcol τ hτ).2 i s]
        exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    refine ⟨_, _, hch.of_inter_eq (U₀ := {q | q.2 ∈ I}) (hI.preimage continuous_snd) ?_
      (fun q hq => hq.2) (fun _ _ => rfl), (s₀, p.2), ⟨?_, hpI⟩, Prod.ext hs₀ rfl⟩
    · ext ⟨x, t⟩
      exact and_congr_left fun ht' => (hcar t ht' x).symm
    · constructor <;> linarith [Real.pi_pos]
  refine ⟨{ carrier := Φ '' S.carrier
            coframe := c
            exists_chart' := ?_
            isCompact' := ?_
            bottom' := ⟨ε / 2, div_pos hεpos zero_lt_two, fun t ht' => ⟨fun x => ?_, fun i s => ?_⟩⟩
            top' := ⟨ε / 2, div_pos hεpos zero_lt_two, fun t ht' => ⟨fun x => ?_, fun i s => ?_⟩⟩ },
                rfl⟩
  · intro p hp
    by_cases h0 : p.2 < ε
    · refine hcyl (Iio ε) n₀ L₀ L₀' isOpen_Iio h₀
        (fun t ht' => hb t (lt_of_lt_of_le ht' hε0)) (fun τ hτ i s => ?_) p hp h0
      by_cases hτ' : τ < ε / 2
      · exact .inl (by simp only [c, if_pos hτ', L₀'.velocityAt_apply])
      · exact .inr (by simp only [c, if_neg hτ',
          if_neg (show ¬ 1 - ε / 2 < τ by rw [mem_Iio] at hτ; linarith)])
    by_cases h1 : 1 - ε < p.2
    · refine hcyl (Ioi (1 - ε)) n₁ L₁ L₁' isOpen_Ioi h₁
        (fun t ht' => ht t (lt_of_le_of_lt (sub_le_sub (by norm_num) hε1) ht')) (fun τ hτ i s => ?_)
            p hp h1
      have hτ0 : ¬ τ < ε / 2 := by rw [mem_Ioi] at hτ; linarith
      by_cases hτ' : 1 - ε / 2 < τ
      · exact .inl (by simp only [c, if_neg hτ0, if_pos hτ', L₁'.velocityAt_apply])
      · exact .inr (by simp only [c, if_neg hτ0, if_neg hτ'])
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' x hx
    have hJ : IsOpen {y : E3 × ℝ | ε / 2 < y.2 ∧ y.2 < 1 - ε / 2} :=
      (isOpen_Ioi (a := ε / 2)).inter (isOpen_Iio (a := 1 - ε / 2)) |>.preimage continuous_snd
    set V' := V ∩ φ ⁻¹' {y | ε / 2 < y.2 ∧ y.2 < 1 - ε / 2}
    have hV' : IsOpen V' := hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen hJ
    have hφ' := hφ.mono inter_subset_left hV'
    refine ⟨V', Φ ∘ φ, hφ'.comp_homeomorph Φ.toHomeomorph hΦs fun r hr => ?_, q, ⟨hq, ?_⟩, rfl⟩
    · have e : c (Φ (φ r)) = c₀ (Φ (φ r)) := by
        simp only [c]
        rw [if_neg (by simp [Φ]; exact hr.2.1.le), if_neg (by simp [Φ]; exact hr.2.2.le)]
      show 0 < wedge (c (Φ (φ r))) (fderiv ℝ Φ _ _) (fderiv ℝ Φ _ _)
      rw [e, hw]
      exact hφ'.wedge_pos hr
    · simp only [Φ, spaceProd_apply, not_lt] at h0 h1
      exact ⟨(half_lt_self hεpos).trans_le h0, by linarith⟩
  · have e : Φ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        Φ '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      ext p
      exact ⟨fun ⟨⟨q, hq, e⟩, hp⟩ => ⟨q, ⟨hq, by rw [← e] at hp; exact hp⟩, e⟩,
        fun ⟨q, ⟨hq, hq'⟩, e⟩ => ⟨⟨q, hq, e⟩, by rw [← e]; exact hq'⟩⟩
    rw [e]
    exact S.isCompact'.image Φ.continuous
  · rw [hsl, (hb t (by linarith)).1, mem_carrier_image_link h h₀]
  · simp only [c, if_pos ht', L₀'.velocityAt_apply]
  · rw [hsl, (ht t (by linarith)).1, mem_carrier_image_link h h₁]
  · simp only [c, if_neg (show ¬ t < ε / 2 by linarith), if_pos ht', L₁'.velocityAt_apply]

end LinkCobordism

end Knot

end
