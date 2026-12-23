/-
Isotopies lifted from the plane.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Isotopies lifted along coordinates of phase and point

Coordinates of a phase of period `2π` and a point of an open set of the plane carry an isotopy of
the plane supported in a compact subset of the open set to an isotopy of the manifold which keeps
the phases.

## Main results

* `HandleCalculus.Calculus.exists_isIsotopicToIdIn_lift`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Calculus

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) F]
  [IsManifold (𝓡 3) ∞ F] [T2Space F] {P : ℝ × ℂ → F} {D K : Set ℂ}

/-- **The lift.** An isotopy of the plane that moves nothing outside the compact set `K` is
carried by the coordinates to one supported over `K`. -/
theorem exists_isIsotopicToIdIn_lift (hD : IsOpen D)
    (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P (univ ×ˢ D))
    (hbij : ∀ p : ℝ × ℂ, p.2 ∈ D →
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) P p))
    (hper : ∀ w, Periodic (fun s => P (s, w)) (2 * π))
    (hinj : ∀ p p' : ℝ × ℂ, p.2 ∈ D → p'.2 ∈ D → P p = P p' →
      p.2 = p'.2 ∧ ∃ z : ℤ, p.1 = p'.1 + z * (2 * π))
    {G G' : ℝ → ℂ → ℂ} (hG : ContDiff ℝ ∞ fun q : ℝ × ℂ => G q.1 q.2)
    (hG' : ContDiff ℝ ∞ fun q : ℝ × ℂ => G' q.1 q.2) (hl : ∀ t, LeftInverse (G' t) (G t))
    (hr : ∀ t, LeftInverse (G t) (G' t)) (hG0 : ∀ w, G 0 w = w) (hK : IsCompact K) (hKD : K ⊆ D)
    (hfix : ∀ t, ∀ w ∉ K, G t w = w) :
    ∃ H : F → F, Canon.IsIsotopicToIdIn (𝓡 3) (P '' (univ ×ˢ K)) H ∧
      ∀ p : ℝ × ℂ, p.2 ∈ D → H (P p) = P (p.1, G 1 p.2) := by
  classical
  have hUo : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have hloc : ∀ p : ℝ × ℂ, p.2 ∈ D →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hUo.mem_nhds ⟨mem_univ _, hp⟩) fun q hq =>
        hP.contMDiffAt (hUo.mem_nhds hq)) (hbij p hp)
  have hC : IsCompact (P '' (univ ×ˢ K)) := by
    have e : P '' (univ ×ˢ K) = P '' (Icc 0 (2 * π) ×ˢ K) := by
      refine subset_antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
      rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨s', hs', he⟩ := (hper w).exists_mem_Ico₀ two_pi_pos s
      exact ⟨(s', w), ⟨Ico_subset_Icc_self hs', hw⟩, he.symm⟩
    rw [e]
    exact (isCompact_Icc.prod hK).image_of_continuousOn
      (hP.continuousOn.mono (prod_mono (subset_univ _) hKD))
  have hfix' : ∀ t, ∀ w ∉ K, G' t w = w := fun t w hw => by
    conv_lhs => rw [← hfix t w hw]
    exact hl t w
  have hmap : ∀ g : ℝ → ℂ → ℂ, (∀ t, Injective (g t)) → (∀ t, ∀ w ∉ K, g t w = w) →
      ∀ t, MapsTo (g t) D D := fun g hgi hg t w hw => by
    by_contra hn
    exact hn (by rwa [hgi t (hg t _ fun hm => hn (hKD hm))])
  set E : (ℝ → ℂ → ℂ) → ℝ → F → F := fun g t y =>
    if h : ∃ p : ℝ × ℂ, p.2 ∈ D ∧ P p = y then P (h.choose.1, g t h.choose.2) else y with hE
  have hEP : ∀ g t (p : ℝ × ℂ), p.2 ∈ D → E g t (P p) = P (p.1, g t p.2) := fun g t p hp => by
    have h : ∃ q : ℝ × ℂ, q.2 ∈ D ∧ P q = P p := ⟨p, hp, rfl⟩
    obtain ⟨e, z, hz⟩ := hinj _ p h.choose_spec.1 hp h.choose_spec.2
    simp only [hE, dif_pos h, e, hz]
    exact (hper _).int_mul z p.1
  have hout : ∀ g : ℝ → ℂ → ℂ, (∀ t, ∀ w ∉ K, g t w = w) →
      ∀ t, ∀ y ∉ P '' (univ ×ˢ K), E g t y = y := fun g hg t y hy => by
    by_cases h : ∃ p : ℝ × ℂ, p.2 ∈ D ∧ P p = y
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hEP g t p hp, hg t _ fun hw => hy ⟨p, ⟨mem_univ _, hw⟩, rfl⟩]
    · simp only [hE, dif_neg h]
  have hsm : ∀ g : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => g q.1 q.2) →
      (∀ t, Injective (g t)) → (∀ t, ∀ w ∉ K, g t w = w) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × F => E g q.1 q.2 := by
    rintro g hg hgi hgK ⟨t, y⟩
    by_cases hy : y ∈ P '' (univ ×ˢ K)
    · obtain ⟨p, ⟨-, hw⟩, rfl⟩ := hy
      have hL := hloc p (hKD hw)
      have hL0 : hL.localInverse (P p) = p := hL.localInverse_left_inv hL.localInverse_mem_target
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun q : ℝ × F => ((hL.localInverse q.2).1, g q.1 (hL.localInverse q.2).2)) (t, P p) := by
        have hi := hL.localInverse_contMDiffAt.comp (t, P p)
          (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓡 3))
        exact hi.fst.prodMk (hg.contMDiff.contMDiffAt.comp (t, P p)
          (contMDiffAt_fst.prodMk_space hi.snd))
      have h2 := hP.contMDiffAt (hUo.mem_nhds
        (show ((hL.localInverse (P p)).1, g t (hL.localInverse (P p)).2) ∈ univ ×ˢ D from
          ⟨mem_univ _, hmap g hgi hgK t (by rw [hL0]; exact hKD hw)⟩))
      refine (h2.comp (t, P p) h1).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ y in 𝓝 (P p), (hL.localInverse y).2 ∈ D ∧ P (hL.localInverse y) = y := by
        refine Filter.Eventually.and ?_ hL.localInverse_eventuallyEq_right
        exact (continuous_snd.continuousAt.comp hL.localInverse_contMDiffAt.continuousAt).tendsto
          |>.eventually (hD.mem_nhds (by rw [comp_apply, hL0]; exact hKD hw))
      filter_upwards [(continuous_snd.tendsto (t, P p)).eventually hev] with q hq
      conv_lhs => rw [← hq.2]
      exact hEP g _ _ hq.1
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually
        (hC.isClosed.isOpen_compl.mem_nhds hy)] with q hq
      exact hout g hgK _ _ hq
  have hinv : ∀ g g' : ℝ → ℂ → ℂ, (∀ t, LeftInverse (g t) (g' t)) →
      (∀ t, MapsTo (g' t) D D) → ∀ t y, E g t (E g' t y) = y := fun g g' hgg hm t y => by
    by_cases h : ∃ p : ℝ × ℂ, p.2 ∈ D ∧ P p = y
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hEP g' t p hp, hEP g t (p.1, g' t p.2) (hm t hp), hgg t]
    · simp only [hE, dif_neg h]
  have hi : ∀ t, Injective (G t) := fun t => (hl t).injective
  have hi' : ∀ t, Injective (G' t) := fun t => (hr t).injective
  have hs := hsm G hG hi hfix
  have hs' := hsm G' hG' hi' hfix'
  let Φ : ℝ → F ≃ₘ⟮𝓡 3, 𝓡 3⟯ F := fun t =>
    { toFun := E G t
      invFun := E G' t
      left_inv := hinv G' G hl (hmap G hi hfix) t
      right_inv := hinv G G' hr (hmap G' hi' hfix') t
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs'.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ 1, ⟨Φ, hs, hs', fun y => ?_, rfl, _, hC, subset_rfl, hout G hfix⟩, hEP G 1⟩
  show E G 0 y = y
  by_cases h : ∃ p : ℝ × ℂ, p.2 ∈ D ∧ P p = y
  · obtain ⟨p, hp, rfl⟩ := h
    rw [hEP G 0 p hp, hG0]
  · simp only [hE, dif_neg h]

end HandleCalculus.Calculus

end
