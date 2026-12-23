/-
Two copies of a collar that cover it and overlap in a collar.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.NeckStretch
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Dictionary

/-!
# Stretching the neck of a boundary

The collar of an open or closed boundary is covered by two copies of itself, which overlap in the
outer part of the first and the inner part of the second.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_neck`
-/

open Set Filter Topology Function Manifold TopologicalSpace StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {c o : ℕ}

/-- The centre of the collar of a boundary. -/
def collarCentre (k : Fin c ⊕ Fin o) : Plane := k.elim (fun _ => !₂[9, 0]) fun _ => 0

theorem collarRadius_eq (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) :
    collarRadius k x = ‖x.1 - collarCentre k‖ := by
  rcases k with k | k
  · rfl
  · exact congrArg norm (sub_zero x.1).symm

/-- A map to a collar is smooth if its coordinates are. -/
theorem contMDiffWithinAt_opens {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens (EuclideanHalfSpace 2)} {f : M → U} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y => (f y).1.1) s x) :
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine (((𝓡∂ 2).contMDiffOn_symm _ (mem_range_self (f x).1)).comp x hf
    fun y _ => mem_range_self (f y).1).congr (fun y _ => ?_) ?_
  · exact ((𝓡∂ 2).left_inv (f y).1).symm
  · exact ((𝓡∂ 2).left_inv (f x).1).symm

/-- The coordinates of a point of a collar, moved along its ray from the centre, are those of a
point of the half-plane. -/
theorem zero_le_add_smul {k : Fin c ⊕ Fin o} {v : Plane} (h : ‖v‖ < 8) {r : ℝ} (hr : 0 < r)
    (hv : 0 ≤ (collarCentre k + r • v) 0) : 0 ≤ (collarCentre k + v) 0 := by
  rcases k with k | k
  · have h1 := (abs_le.1 (PiLp.norm_apply_le v 0)).1
    show (0 : ℝ) ≤ 9 + v 0
    linarith
  · have h1 : 0 ≤ r * v 0 := by simpa [collarCentre] using hv
    simpa [collarCentre] using nonneg_of_mul_nonneg_right h1 hr

/-- A diffeomorphism of the plane that keeps the rays gives an embedding of a collar. -/
theorem exists_isLocalDiffeomorph_of_rays (k : Fin c ⊕ Fin o) {F G : Plane → Plane}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hGF : ∀ v, G (F v) = v) (hFG : ∀ v, F (G v) = v)
    (hr : ∀ v, ∃ c : ℝ, 0 < c ∧ F v = c • v)
    (hn : ∀ v, 1 < ‖v‖ → ‖v‖ < 8 → 1 < ‖F v‖ ∧ ‖F v‖ < 8) :
    ∃ f : collar k → collar k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f ∧
      (∀ z, (f z).1.1 = collarCentre k + F (z.1.1 - collarCentre k)) ∧
        ∀ u : collar k, 1 < ‖G (u.1.1 - collarCentre k)‖ → ‖G (u.1.1 - collarCentre k)‖ < 8 →
          ∃ z, f z = u ∧ z.1.1 = collarCentre k + G (u.1.1 - collarCentre k) := by
  have hm : ∀ v : Plane, 0 ≤ (collarCentre k + v) 0 → 1 < ‖v‖ ∧ ‖v‖ < 8 →
      ∃ z : collar k, z.1.1 = collarCentre k + v := fun v h0 h => by
    refine ⟨⟨⟨collarCentre k + v, h0⟩, ?_⟩, rfl⟩
    show 1 < collarRadius k _ ∧ collarRadius k _ < 8
    rw [collarRadius_eq, add_sub_cancel_left]
    exact h
  have hz : ∀ z : collar k, 1 < ‖z.1.1 - collarCentre k‖ ∧ ‖z.1.1 - collarCentre k‖ < 8 :=
      fun z => by
    rw [← collarRadius_eq]
    exact z.2
  have hz0 : ∀ z : collar k, 0 ≤ (collarCentre k + (z.1.1 - collarCentre k)) 0 := fun z => by
    rw [add_sub_cancel]
    exact z.1.2
  have hf : ∀ z : collar k, ∃ w : collar k, w.1.1 = collarCentre k + F (z.1.1 - collarCentre k) :=
    fun z => by
      obtain ⟨c, hc, h⟩ := hr (z.1.1 - collarCentre k)
      refine hm _ (zero_le_add_smul (hn _ (hz z).1 (hz z).2).2 (inv_pos.2 hc) ?_)
        (hn _ (hz z).1 (hz z).2)
      rw [h, inv_smul_smul₀ hc.ne']
      exact hz0 z
  choose f hf using hf
  have hg : ∀ u : collar k, ∃ w : collar k, 1 < ‖G (u.1.1 - collarCentre k)‖ ∧
      ‖G (u.1.1 - collarCentre k)‖ < 8 → w.1.1 = collarCentre k + G (u.1.1 - collarCentre k) :=
    fun u => by
      by_cases h : 1 < ‖G (u.1.1 - collarCentre k)‖ ∧ ‖G (u.1.1 - collarCentre k)‖ < 8
      · obtain ⟨c, hc, h'⟩ := hr (G (u.1.1 - collarCentre k))
        rw [hFG] at h'
        obtain ⟨w, hw⟩ := hm _ (zero_le_add_smul h.2 hc (by rw [← h']; exact hz0 u)) h
        exact ⟨w, fun _ => hw⟩
      · exact ⟨u, fun h' => absurd h' h⟩
  choose g hg using hg
  have hfc : ∀ z, (f z).1.1 - collarCentre k = F (z.1.1 - collarCentre k) := fun z => by
    rw [hf, add_sub_cancel_left]
  have hfg : ∀ u : collar k, 1 < ‖G (u.1.1 - collarCentre k)‖ ∧
      ‖G (u.1.1 - collarCentre k)‖ < 8 → f (g u) = u := fun u hu =>
    Subtype.ext (Subtype.ext (by rw [hf, hg u hu, add_sub_cancel_left, hFG, add_sub_cancel]))
  have hft : ∀ z, 1 < ‖G ((f z).1.1 - collarCentre k)‖ ∧
      ‖G ((f z).1.1 - collarCentre k)‖ < 8 := fun z => by
    rw [hfc, hGF]
    exact hz z
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun z : collar k => z.1.1 :=
    (𝓡∂ 2).contMDiff.comp contMDiff_subtype_val
  have hc : ∀ {P : Plane → Plane}, ContDiff ℝ ∞ P → ContMDiff (𝓡∂ 2)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun z : collar k =>
        collarCentre k + P (z.1.1 - collarCentre k) := fun {P} hP =>
    (contDiff_const.add (hP.comp (contDiff_id.sub contDiff_const))).contMDiff.comp hs
  refine ⟨f, fun z => ⟨⟨⟨f, g, univ, {u | 1 < ‖G (u.1.1 - collarCentre k)‖ ∧
    ‖G (u.1.1 - collarCentre k)‖ < 8}, fun z _ => hft z, fun _ _ => mem_univ _,
    fun z _ => Subtype.ext (Subtype.ext ?_), fun u hu => hfg u hu⟩, isOpen_univ, ?_, ?_, ?_⟩,
    mem_univ _, fun _ _ => rfl⟩, hf, fun u h1 h2 => ⟨g u, hfg u ⟨h1, h2⟩, hg u ⟨h1, h2⟩⟩⟩
  · rw [hg _ (hft z), hfc, hGF, add_sub_cancel]
  · have hc : Continuous fun u : collar k => ‖G (u.1.1 - collarCentre k)‖ :=
      (hG.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).sub
        continuous_const)).norm
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · exact fun z _ => contMDiffWithinAt_opens ((hc hF z).congr_of_eventuallyEq
      (.of_forall hf)).contMDiffWithinAt
  · exact fun u hu => contMDiffWithinAt_opens ((hc hG u).contMDiffWithinAt.congr
      (fun u hu => hg u hu) (hg u hu))

/-- A collar is covered by two copies of itself that overlap in the outer part of the first and the
inner part of the second.  The first copy keeps the points of small radius, the second those of
large radius. -/
theorem exists_neck (k : Fin c ⊕ Fin o) : ∃ p q : collar k → collar k,
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p ∧ Injective p ∧
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ q ∧ Injective q ∧
    (∀ u, u ∈ range p ∨ u ∈ range q) ∧ (∀ z : collar k, collarRadius k z ≤ 2 → p z = z) ∧
    (∀ w : collar k, 4 ≤ collarRadius k w → q w = w) ∧
      ∀ z w, p z = q w ↔ z.1.1 - collarCentre k = (4 : ℝ) • (w.1.1 - collarCentre k) := by
  obtain ⟨φ, ψ, hφ, hψ, hφm, hψm, hψφ, hφψ, hφ2, hφ4⟩ := exists_stretchProfile
  have hψ2 : ∀ t ≤ 2, ψ t = t := fun t ht => by
    conv_lhs => rw [← hφ2 t ht]
    exact hψφ t
  have hψ4 : ∀ t, 4 ≤ t → ψ (4 * t) = t := fun t ht => by rw [← hφ4 t ht, hψφ]
  have h0 : ∀ {ρ : ℝ → ℝ}, StrictMono ρ → (∀ t ≤ 2, ρ t = t) → ∀ t, 0 < t → 0 < ρ t :=
    fun {ρ} hρ h t ht => by simpa [h 0 two_pos.le] using hρ ht
  obtain ⟨F, hF⟩ : ∃ F, F = radialAlong (fun v : Plane => ‖v‖) ψ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = radialAlong (fun v : Plane => ‖v‖) φ := ⟨_, rfl⟩
  have hn : ∀ s : ℝ, 0 ≤ s → ∀ v : Plane, ‖s • v‖ = s * ‖v‖ := fun s hs v => by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hFs : ContDiff ℝ ∞ F := hF ▸ contDiff_radial hψ hψ2
  have hGs : ContDiff ℝ ∞ G := hG ▸ contDiff_radial hφ hφ2
  have hGF : ∀ v, G (F v) = v := fun v => by
    rw [hF, hG]
    exact radialAlong_radialAlong (fun _ => norm_nonneg _) (fun _ => norm_eq_zero.1) hn
      (hψ2 0 two_pos.le) (h0 hψm hψ2) hφψ v
  have hFG : ∀ v, F (G v) = v := fun v => by
    rw [hF, hG]
    exact radialAlong_radialAlong (fun _ => norm_nonneg _) (fun _ => norm_eq_zero.1) hn
      (hφ2 0 two_pos.le) (h0 hφm hφ2) hψφ v
  have hFn : ∀ v, ‖F v‖ = ψ ‖v‖ := fun v => by
    rw [hF]
    exact apply_radialAlong (p := fun v : Plane => ‖v‖) (fun _ => norm_nonneg _)
      (fun _ => norm_eq_zero.1) hn (hψ2 0 two_pos.le) (h0 hψm hψ2) v
  have hGn : ∀ v, ‖G v‖ = φ ‖v‖ := fun v => by
    rw [hG]
    exact apply_radialAlong (p := fun v : Plane => ‖v‖) (fun _ => norm_nonneg _)
      (fun _ => norm_eq_zero.1) hn (hφ2 0 two_pos.le) (h0 hφm hφ2) v
  have hFr : ∀ v, ∃ c : ℝ, 0 < c ∧ F v = c • v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨1, one_pos, by simp [hF, radialAlong]⟩
    · have hv' := norm_pos_iff.2 hv
      refine ⟨_, ?_, by rw [hF, radialAlong]⟩
      field_simp
      linarith [h0 hψm hψ2 _ hv']
  have hF' : ∀ v, v ≠ 0 → F v = (ψ ‖v‖ / ‖v‖) • v := fun v hv => by
    have hv' := (norm_pos_iff.2 hv).ne'
    rw [hF, radialAlong]
    congr 1
    field_simp
    ring
  have h1 : φ 1 = 1 := hφ2 1 (by norm_num)
  have h1' : ψ 1 = 1 := hψ2 1 (by norm_num)
  have h8 : φ 8 = 32 := by rw [hφ4 8 (by norm_num)]; norm_num
  have h8' : ψ 32 = 8 := by rw [← h8, hψφ]
  obtain ⟨p, hp, hpF, hpr⟩ := exists_isLocalDiffeomorph_of_rays k hFs hGs hGF hFG hFr
    fun v hv hv' => by
      rw [hFn]
      exact ⟨h1' ▸ hψm hv, h8' ▸ hψm (hv'.trans (by norm_num))⟩
  obtain ⟨q, hq, hqF, hqr⟩ := exists_isLocalDiffeomorph_of_rays k
    (F := fun v => F ((4 : ℝ) • v)) (G := fun v => (1 / 4 : ℝ) • G v)
    (hFs.comp (contDiff_const_smul _)) ((contDiff_const_smul _).comp hGs)
    (fun v => by simp [hGF, smul_smul]) (fun v => by simp [hFG, smul_smul])
    (fun v => by
      obtain ⟨c, hc, h⟩ := hFr ((4 : ℝ) • v)
      exact ⟨c * 4, by positivity, by rw [h, smul_smul]⟩) fun v hv hv' => by
    rw [hFn, hn 4 (by norm_num)]
    exact ⟨h1' ▸ hψm (by linarith), h8' ▸ hψm (by linarith)⟩
  have hFi : Injective F := LeftInverse.injective hGF
  have hz : ∀ z : collar k, 1 < ‖z.1.1 - collarCentre k‖ ∧ ‖z.1.1 - collarCentre k‖ < 8 :=
      fun z => by
    rw [← collarRadius_eq]
    exact z.2
  have hext : ∀ z w : collar k, z.1.1 - collarCentre k = w.1.1 - collarCentre k → z = w :=
    fun z w h => Subtype.ext (Subtype.ext (sub_left_injective h))
  have hpF' : ∀ z, (p z).1.1 - collarCentre k = F (z.1.1 - collarCentre k) := fun z => by
    rw [hpF, add_sub_cancel_left]
  have hqF' : ∀ z, (q z).1.1 - collarCentre k = F ((4 : ℝ) • (z.1.1 - collarCentre k)) :=
      fun z => by
    rw [hqF, add_sub_cancel_left]
  refine ⟨p, q, hp, fun z w h => hext z w (hFi ?_), hq, fun z w h => hext z w ?_, fun u => ?_,
    fun z hz' => hext _ _ ?_, fun w hw => hext _ _ ?_, fun z w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hpF', h, hpF']
  · refine smul_right_injective _ (four_ne_zero (α := ℝ)) (hFi ?_)
    rw [← hqF', h, hqF']
  · have h3 := hφm (hz u).1
    have h4 := hφm (hz u).2
    rw [h1] at h3
    rw [h8] at h4
    rcases lt_or_ge (φ ‖u.1.1 - collarCentre k‖) 8 with h | h
    · obtain ⟨z, hz, -⟩ := hpr u (by rwa [hGn]) (by rwa [hGn])
      exact .inl ⟨z, hz⟩
    · obtain ⟨z, hz, -⟩ := hqr u (by rw [hn _ (by norm_num), hGn]; linarith)
        (by rw [hn _ (by norm_num), hGn]; linarith)
      exact .inr ⟨z, hz⟩
  · have hz0 := one_pos.trans (hz z).1
    rw [collarRadius_eq] at hz'
    rw [hpF', hF' _ (norm_pos_iff.1 hz0), hψ2 _ hz', div_self hz0.ne', one_smul]
  · have hw0 := one_pos.trans (hz w).1
    rw [collarRadius_eq] at hw
    have h4 : (4 : ℝ) • (w.1.1 - collarCentre k) ≠ 0 :=
      smul_ne_zero four_ne_zero (norm_pos_iff.1 hw0)
    rw [hqF', hF' _ h4, hn 4 (by norm_num), hψ4 _ hw, smul_smul]
    convert one_smul ℝ _
    field_simp
  · exact hFi (by rw [← hpF', h, hqF'])
  · exact hext _ _ (by rw [hpF', hqF', h])

end FurtherNotions.OpenClosedModuli

end
