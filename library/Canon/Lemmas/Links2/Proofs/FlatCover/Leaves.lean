/-
Closed leaves and minimality for the flat structures of the proofs and for the official ones.
-/
import Canon.Lemmas.Links2.HalfTranslation.DescentLeaves
import Canon.Lemmas.Links2.Proofs.FlatCover.Covering
import Canon.Lemmas.Links2.Proofs.FlatCover.Segments
import Canon.Lemmas.Surface.FlatCover.LiftBasic
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Closed leaves and minimality

The proofs describe the leaves of the horizontal foliation of a surface `S` by the universal
covering `X` and its deck transformations. Their conditions on these leaves are the official ones
for the half-translation structure of `S`.

## Main results

* `Published2.Links.FlatCover.descends`: the half-translation structure of `X` gives one of `S`.
* `Published2.Links.FlatCover.noInvariantLeaf_iff`: there is no closed leaf.
* `Published2.Links.FlatCover.isMinimal_iff`: the foliation is uniformly minimal.
-/

open Complex Filter Set Topology

namespace Published2.Links.FlatCover

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  (D : Surface.FlatCover G X) {π : X → S}

/-- If a deck transformation `δ` carries a point of a horizontal line to another point of the line,
then the line lies over a closed leaf. -/
theorem exists_periodic_of_smul_eq [T2Space X] (hp : IsQuotientCoveringMap π G) {g : ℝ → X}
    (hg : D.IsHSeg g univ) {δ : G} {a b : ℝ} (hab : a ≠ b) (h : δ • g a = g b) :
    ∃ T > 0, Function.Periodic (π ∘ g) T := by
  obtain ⟨σ, hσ⟩ := Surface.FlatCover.exists_eqOn_comp_affine (D.natural_smul hg δ) hg
    (mem_image_of_mem ofReal (mem_univ a)) (mem_image_of_mem ofReal (mem_univ b)) h
  have key : ∀ t : ℝ, g t = δ • g (((σ : ℤ) : ℝ) * (t - b) + a) := fun t => by
    have := hσ _ Subset.rfl (isPreconnected_univ.image _ continuous_ofReal.continuousOn)
      (mem_image_of_mem ofReal (mem_univ b)) (forall_mem_image.2 fun t _ =>
        ⟨((σ : ℤ) : ℝ) * (t - b) + a, mem_univ _, by push_cast; rfl⟩)
      (mem_image_of_mem ofReal (mem_univ t))
    simpa using this
  rcases Int.units_eq_one_or σ with rfl | rfl
  · -- the deck transformation translates the line
    have hT : Function.Periodic (π ∘ g) (a - b) := fun t => by
      have := key t
      simp only [Units.val_one, Int.cast_one, one_mul] at this
      rw [Function.comp_apply, Function.comp_apply, this, hp.map_smul]
      congr 2
      ring
    rcases hab.lt_or_gt with h | h
    · exact ⟨b - a, sub_pos.2 h, by simpa using hT.neg⟩
    · exact ⟨a - b, sub_pos.2 h, hT⟩
  · -- the deck transformation would turn the line around a point
    exfalso
    have hm : ∀ t : ℝ, g t = δ • g (a + b - t) := fun t => by
      have := key t
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at this
      rw [this]
      congr 2
      ring
    have hδ : δ = 1 := hp.eq_one_of_smul_eq (e := g ((a + b) / 2)) <| by
      conv_rhs => rw [hm]
      congr 2
      ring
    subst hδ
    simp only [one_smul] at hm
    obtain ⟨e, -, τ, c, he⟩ := (isHSeg_iff D).1 hg ((a + b) / 2) (mem_univ _)
    rw [nhdsWithin_univ] at he
    have hr : Tendsto (fun t : ℝ => a + b - t) (𝓝 ((a + b) / 2)) (𝓝 ((a + b) / 2)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have := ((he.and (hr.eventually he)).filter_mono (nhdsWithin_le_nhds (s := {(a + b) / 2}ᶜ))).and
      eventually_mem_nhdsWithin
    obtain ⟨t, ⟨⟨-, h1⟩, -, h2⟩, ht⟩ := this.exists
    rw [← hm t, h1] at h2
    have hτ : ((τ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 τ.ne_zero
    have h3 : (t : ℂ) = ((a + b - t : ℝ) : ℂ) := mul_left_cancel₀ hτ (add_right_cancel h2)
    have h4 : t = a + b - t := ofReal_injective h3
    exact ht (show t = (a + b) / 2 by linarith)

/-- The half-translation structure of a covering `π : X → S` with the group `G` gives one of `S`. -/
theorem descends [T2Space X] (hp : IsQuotientCoveringMap π G) :
    HalfTranslation.Descends (toFlatStructure D) π :=
  have := hp.toContinuousConstSMul
  HalfTranslation.descends_of_isQuotientCoveringMap hp (isStretch_smul D)

/-- **Closed leaves agree**: for the group `G` of deck transformations of a covering `π : X → S`, no
horizontal leaf closes up in the sense of the proofs exactly when `S` has no closed leaf. -/
theorem noInvariantLeaf_iff [T2Space X] [T2Space S] (hp : IsQuotientCoveringMap π G) :
    D.NoInvariantLeaf ↔ ∀ γ : ℝ → S, ¬ (descends D hp).flatStructure.IsClosedLeaf γ := by
  rw [← not_exists, (descends D hp).exists_isClosedLeaf_iff hp.isCoveringMap, not_exists]
  constructor
  · rintro h g ⟨hg, T, hT, hper⟩
    rw [← isHSeg_iff] at hg
    obtain ⟨hinj, hrange⟩ := h g hg
    have hc : Continuous g := (Surface.IsNatural.continuousOn hg).comp_continuous
      continuous_ofReal fun t => mem_image_of_mem ofReal (mem_univ t)
    obtain ⟨δ, hδ⟩ := hp.exists_smul_eqOn isPreconnected_univ hc.continuousOn
      (hc.comp (continuous_add_const T)).continuousOn (fun t _ => (hper t).symm) (mem_univ 0)
    have hδ' : ∀ t, g (t + T) = δ • g t := fun t => hδ (mem_univ t)
    by_cases h1 : δ = 1
    · have := hinj ((hδ' 0).trans (by rw [h1, one_smul]))
      linarith
    · refine hrange δ h1 (Subset.antisymm ?_ ?_)
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t + T, hδ' t⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨g (t - T), mem_range_self _, by simp only [← hδ', sub_add_cancel]⟩
  · intro h g hg
    have hne : ∀ (δ : G) (a b : ℝ), δ • g a = g b → a = b := fun δ a b hab => by
      by_contra hne
      exact h g ⟨(isHSeg_iff D).1 hg, exists_periodic_of_smul_eq D hp hg hne hab⟩
    refine ⟨fun a b hab => hne 1 a b (by rw [one_smul, hab]), fun δ hδ hr => hδ ?_⟩
    obtain ⟨b, hb⟩ := hr.subset ⟨g 0, mem_range_self 0, rfl⟩
    exact hp.eq_one_of_smul_eq (e := g 0) ((hne δ 0 b hb.symm) ▸ hb.symm)

/-- **Minimality agrees**: for the group `G` of deck transformations of a covering `π : X → S`, the
horizontal foliation is minimal in the sense of the proofs exactly when that of `S` is uniformly
minimal. -/
theorem isMinimal_iff [T2Space X] [T2Space S] (hp : IsQuotientCoveringMap π G) :
    D.IsMinimal ↔ (descends D hp).flatStructure.IsUniformlyMinimal := by
  rw [(descends D hp).isUniformlyMinimal_iff hp.isCoveringMap]
  constructor
  · intro h ε hε
    obtain ⟨H, -, hH⟩ := h ε hε
    refine ⟨H, fun g m hg hm => ?_⟩
    obtain ⟨δ, s, hs, t, ht, hst⟩ := hH g m ((isHSeg_iff D).2 hg) ((isVSeg_iff D).2 hm)
    exact ⟨s, hs, t, ht, by rw [hst, hp.map_smul]⟩
  · intro h ε hε
    obtain ⟨L, hL⟩ := h ε hε
    refine ⟨max L 1, lt_max_of_lt_right one_pos, fun g m hg hm => ?_⟩
    have hsub : Icc 0 L ⊆ Icc 0 (max L 1) := Icc_subset_Icc_right (le_max_left _ _)
    obtain ⟨s, hs, t, ht, hst⟩ := hL g m ((isHSeg_iff D).1 (hg.mono hsub))
      ((isVSeg_iff D).1 hm)
    obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.1 hst
    exact ⟨δ, s, hsub hs, t, ht, hδ.symm⟩

end Published2.Links.FlatCover
