/-
Discs with a row of holes and a round cut in the same position are carried to each other.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# Round cuts in the same position

The position of a round cut of a disc with a row of holes is given by the numbers of holes to its
left and inside it.  Two round cuts in the same position are carried to each other by a map of the
discs with holes.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_isRowMap`
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- An increasing map of finite sets carries initial parts with as many points to each other. -/
theorem image_eq_of_isInitial {σ : ℝ → ℝ} {s t u : Finset ℝ} (hσ : StrictMonoOn σ u) (hs : s ⊆ u)
    (hs' : ∀ y ∈ s, ∀ z ∈ u, z ≤ y → z ∈ s) (ht : t ⊆ u.image σ)
    (ht' : ∀ y ∈ t, ∀ z ∈ u.image σ, z ≤ y → z ∈ t) (h : s.card = t.card) : s.image σ = t := by
  rw [← Finset.card_image_of_injOn (hσ.injOn.mono hs)] at h
  by_cases hst : s.image σ ⊆ t
  · exact Finset.eq_of_subset_of_card_le hst h.ge
  · obtain ⟨_, hm, hyt⟩ := Finset.not_subset.1 hst
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hm
    refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) h.le).symm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (ht hz)
    refine Finset.mem_image_of_mem σ (hs' y hy w hw ((hσ.le_iff_le hw (hs hy)).1 ?_))
    exact le_of_not_ge fun hyz => hyt (ht' _ hz _ (Finset.mem_image_of_mem σ (hs hy)) hyz)

variable {R R' b r b' r' : ℝ} {a a' : Finset ℂ}

/-- The holes to the left of a round cut, and those to the left or inside, are the first ones. -/
theorem IsRoundCut.isInitial (h : IsRoundCut R a b r) :
    (∀ y ∈ leftHoles a b r, ∀ z ∈ a.image Complex.re, z ≤ y → z ∈ leftHoles a b r) ∧
      ∀ y ∈ leftHoles a b r ∪ innerHoles a b r, ∀ z ∈ a.image Complex.re, z ≤ y →
        z ∈ leftHoles a b r ∪ innerHoles a b r := by
  have hr := h.pos
  simp only [leftHoles, innerHoles, Finset.mem_union, Finset.mem_filter]
  refine ⟨fun y ⟨hy, hyb, hyr⟩ z hz hzy => ⟨hz, by linarith, ?_⟩, fun y hy z hz hzy => ?_⟩
  · rw [abs_of_neg (by linarith)] at hyr ⊢
    linarith
  · rcases h.bounds.2 z (h.mem_image_re.1 hz) with h' | h'
    · exact Or.inr ⟨hz, by linarith⟩
    · refine Or.inl ⟨hz, not_le.1 fun hbz => ?_, by linarith⟩
      rw [abs_of_nonneg (by linarith)] at h'
      rcases hy with ⟨-, hyb, -⟩ | ⟨-, hyb⟩
      · linarith
      · linarith [(abs_lt.1 hyb).2]

/-- **Round cuts in the same position correspond.** -/
theorem exists_isRowMap (hR : IsRowDisc R a) (hR' : IsRowDisc R' a') (h : IsRoundCut R a b r)
    (h' : IsRoundCut R' a' b' r') (ha : a.card = a'.card)
    (hl : (leftHoles a b r).card = (leftHoles a' b' r').card)
    (hi : (innerHoles a b r).card = (innerHoles a' b' r').card) :
    ∃ ρ : ℂ ≃ₜ ℂ, IsRowMap R' a' R a ρ ∧ ρ (-R' * Complex.I) = -R * Complex.I ∧
      ρ '' sphere (b' : ℂ) r' = sphere (b : ℂ) r ∧
      ρ (b' - r' * Complex.I) = b - r * Complex.I := by
  have him : ∀ z ∈ a, z.im = 0 := fun z hz => (hR.mem z hz).1
  have him' : ∀ z ∈ a', z.im = 0 := fun z hz => (hR'.mem z hz).1
  obtain ⟨hrow, hsub⟩ := h.isHoleRow
  obtain ⟨hrow', hsub'⟩ := h'.isHoleRow
  obtain ⟨σ, hσ, hσt⟩ := exists_strictMonoOn ((card_image_re him').trans
    (ha.symm.trans (card_image_re him).symm))
  -- the same holes are to the left and inside
  have hdisj : ∀ (a : Finset ℂ) (b r : ℝ), Disjoint (leftHoles a b r) (innerHoles a b r) :=
    fun a b r => Finset.disjoint_filter.2 fun y _ h h' => lt_asymm h.2 h'
  have hleft : (leftHoles a' b' r').image σ = leftHoles a b r :=
    image_eq_of_isInitial hσ (Finset.filter_subset _ _) h'.isInitial.1
      (hσt ▸ Finset.filter_subset _ _) (hσt ▸ h.isInitial.1) hl.symm
  have hboth : (leftHoles a' b' r' ∪ innerHoles a' b' r').image σ =
      leftHoles a b r ∪ innerHoles a b r :=
    image_eq_of_isInitial hσ (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) h'.isInitial.2 (hσt ▸ Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (hσt ▸ h.isInitial.2) (by
      rw [Finset.card_union_of_disjoint (hdisj a' b' r'),
        Finset.card_union_of_disjoint (hdisj a b r), hl, hi])
  have hpos : ∀ y ∈ a'.image Complex.re, (|y - b'| < r' ↔ |σ y - b| < r) ∧
      (r' < |y - b'| → (y < b' ↔ σ y < b)) := fun y hy => by
    have hm : ∀ s ⊆ a'.image Complex.re, σ y ∈ s.image σ ↔ y ∈ s := fun s hs => by
      rw [Finset.mem_image]
      exact ⟨fun ⟨z, hz, e⟩ => hσ.injOn (hs hz) hy e ▸ hz, fun h => ⟨y, h, rfl⟩⟩
    have h₁ := hm (leftHoles a' b' r') (Finset.filter_subset _ _)
    have h₂ := hm (leftHoles a' b' r' ∪ innerHoles a' b' r')
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hσy : σ y ∈ a.image Complex.re := hσt ▸ Finset.mem_image_of_mem σ hy
    rw [hleft] at h₁
    rw [hboth, Finset.mem_union, Finset.mem_union, h₁] at h₂
    simp only [leftHoles, innerHoles, Finset.mem_filter, hy, hσy, true_and] at h₁ h₂
    have hin : |y - b'| < r' ↔ |σ y - b| < r :=
      ⟨fun h => (h₂.2 (Or.inr h)).resolve_left fun h' => lt_asymm h h'.2,
        fun h => (h₂.1 (Or.inr h)).resolve_left fun h' => lt_asymm h (h₁.2 h').2⟩
    refine ⟨hin, fun hr => ⟨fun hy' => (h₁.2 ⟨hy', hr⟩).1, fun hσ' => (h₁.1 ⟨hσ', ?_⟩).1⟩⟩
    rcases h.bounds.2 _ (h.mem_image_re.1 hσy) with h' | h'
    · linarith [hin.2 (by linarith)]
    · linarith
  obtain ⟨T, hT, hTc, hTp⟩ := hrow'.exists_isHoleMap_circle (hσt ▸ hrow) hσ h'.pos hsub' h.pos
    (hσt ▸ hsub) hpos
  have hcirc := hT.image_circle hrow' (hσt ▸ hrow)
  have hout : T (-R' * Complex.I) = -R * Complex.I := by
    simpa using hT.apply_lowest hrow'.radius_pos
  have hlow := hT.image_lowest hrow'
  rw [hσt, circles_standard him, circles_standard him'] at hcirc
  rw [hσt, lowest_standard him, lowest_standard him'] at hlow
  have hbij : ∀ {A B : Set ℂ}, (∀ z, T z ∈ B ↔ z ∈ A) → BijOn T A B := fun {A B} hAB =>
    ⟨fun z hz => (hAB z).2 hz, T.injective.injOn, fun w hw => ⟨T.symm w, (hAB _).1 (by
      rwa [T.apply_symm_apply]), T.apply_symm_apply w⟩⟩
  refine ⟨T, ⟨T.continuous.continuousOn, hbij fun z => ?_, hbij fun z => ?_, fun z _ =>
    hT.isAxial.orientation z, hcirc, ?_, fun z _ => ?_⟩, hout, image_sphere_eq hTc, hTp⟩
  · rw [← rowDisc_standard him, ← rowDisc_standard him', ← hσt, hT.apply_mem_rowDisc hrow'
      (hσt ▸ hrow)]
  · rw [← openRowDisc_standard him, ← openRowDisc_standard him', ← hσt, hT.apply_mem_openRowDisc
      hrow' (hσt ▸ hrow)]
  · rintro _ (rfl | hp)
    · exact Or.inl hout
    · exact Or.inr (hlow ▸ mem_image_of_mem T hp)
  · exact (sign_nonpos_iff.symm.trans (by rw [hT.isAxial.sign_im])).trans sign_nonpos_iff

end FurtherTheorems.MaximalMarkings
