/-
The rigid discs with two positive punctures can be counted.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismGluing
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ExistsCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RigidDoubles
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedDoubleKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.IsolatedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.RigidDoubles
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# Counts of discs with two positive punctures

The rigid discs with two positive punctures of a generic link and of a generic cobordism have signs,
and there are finitely many with given positive chords.  So they can be counted.

## Main results

* `KnotContact.CountData.IsGenericProduct.nonempty_productCount`: counts for links.
* `KnotContact.Cobordism.IsGenericProduct.nonempty_productCount`: counts for cobordisms.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- The conormal of a knot does not meet the fibre over a point off the knot. -/
theorem disjoint_conormalCone_fibreCone {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p) :
    Disjoint (conormalCone K) (fibreCone p) :=
  disjoint_left.2 fun _ ⟨_, s, hs, _⟩ hx => hp s (hs.trans hx.1)

namespace CountData.IsGenericProduct

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}

/-- Rigid discs of a link with two positive punctures have signs. -/
theorem exists_hasSign_product (h : M.IsGenericProduct cocap J)
    {D : (M.productKind cocap J).Disc} (hD : (M.productKind cocap J).IsRigid D) :
    ∃ σ, (M.productKind cocap J).HasSign D σ := by
  have hcap : ∀ c, IsCapping J c (M.cap c) := by simpa only [h.chord_eq] using h.isCapping
  have hdim : D.1.dimension = 1 := by
    have h1 := dimension_eq D
    have h2 : ((M.productKind cocap J).top D).1.degree + ((M.productKind cocap J).top D).2.degree =
      ∑ i, ((M.productKind cocap J).chord D i).degree + 1 := hD
    zify at h2
    linarith
  have hreg := h.isRegular_product D
  refine (D.1.existsUnique_hasSign_target h.hasMorseLinkChords hreg hdim (hcap _)
    fun i => ?_).exists
  obtain ⟨D, n, ⟨a, c⟩, hn, ⟨_, ha, _⟩, hl, hc⟩ := D
  obtain ⟨i, rfl⟩ := (finCongr hn).surjective i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [LinkDisc.insertedAt, hl] using (h.isCocapping a ha).1
  · simpa [LinkDisc.insertedAt, hc] using hcap (c i)

/-- **There is a count** of the rigid discs of a link with two positive punctures. -/
theorem nonempty_productCount (h : M.IsGenericProduct cocap J) :
    Nonempty (M.productKind cocap J).Count := by
  obtain ⟨R₁, hR₁⟩ := h.exists_isRealisedDouble
  obtain ⟨N, R₂, hR₂⟩ := h.isAdmissible.exists_isGluingSetting h.hasMorseLinkChords
  obtain ⟨δ, hG⟩ := hR₂ (max R₁ R₂) (le_max_right _ _)
  obtain ⟨hs, h𝒟⟩ := hR₁ (max R₁ R₂) (le_max_left _ _)
  have hS := hs.toIsSetting
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine DiscKind.nonempty_count _ (h𝒟.exists_finset (r := 1)
    (degX := fun a => (a.1.degree + a.2.degree : ℤ)) (deg := fun c => (c.degree : ℤ)) hS hT
      (fun i h0 h1 => fst_map_neg_one_ne i (h1.trans h0.symm)) (fun D => ?_)
      (fun a k e b b' u ha hu => ?_) fun D hD => ?_) (fun D hD => h.exists_hasSign_product hD)
        fun D _ => ?_
  · exact_mod_cast Iff.rfl
  · obtain ⟨s, hs'⟩ := hS.exists_starLimit_of_sides (isLagrangianCone_conormalCone K)
      (isLagrangianCone_fibreCone p)
      (disjoint_conormalCone_fibreCone h.hasMorseLinkChords.notMem) (fun n => (hu n).1)
      (fun n => ⟨hT, (hu n).2.1⟩) (h𝒟.action_pos.1 a.1) (fun n => (hu n).2.2) (deg := linkDegree)
      (fun T hT m b c e w hw hs hne => h.sum_linkDegree_lt hS hT hw hs hne) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, linkDegree_flip, h.linkDegree_cylinder]
        linarith)
    refine ⟨s, hs', 1, one_pos, ?_⟩
    rw [Target.scale_one]
    exact s.mem_target
  · obtain ⟨σ, hσ⟩ := h.exists_hasSign_product hD
    obtain ⟨E, hE, -⟩ := h.isSignedDouble h𝒟 hG.isRetraction hT (eqOn_refl _ _) D σ hD hσ
    exact hE.eventually_isMoved hG hT h𝒟
  · obtain ⟨u, -, hu, hA⟩ := h𝒟.exists_isDoubleDisc D
    obtain ⟨A, hA'⟩ := (hs.isFramedDisc hu.2.1).exists_hasClasses hu.1
    exact ⟨_, _, (hA _ _).2 ⟨A, hA', rfl, rfl⟩⟩

end CountData.IsGenericProduct

namespace Cobordism.IsGenericProduct

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}

/-- Rigid discs of a cobordism with two positive punctures have signs. -/
theorem exists_hasSign_product (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    {D : (C.countProductKind M₁ M₀ τ cocap₁).Disc}
    (hD : (C.countProductKind M₁ M₀ τ cocap₁).IsRigid D) :
    ∃ σ, (C.countProductKind M₁ M₀ τ cocap₁).HasSign D σ := by
  have hcap₁ : ∀ c, IsCapping J₁ c (M₁.cap c) := by
    simpa only [h.upper_product.chord_eq] using h.upper.isCapping
  have hcap₀ : ∀ c, IsCapping J₀ c (M₀.cap c) := by
    simpa only [h.lower_product.chord_eq] using h.lower.isCapping
  have hdim := sum_elim_degree D
  have h1 : ((C.countProductKind M₁ M₀ τ cocap₁).top D).1.degree +
    ((C.countProductKind M₁ M₀ τ cocap₁).top D).2.degree =
      ∑ i, ((C.countProductKind M₁ M₀ τ cocap₁).chord D i).degree := hD
  zify at h1
  refine (D.1.existsUnique_hasSign h.isShort h.lower.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords (h.isRegular_product D)
    ?_ (hcap₁ _) fun i => ?_).exists
  · rw [hdim]
    change (((C.countProductKind M₁ M₀ τ cocap₁).top D).1.degree : ℤ) + _ = 0
    linarith
  · obtain ⟨D, n, ⟨a, c⟩, hn, ⟨_, ha, _⟩, hl, hc⟩ := D
    obtain ⟨i, rfl⟩ := (finCongr hn).surjective i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [hl] using (h.upper_product.isCocapping a ha).1
    · simpa [hc] using hcap₀ (c i)

/-- The degrees of the chords count the discs of a cobordism with two positive ends. -/
theorem isSidedLevelDegree (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀) {f : Phase → ℝ}
    {κ R : ℝ} (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) :
    IsSidedLevelDegree (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) cylinderDegree (range Sum.inr) := by
  intro T hT m b c e w hw hsides hne
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ | ⟨-, ⟨h1, h2⟩, h3⟩ | ⟨-, ⟨h1, h2⟩, h3⟩ := h.levels hs hT hw hsides hne
  · exact .inl ⟨fun i => iff_of_false (h2 i) h1, h3⟩
  · exact .inl ⟨fun i => iff_of_true (h2 i) h1, h3⟩
  · exact .inr ⟨h1, h2, h3⟩

/-- **There is a count** of the rigid discs of a cobordism with two positive punctures. -/
theorem nonempty_productCount (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀) :
    Nonempty (C.countProductKind M₁ M₀ τ cocap₁).Count := by
  obtain ⟨f, κ, R, hs⟩ := h.exists_isProductSetting
  replace hs := hs R le_rfl
  obtain ⟨N, δ, hG⟩ := hs.toIsCountSetting.exists_isGluingSetting h.toIsGeneric
  have hS := hG.toIsSetting
  have h𝒟 := hs.isRealisedDouble
  have hT : (⟨C.acs, f⟩ : Target) ∈ cobordismTargets C f κ :=
    .inr (.inr ⟨1, one_pos, Target.scale_one _ ▸ .refl _⟩)
  refine DiscKind.nonempty_count _ (h𝒟.exists_finset (r := 0)
    (degX := fun a => (a.1.degree + a.2.degree : ℤ)) (deg := fun c => (c.degree : ℤ)) hS hT
      (fun i h0 h1 => C.fst_map_neg_one_ne κ i (h1.trans h0.symm)) (fun D => ?_)
      (fun a k e b b' u ha hu => ?_) fun D hD => ?_) (fun D hD => h.exists_hasSign_product hD)
        fun D _ => ?_
  · rw [add_zero]
    exact_mod_cast Iff.rfl
  · have hr : cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder a.1)) = ∑ i, cylinderDegree
        ((Fin.snoc (fun i => .inl (M₀.cylinder (e i))) (Sum.map flipCylinder flipCylinder
          (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _) i) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, cylinderDegree_flip]
      simp only [cylinderDegree, Sum.elim_inl, Sum.elim_inr, h.lower_product.linkDegree_cylinder,
        h.upper_product.linkDegree_cylinder]
      linarith
    have hL₀ := isLagrangianCone_conormalCone K₀
    have hL₁ := isLagrangianCone_fibreCone p₀
    obtain ⟨s, hs'⟩ := hS.exists_starLimit_of_levels hL₀ hL₁
      (disjoint_conormalCone_fibreCone h.lower.hasMorseLinkChords.notMem)
      (fun n => (hu n).1) (fun n => ⟨hT, (hu n).2.1⟩) (h𝒟.action_pos.1 a.1) (fun n => (hu n).2.2)
      (h.isSidedLevelDegree hs) (Fin.lastCases (by simp) fun i => by simp [Fin.castSucc_ne_last])
      hr.le
    refine ⟨s, hs', ?_⟩
    have h1 : ∑ i, cylinderDegree (s.chord i) = _ := (Finset.sum_congr rfl fun i _ =>
      (s.sum_eq_of_notMem cylinderDegree (by simp [hs'])).symm).trans
        ((Finset.sum_fiberwise _ _ _).trans hr.symm)
    obtain ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨h2, -⟩ := h.levels hs s.mem_target s.isEndDisc
      (s.pos_or_hasSides hL₀ hL₁ (fun n => (hu n).2.2) hS) s.action_lt
    · exact absurd h1 h2.ne
    · exact absurd h1 h2.ne
    · exact h2
  · obtain ⟨σ, hσ⟩ := h.exists_hasSign_product hD
    obtain ⟨E, hE, -⟩ := h.isSignedDouble h𝒟 hG.isRetraction hT (eqOn_refl _ _) D σ hD hσ
    exact hE.eventually_isMoved hG hT h𝒟
  · obtain ⟨u, -, hu, hA⟩ := h𝒟.exists_isDoubleDisc D
    obtain ⟨A, hA'⟩ := (hs.isFramedSetting.isFramedDisc hu.2.1).exists_hasClasses hu.1
    exact ⟨_, _, (hA _ _).2 ⟨A, hA', rfl, rfl⟩⟩

end Cobordism.IsGenericProduct

end KnotContact

end
