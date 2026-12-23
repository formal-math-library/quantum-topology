import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.FurtherNotions.TorusExcision.Reglue
import Canon.Lemmas.FurtherProofs.Excision.FoldedField

/-!
# The result of an excision along tori is unique

The collars of the two tori determine the twisted link that cutting and regluing gives.

## Main results

* `FarTopology.Excision.TorusExcision.existsUnique_diffeomorph`: the new manifold.
* `FarTopology.Excision.TorusExcision.preserves_of_diffeomorph`: its orientation, the link and the
  1-manifold.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' X'' : TwistedLink} {D : TorusExcision X X'} {E : TorusExcision X X''}

/-- Between the results of two excisions along the same collars there is a smooth map that respects
the complements of the tori and the new collars. -/
theorem exists_contMDiff (h : D.collar = E.collar) :
    ∃ f : X'.Y → X''.Y, ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ (∀ y ∉ D.tori, f (D.cut y) = E.cut y) ∧
      ∀ i q, f (D.collar' i q) = E.collar' i q := by
  have glue {y : X.Y} (hy : y ∉ D.tori) {i : Fin 2} {q : TorusLine} (e : D.cut y = D.collar' i q) :
      E.cut y = E.collar' i q := by
    obtain ⟨p, s⟩ := q
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [← D.uncut_cut y hy, e, ← D.cut_neg i p s hs,
        D.uncut_cut _ (D.isCollarPair.notMem_coreTori i p hs.ne), h, E.cut_neg i p s hs]
    · exact absurd ((D.isCollarPair'.collar_mem_coreTori_iff i (p, 0)).2 rfl)
        (e ▸ D.mapsTo_cut hy)
    · have k := D.cut_pos i.rev p s hs
      have k' := E.cut_pos i.rev p s hs
      rw [Fin.rev_rev] at k k'
      rw [← D.uncut_cut y hy, e, ← k,
        D.uncut_cut _ (D.isCollarPair.notMem_coreTori i.rev p hs.ne'), h, k']
  have H (w : X'.Y) : ∃ w' : X''.Y, (∀ y ∉ D.tori, D.cut y = w → E.cut y = w') ∧
      ∀ i q, D.collar' i q = w → E.collar' i q = w' := by
    by_cases hw : w ∈ coreTori D.collar'
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
      refine ⟨E.collar' i (p, 0), fun y hy e => glue hy e, fun j q e => ?_⟩
      obtain ⟨rfl, rfl⟩ := D.isCollarPair'.eq_and_eq e
      rfl
    · refine ⟨E.cut (D.uncut w), fun y hy e => by rw [← e, D.uncut_cut y hy], fun i q e => ?_⟩
      exact (glue (D.mapsTo_uncut hw) ((D.cut_uncut w hw).trans e.symm)).symm
  choose f hf hc using H
  refine ⟨f, fun w => ?_, fun y hy => (hf _ y hy rfl).symm, fun i q => (hc _ i q rfl).symm⟩
  by_cases hw : w ∈ coreTori D.collar'
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
    refine (D.isCollarPair'.isLocalDiffeomorph i (p, 0)).contMDiffAt_of_comp
      (((E.isCollarPair'.1 i).2.1 (p, 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => (hc _ i q rfl).symm))
  · have hy := D.mapsTo_uncut hw
    have ho := (isClosed_tori D).isOpen_compl.mem_nhds hy
    rw [← D.cut_uncut w hw]
    refine (D.isLocalDiffeomorphAt_cut hy).contMDiffAt_of_comp
      ((E.isLocalDiffeomorphAt_cut (show _ ∉ coreTori E.collar from h ▸ hy)).contMDiffAt
        |>.congr_of_eventuallyEq ?_)
    filter_upwards [ho] with y hy
    exact (hf _ y hy rfl).symm

/-- **The result of an excision along tori is unique**: two excisions along the same collars give
manifolds that one diffeomorphism identifies when it is to respect the complements of the tori and
the new collars. -/
theorem existsUnique_diffeomorph (h : D.collar = E.collar) :
    ∃! φ : X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X''.Y,
      (∀ y ∉ D.tori, φ (D.cut y) = E.cut y) ∧ ∀ i q, φ (D.collar' i q) = E.collar' i q := by
  obtain ⟨f, hf, hb, hc⟩ := exists_contMDiff h
  obtain ⟨g, hg, hb', hc'⟩ := exists_contMDiff h.symm
  have hD (w : X'.Y) : (∃ y ∉ D.tori, D.cut y = w) ∨ ∃ i q, D.collar' i q = w := by
    by_cases hw : w ∈ coreTori D.collar'
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
      exact Or.inr ⟨i, _, rfl⟩
    · exact Or.inl ⟨_, D.mapsTo_uncut hw, D.cut_uncut w hw⟩
  have hE (w : X''.Y) : (∃ y ∉ E.tori, E.cut y = w) ∨ ∃ i q, E.collar' i q = w := by
    by_cases hw : w ∈ coreTori E.collar'
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
      exact Or.inr ⟨i, _, rfl⟩
    · exact Or.inl ⟨_, E.mapsTo_uncut hw, E.cut_uncut w hw⟩
  have ht : D.tori = E.tori := congrArg coreTori h
  refine ⟨⟨⟨f, g, fun w => ?_, fun w => ?_⟩, hf, hg⟩, ⟨hb, hc⟩, fun φ hφ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ | ⟨i, q, rfl⟩ := hD w
    · rw [hb y hy, hb' y (ht ▸ hy)]
    · rw [hc, hc']
  · obtain ⟨y, hy, rfl⟩ | ⟨i, q, rfl⟩ := hE w
    · rw [hb' y hy, hb y (ht ▸ hy)]
    · rw [hc', hc]
  · ext w
    obtain ⟨y, hy, rfl⟩ | ⟨i, q, rfl⟩ := hD w
    · exact (hφ.1 y hy).trans (hb y hy).symm
    · exact (hφ.2 i q).trans (hc i q).symm

/-- The diffeomorphism between the results of two excisions along the same collars preserves the
orientations and carries the link and the 1-manifold to each other. -/
theorem preserves_of_diffeomorph (h : D.collar = E.collar) {φ : X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X''.Y}
    (hb : ∀ y ∉ D.tori, φ (D.cut y) = E.cut y) (hc : ∀ i q, φ (D.collar' i q) = E.collar' i q) :
    (∀ w, X'.orientation.PreservesAt X''.orientation φ w) ∧ φ '' X'.link = X''.link ∧
      φ '' X'.curve = X''.curve := by
  have ht : D.tori = E.tori := congrArg coreTori h
  have hφ : MDifferentiable (𝓡 3) (𝓡 3) φ := φ.mdifferentiable (by simp)
  refine ⟨fun w => ?_, ?_, ?_⟩
  · by_cases hw : w ∈ coreTori D.collar'
    · obtain ⟨i, q, -, rfl⟩ := exists_coord_of_mem_coreTori hw
      refine ((D.isCollarPair'.1 i).2.2.1.preservesAt q).of_comp_right ?_ (hφ _)
        ((D.isCollarPair'.isLocalDiffeomorphAt_coord i q).mdifferentiableAt (by simp))
      rw [show φ ∘ D.collar' i ∘ torusCoord = E.collar' i ∘ torusCoord from
        funext fun q => hc i _]
      exact (E.isCollarPair'.1 i).2.2.1.preservesAt q
    · have hy : D.uncut w ∉ D.tori := D.mapsTo_uncut hw
      rw [← D.cut_uncut w hw]
      refine (D.preserves_cut _ hy).of_comp_right ((E.preserves_cut _ (show _ ∉ E.tori from
        ht ▸ hy)).congr_of_eventuallyEq ?_) (hφ _)
        ((D.isLocalDiffeomorphAt_cut hy).mdifferentiableAt (by simp))
      filter_upwards [(isClosed_tori D).isOpen_compl.mem_nhds hy] with y hy using (hb y hy).symm
  · rw [← D.image_link, ← E.image_link, image_image]
    exact image_congr fun y hy => hb y (D.isCollarPair.notMem_coreTori_of_mem_link hy)
  · have hF : (D.feet : Set (Circle × Circle)) ×ˢ (univ : Set ℝ) =
        (E.feet : Set (Circle × Circle)) ×ˢ univ := by
      rw [← (D.isCollarPair.1 0).2.2.2.2, ← (E.isCollarPair.1 0).2.2.2.2, h]
    have key (w : X'.Y) : φ w ∈ X''.curve ↔ w ∈ X'.curve := by
      by_cases hw : w ∈ coreTori D.collar'
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
        rw [hc]
        exact (Set.ext_iff.1 (E.isCollarPair'.1 i).2.2.2.2 _).trans ((Set.ext_iff.1 hF _).symm.trans
          (Set.ext_iff.1 (D.isCollarPair'.1 i).2.2.2.2 _).symm)
      · have hy : D.uncut w ∉ D.tori := D.mapsTo_uncut hw
        rw [← D.cut_uncut w hw, hb _ hy, D.cut_mem_curve_iff _ hy,
          E.cut_mem_curve_iff _ (show _ ∉ E.tori from ht ▸ hy)]
    exact (congrArg (φ '' ·) (Set.ext key)).symm.trans (image_preimage_eq _ φ.surjective)

end FarTopology.Excision.TorusExcision
