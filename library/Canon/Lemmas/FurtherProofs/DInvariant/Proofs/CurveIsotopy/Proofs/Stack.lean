import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Graphs

/-!
# Stacks of parallels

Finitely many parallels in a band are carried, as a set, to any others of the same number by an
isotopy of the band.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_stack`
-/

noncomputable section

open Set Function Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F}

/-- A parallel moves between heights of an open interval without leaving it. -/
theorem exists_isotopy_height (o : ManifoldOrientation (𝓡 2) F) (he : IsAnnularBand (𝓡 2) e)
    {W : Set ℝ} (hW : IsOpen W) (hWc : Convex ℝ W) {r s : ℝ} (hr : r ∈ W) (hs : s ∈ W) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (e '' (univ ×ˢ W)) h ∧ ∀ t, h (e (t, r)) = e (t, s) := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_of_family o
    (H := fun z : ℝ × ℝ => e (z.2, r + z.1 • (s - r)))
    (he.contMDiff.comp (by fun_prop : ContDiff ℝ ∞ _).contMDiff)
    (fun u _ => ⟨he.parallel (r + u • (s - r)), fun t => rfl⟩) (fun u t => he.periodic t _)
    (he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod hW)) fun u hu t =>
      ⟨(t, _), ⟨mem_univ _, hWc.add_smul_sub_mem hr hs hu⟩, rfl⟩
  exact ⟨h, hh, fun t => by simpa using hmove t⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Heights a band map does not move. -/
theorem image_strip_eq (he : IsAnnularBand (𝓡 2) e) {W A : Set ℝ} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) (e '' (univ ×ˢ W)) h) (hA : Disjoint W A) :
    h '' (e '' (univ ×ˢ A)) = e '' (univ ×ˢ A) := by
  have : ∀ x ∈ e '' (univ ×ˢ A), h x = x := by
    rintro _ ⟨q, hq, rfl⟩
    refine hh.apply_of_notMem ?_
    rintro ⟨p, hp, hpq⟩
    exact disjoint_left.1 hA hp.2 ((he.injective_mod _ _ hpq).1 ▸ hq.2)
  rw [image_congr this, image_id']

/-- The parallels of a finite set of heights move to consecutive heights above them. -/
theorem exists_isotopy_above (o : ManifoldOrientation (𝓡 2) F) (he : IsAnnularBand (𝓡 2) e)
    (R : Finset ℝ) {M : ℝ} (hM : ∀ r ∈ R, r < M) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (e '' (univ ×ˢ Iio (M + R.card))) h ∧
      h '' (e '' (univ ×ˢ (R : Set ℝ))) = e '' (univ ×ˢ ((fun j : ℕ => M + j) '' Iio R.card)) := by
  induction R using Finset.induction_on_max with
  | empty => exact ⟨id, .id, by simp⟩
  | insert a R ha ih =>
    obtain ⟨h, hh, him⟩ := ih fun r hr => hM r (Finset.mem_insert_of_mem hr)
    have haR : a ∉ R := fun h => (ha a h).false
    have haM := hM a (Finset.mem_insert_self a R)
    have hc : (0 : ℝ) ≤ R.card := R.card.cast_nonneg
    rw [Finset.card_insert_of_notMem haR]
    -- first the highest one
    have hW : (⋂ r ∈ R, Ioi r) ∩ Iio (M + (R.card + 1 : ℕ)) = {x | (∀ r ∈ R, r < x) ∧
        x < M + (R.card + 1 : ℕ)} := by
      ext x
      simp
    obtain ⟨k, hk, hmove⟩ := exists_isotopy_height o he
      (W := (⋂ r ∈ R, Ioi r) ∩ Iio (M + (R.card + 1 : ℕ)))
      ((isOpen_biInter_finset fun r _ => isOpen_Ioi).inter isOpen_Iio)
      ((convex_iInter₂ fun r _ => convex_Ioi r).inter (convex_Iio _)) (r := a)
      (s := M + R.card) (by
        rw [hW]
        exact ⟨ha, by push_cast; linarith⟩) (by
        rw [hW]
        exact ⟨fun r hr => by linarith [ha r hr], by push_cast; linarith⟩)
    have hka : k '' (e '' (univ ×ˢ {a})) = e '' (univ ×ˢ {M + R.card}) := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨t, _⟩, ⟨-, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(t, _), ⟨trivial, rfl⟩, (hmove t).symm⟩
      · rintro ⟨⟨t, _⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨_, ⟨(t, a), ⟨trivial, rfl⟩, rfl⟩, hmove t⟩
    refine ⟨h ∘ k, (hh.mono (image_mono (prod_mono_right (Iio_subset_Iio (by
      push_cast
      linarith))))).comp (hk.mono (image_mono (prod_mono_right inter_subset_right))), ?_⟩
    rw [Finset.coe_insert, insert_eq, prod_union, image_union, image_comp, image_union, hka,
      image_strip_eq he hk (disjoint_left.2 fun x hx hxR =>
        lt_irrefl x (mem_iInter₂.1 hx.1 x hxR)),
      image_union, him, image_strip_eq he hh (by simp), ← image_union, ← prod_union]
    congr 2
    ext x
    simp only [mem_union, mem_singleton_iff, mem_image, mem_Iio, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨_, .inr rfl, rfl⟩, ⟨j, .inl hj, rfl⟩]
    · rintro ⟨j, hj | rfl, rfl⟩
      exacts [.inr ⟨j, hj, rfl⟩, .inl rfl]

/-- **Stacks of parallels.**  Finitely many parallels in a band are carried by an isotopy of the
band onto any others of the same number. -/
theorem exists_isotopy_stack (o : ManifoldOrientation (𝓡 2) F) (he : IsAnnularBand (𝓡 2) e)
    {R R' : Finset ℝ} (hR : R.card = R'.card) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) (range e) h ∧
      h '' (e '' (univ ×ˢ (R : Set ℝ))) = e '' (univ ×ˢ (R' : Set ℝ)) := by
  obtain ⟨M, hM⟩ := (R ∪ R').bddAbove
  have hM' : ∀ r ∈ R ∪ R', r < M + 1 := fun r hr => by linarith [hM hr]
  obtain ⟨h, hh, him⟩ := exists_isotopy_above o he R fun r hr =>
    hM' r (Finset.mem_union_left _ hr)
  obtain ⟨k, hk, hkm⟩ := exists_isotopy_above o he R' fun r hr =>
    hM' r (Finset.mem_union_right _ hr)
  obtain ⟨g, hg, hgl, -⟩ := hk.exists_inverse
  refine ⟨g ∘ h, (hg.mono (image_subset_range _ _)).comp (hh.mono (image_subset_range _ _)), ?_⟩
  rw [image_comp, him, hR, ← hkm, hgl.image_image]

end FurtherProofs.DInvariant.CurveIsotopy
