/-
Explicit coordinates of a page that are adapted to a page cut.
-/
import Canon.Lemmas.Knot.ThinTube
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.Proofs.PageCentre
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.Proofs.PagePositive
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.Proofs.StripCoordinates
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SkeletonLoops

/-!
# Explicit pages that are adapted to a page cut

An open book with strips across the arcs of a page cut has a page with coordinates in a disc with
bands, such that the strips lie along the bands and a given point is the centre of the disc.

## Main results

* `FurtherProofs.ContactClass.exists_isBookPage_of_isPageCut`: the explicit page.
-/

open Set Function Filter Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
  FarFloer.Contact.BandedDisc ContactClass Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- The skeleton is compact. -/
theorem BandedPlane.isCompact_skeleton {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} (he : Injective e)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (B : BandedPlane e Y) : IsCompact B.skeleton := by
  have h : B.skeleton = {B.disc 0} ∪ ⋃ i, B.loop i '' Icc (-(1 / 2)) (1 / 2) := by
    ext y
    simp [B.mem_skeleton_iff he, abs_le]
  rw [h]
  exact isCompact_singleton.union (isCompact_iUnion fun i =>
    isCompact_Icc.image (B.contMDiff_loop i).continuous)

/-- The centre of the disc with bands has positive height. -/
theorem BandedPlane.height_disc_zero_pos {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (B : BandedPlane e Y) : 0 < B.height (B.disc 0) := by
  rw [B.height_disc 0 (by simp)]
  exact (rayProfile_zero_pos d).trans_le (rayProfile_le d 0)

/-- The skeleton has positive height. -/
theorem BandedPlane.height_pos_of_mem_skeleton {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}
    (he : Injective e) {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (B : BandedPlane e Y) {y : Y} (hy : y ∈ B.skeleton) : 0 < B.height y := by
  rcases (B.mem_skeleton_iff he).1 hy with rfl | ⟨i, t, -, rfl⟩
  exacts [B.height_disc_zero_pos, B.height_loop_pos i t]

end ContactClass

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}
  {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ} {w : M}

/-- **Explicit coordinates of a page that are adapted to a page cut.**  The point `w` is the centre
of the disc, and the strips lie along the bands: their lines `σ = const` are lines of constant
height, their line `s = 1 / 2` is the middle of the band. -/
theorem exists_isBookPage_of_isPageCut (hB : IsSupportingOpenBook.IsOpenBook o L π) (hn : 0 < n)
    (hT : T.PreservesOrientation o) (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hF : IsStripSystem π T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hw : π w = -1 ∧ w ∉ ⋃ i, range (L i)) (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ (T' : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanHalfSpace 2) P)
      (_ : IsManifold (𝓡∂ 2) ∞ P) (_ : CompactSpace P) (_ : T2Space P) (_ : ConnectedSpace P)
      (j : P → M) (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
      (B : BandedPlane e Y) (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y),
      IsBookPage o π T' (fun t => H t) j B lam φ ∧ Injective e ∧ (∃ p, j p = w ∧ φ p = B.disc 0) ∧
      (∀ p, φ p ∈ B.skeleton → j p ∉ T'.closedTube) ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ p,
        j p = F i (s, σ) → ∃ x : ℝ, (x + (c * σ : ℝ) * I : ℂ) ∈ band d ∧
          φ p = B.strip i (x + (c * σ : ℝ) * I) ∧ (x = 0 ↔ s = 1 / 2) := by
  have hsm := hB.1
  have hS : IsStripBook o T π δ F := ⟨hn, hB, hT, hπ, hF, ⟨Q, a, hQ⟩,
    exists_isOfType_of_isPageCut o hn hsm hπ hF hQ⟩
  set K := (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) with hK
  have hwK : w ∉ K := fun h => h.elim hw.2 fun h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact hwF i (image_mono (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))) h)
  by_contra hG
  obtain ⟨P, _, _, _, _, _, _, -, j, hj, hjs, hj', hjr, hjb, -, hjl⟩ :=
    exists_pageSurface o hn hsm hπ
  obtain ⟨oP, hoP⟩ := exists_pageOrientation (o := o) hB hπ hjs hj' hjr
  -- coordinates in which the strips lie along the bands
  obtain ⟨e, Y, _, _, _, _, B, lam, φ, he, hlam, hφ, hφi, hφr, hφb, hφp, hφF⟩ :
      ∃ (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
        (B : BandedPlane e Y) (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y),
        Injective e ∧ B.IsLiouville lam ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ ∧ Injective φ ∧
        range φ = {y | 0 ≤ B.height y} ∧ (∀ p, B.height (φ p) = 0 ↔ j p ∈ ⋃ i, range (L i)) ∧
        (∀ p, ∀ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p),
          A.orientation = oP.toFun p → 0 < Manifold.extDeriv (𝓡 2) lam (φ p) fun i =>
            mfderiv (𝓡∂ 2) (𝓡 2) φ p (A (finCongr finrank_euclideanSpace_fin.symm i))) ∧
        ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ p, j p = F i q →
          φ p = B.strip i (stripCoord d q) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨g, hd, hg⟩ := hS.exists_isOfType
      obtain rfl : g = 0 := by omega
      obtain rfl : n = 0 + 1 := by omega
      obtain ⟨Y, _, _, _, _, B, h⟩ := exists_bandedPage_of_isOfType oP
        (hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hjr)).symm)
      obtain ⟨lam, hlam⟩ := B.exists_isLiouville
      obtain ⟨φ, hφ, hφi, hφr, hφb, hφp⟩ := h (Manifold.extDeriv (𝓡 2) lam)
        hlam.isSmoothForm.extDeriv fun y hy => hlam.extDeriv_ne_zero hy
      exact ⟨_, Y, _, _, ‹_›, ‹_›, B, lam, φ, injective_stdPairing 0 0, hlam, hφ, hφi, hφr,
        fun p => by rw [hφb, hjb]; rfl, hφp, fun i => i.elim0⟩
    · by_contra hG
      obtain ⟨e, Y, _, _, _, _, B, φ, he, hφ, hφi, hφ', hφr, hφb, hφF⟩ :=
        exists_stripCoordinates hd o hn hsm hπ hF hQ hw.1 hwK hjs hj.injective hj' hjr hjb
      obtain ⟨lam, hlam⟩ := B.exists_isLiouville
      obtain ⟨p, A, hA, hpos⟩ := hS.exists_pos ⟨0, hd⟩ hjs hjr hjl hoP hlam hφ (hφF _)
      exact hG ⟨e, Y, _, _, ‹_›, ‹_›, B, lam, φ, he, hlam, hφ, hφi, hφr, hφb,
        pos_of_pos hφ hφ' hlam.isSmoothForm.extDeriv
          (fun p => hlam.extDeriv_ne_zero (hφr.subset (mem_range_self p))) hA hpos, hφF⟩
  -- the centre
  refine hG ?_
  obtain ⟨p, rfl⟩ : w ∈ range j := hjr.superset (Or.inr hw.1)
  obtain ⟨q, hq⟩ : B.disc 0 ∈ range φ := hφr.superset B.height_disc_zero_pos.le
  have hqK : j q ∉ K := by
    rintro (h | h)
    · have h1 := (hφb q).2 h
      rw [hq] at h1
      exact B.height_disc_zero_pos.ne' h1
    · obtain ⟨i, u, hu, h⟩ := mem_iUnion.1 h
      have h1 := hφF i u hu q h.symm
      rw [hq] at h1
      have h2 := ((B.disc_eq_strip_iff 0 (by simp) i _ (stripCoord_mem (Fin.pos i) hu.1
        (abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hu.2.1, hu.2.2.trans_lt (by norm_num)⟩)).1).1 h1).2
      unfold gluePoint at h2
      split_ifs at h2 <;> exact exp_ne_zero _ h2
  obtain ⟨Ψ, hΨ, hΨK, hΨo⟩ := exists_diffeomorph_page o hn hsm hπ hF hQ (η := 3 / 4) (by norm_num)
    hj hjr hjb hwK hqK
  have hΨb : ∀ p, B.height (φ (Ψ p)) = 0 ↔ j p ∈ ⋃ i, range (L i) := fun p => by
    rw [hφb]
    constructor <;> intro h
    · exact Ψ.injective (hΨK _ (Or.inl h)) ▸ h
    · rwa [hΨK _ (Or.inl h)]
  have hΨr : range (φ ∘ Ψ) = {y | 0 ≤ B.height y} := by
    rw [range_comp, EquivLike.range_eq_univ, image_univ, hφr]
  obtain ⟨H, ρ, hρ, hH⟩ := exists_isBookPage_scale hB hT hπ hjs hj.injective hj' hjr hjl hoP hlam
    (hφ.comp Ψ.contMDiff) (hφi.comp Ψ.injective) hΨr hΨb fun p A hA => by
      obtain ⟨D, hD, hDo⟩ := hΨo oP p
      have h1 := hφp (Ψ p) (A.map D) (by
        rw [Basis.orientation_map, hA, ← hDo]
        exact (Manifold.Orientation.reindex_finCongr_self _ _).symm)
      rw [mfderiv_comp p ((hφ _).mdifferentiableAt (by simp))
        ((Ψ.contMDiff p).mdifferentiableAt (by simp))]
      exact h1.trans_eq (congrArg _ (funext fun i => congrArg _ (hD _)))
  -- thin tubes
  have hcl : IsClosed (j '' ((φ ∘ Ψ) ⁻¹' B.skeleton)) :=
    (((B.isCompact_skeleton he).isClosed.preimage
      (hφ.comp Ψ.contMDiff).continuous).isCompact.image hj.continuous).isClosed
  obtain ⟨ε, hε, hεT⟩ := T.exists_disjoint_closedTube_scale hcl <| disjoint_left.2 <| by
    rintro _ ⟨p, hp, rfl⟩ h
    exact (B.height_pos_of_mem_skeleton he hp).ne' ((hΨb p).2 h)
  have hr : 0 < min ρ ε := lt_min hρ hε
  refine ⟨T.scale _ hr.ne', H, P, _, _, ‹_›, ‹_›, ‹_›, ‹_›, j, e, Y, _, _, ‹_›, ‹_›, B, lam, φ ∘ Ψ,
    hH _ hr (min_le_left _ _), he, ⟨p, rfl, (congrArg φ hΨ).trans hq⟩,
    fun p hp => disjoint_left.1 (hεT _ hr (min_le_right _ _)) (mem_image_of_mem j hp), 1 / 4,
    by norm_num, fun i s hs σ hσ p hp => ⟨(2 * s - 1) * halfWidth d (σ / 4), ?_⟩⟩
  have hd : 0 < d := Fin.pos i
  have hσ' : σ ∈ Icc (-(3 / 4) : ℝ) (3 / 4) :=
      ⟨le_trans (by norm_num) hσ.1, hσ.2.trans (by norm_num)⟩
  have h1 : (((2 * s - 1) * halfWidth d (σ / 4) : ℝ) + ((1 / 4 : ℝ) * σ : ℝ) * I : ℂ) =
      stripCoord d (s, σ) := Complex.ext (by simp [stripCoord]) (by simp [stripCoord]; ring)
  rw [h1]
  refine ⟨(stripCoord_mem hd hs (abs_lt.2
      ⟨lt_of_lt_of_le (by norm_num) hσ'.1, hσ'.2.trans_lt (by norm_num)⟩)).1,
      ?_, ?_⟩
  · rw [comp_apply, hΨK p (Or.inr (mem_iUnion.2 ⟨i, _, ⟨hs, hσ'⟩, hp.symm⟩))]
    exact hφF i _ ⟨hs, hσ'⟩ p hp
  · rw [mul_eq_zero_iff_right (halfWidth_pos hd _).ne']
    constructor <;> intro h <;> linarith

end FurtherProofs.ContactClass
