/-
Coordinates of a page that are adapted to strips.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.BandedRange
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.Proofs.PageEmbedding

/-!
# Coordinates of a page that are adapted to strips

A page with the strips across the arcs of a page cut is diffeomorphic to a disc with bands, such
that each strip lies along a band.

## Main results

* `FurtherProofs.ContactClass.exists_stripCoordinates`: the diffeomorphism.
-/

open Set Function Filter Metric FarFloer.Contact FarFloer.Contact.BandedDisc ContactClass
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {d : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
  [CompactSpace P] [T2Space P] [ConnectedSpace P] {j : P → M}

/-- **A page with strips is a disc with bands**, the strips in the bands. -/
theorem exists_stripCoordinates (hd : 0 < d) (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (hF : IsStripSystem π T δ F)
    {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {w : M}
    (hw : π w = -1)
    (hwF : w ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)))
    (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hji : Injective j)
    (hj' : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x))
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hjb : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i)) :
    ∃ (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
      (B : BandedPlane e Y) (φ : P → Y), Injective e ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ ∧ Injective φ ∧
      (∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 2) φ p)) ∧ range φ = {y | 0 ≤ B.height y} ∧
      (∀ p, B.height (φ p) = 0 ↔ j p ∈ ⋃ i, range (L i)) ∧
      ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ p, j p = F i q →
        φ p = B.strip i (stripCoord d q) := by
  obtain ⟨X, _, _, _, _, _, ι, -, -, h1, h2, h3, h4, -, -, -, -, -, h5⟩ :=
    exists_doubleSurface o hsm hπ
  have hι : IsDoublePage L π ι := ⟨h1, h2, h3, h4, h5⟩
  have hrange : ∀ p, j p ∈ range ι := fun p => h4.superset
    ((hjr.subset (mem_range_self p)).imp_right Or.inr)
  obtain ⟨p₁⟩ : Nonempty P := inferInstance
  have : Nonempty X := ⟨(hrange p₁).choose⟩
  obtain ⟨e, Y, _, _, _, _, B, φ, he, hφ, hφi, hφ0, hφF⟩ :=
    hι.exists_pageEmbedding hd o hn hsm hπ hF hQ hw hwF
  let κ : P → X := fun p => invFun ι (j p)
  have hκ : ∀ p, ι (κ p) = j p := fun p => invFun_eq (hrange p)
  have hικ : ι ∘ κ = j := funext hκ
  have hκs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ :=
    contMDiffOn_univ.1 (hι.lift (by rw [hικ]; exact hjs.contMDiffOn))
  have hκp : ∀ p, ι (κ p) ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} := fun p =>
    (hκ p).symm ▸ hjr.subset (mem_range_self p)
  have hκi : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ p) := fun p => by
    have h6 := hj' p
    rw [← hικ, mfderiv_comp p (hι.contMDiff.mdifferentiable (by simp) _)
      (hκs.mdifferentiable (by simp) p)] at h6
    exact Injective.of_comp h6
  have hs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (φ ∘ κ) := fun p => (hφ _ (hκp p)).contMDiffAt.comp p (hκs p)
  have hi : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) p) := fun p => by
    rw [mfderiv_comp p ((hφ _ (hκp p)).contMDiffAt.mdifferentiableAt (by simp))
      (hκs.mdifferentiable (by simp) p)]
    refine Injective.comp (g := mfderiv (𝓡 2) (𝓡 2) φ (κ p)) ?_ (hκi p)
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hφ _ (hκp p)) (by simp)]
    exact ((hφ _ (hκp p)).mfderivToContinuousLinearEquiv (by simp)).injective
  have h0 : ∀ p, B.height (φ (κ p)) = 0 ↔ j p ∈ ⋃ i, range (L i) := fun p => by
    constructor
    · intro h
      obtain ⟨x, hx, hxp⟩ := hφ0.superset h
      rw [← hκ p, ← hφi (Or.inl hx) (hκp p) hxp]
      exact hx
    · intro h
      exact hφ0.subset (mem_image_of_mem φ (show ι (κ p) ∈ _ from (hκ p).symm ▸ h))
  have hstrip : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ p, j p = F i q →
      φ (κ p) = B.strip i (stripCoord d q) := fun i q hq p hp => hφF i q hq _ ((hκ p).trans hp)
  refine ⟨e, Y, _, _, ‹_›, ‹_›, B, φ ∘ κ, he, hs, fun p q hpq => hji ?_, hi, ?_, h0, hstrip⟩
  · rw [← hκ p, ← hκ q, hφi (hκp p) (hκp q) hpq]
  · have hq : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4) := by
      constructor <;> norm_num
    obtain ⟨p₀, hp₀⟩ : F ⟨0, hd⟩ (1 / 2, 0) ∈ range j := hjr.superset (Or.inr
      (hF.mem_page ⟨0, hd⟩ (1 / 2, 0) (by constructor <;> norm_num)).1)
    refine B.range_eq hs.continuous (fun p => by rw [comp_apply, h0, hjb]; rfl) (fun y hy => ?_)
      (fun p hp => ?_) (p₀ := p₀) ?_
    · obtain ⟨x, hx, hxy⟩ := hφ0.superset hy
      obtain ⟨p, hp⟩ : ι x ∈ range j := hjr.superset (Or.inl hx)
      exact ⟨p, by rw [← hxy, comp_apply, hι.isEmbedding.injective ((hκ p).trans hp)]⟩
    · refine (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hp
        (Eventually.of_forall hs) ⟨hi p, ?_⟩).map_nhds_eq'
      exact (LinearMap.injective_iff_surjective (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) p).toLinearMap)).1 (hi p)
    · rw [comp_apply, hstrip _ _ hq p₀ hp₀, B.height_strip _ _ (stripCoord_mem hd hq.1
        (by norm_num)).1]
      simp [bandProfile, stripCoord]

end FurtherProofs.ContactClass
