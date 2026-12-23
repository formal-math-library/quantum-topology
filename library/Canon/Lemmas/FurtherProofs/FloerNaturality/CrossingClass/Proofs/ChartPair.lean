/-
Pairs of circles with discs in the sides of a splitting are matched in a flat chart of genus one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.SpherePair
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.SideMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.SphereIsotopy

/-!
# Pairs of circles in a flat chart of genus one

Let the sides of a splitting be, in a chart onto three-space, the sides of a function which is the
third coordinate outside a ball and has a cap of genus one.  Two pairs of circles in the chart
which bound discs in the sides are matched by a diffeomorphism which keeps the sides and moves
points only in a compact part of the chart.

## Main results

* `FurtherProofs.CrossingClass.IsDiscPair.stereoInv`: the pairs in the sphere.
* `FurtherProofs.CrossingClass.exists_diffeomorph_of_flatChart`.
-/

noncomputable section

open Set Metric Filter Function Topology WaldhausenSphere
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

open StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem cap_stereoInv_nonpos_iff {κ : Space → ℝ} (x : Space) :
    cap κ (Knot.stereoInv x) ≤ 0 ↔ κ x ≤ 0 := by
  rw [← not_lt, ← not_lt, cap_stereoInv_pos_iff]

theorem cap_stereoInv_nonneg_iff {κ : Space → ℝ} (x : Space) :
    0 ≤ cap κ (Knot.stereoInv x) ↔ 0 ≤ κ x := by
  rw [← not_lt, ← not_lt, cap_stereoInv_neg_iff]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {ψ : OpenPartialHomeomorph M Space} {κ : Space → ℝ} {R : ℝ} {A B : Set M}

/-- A diffeomorphism of the sphere which is the identity near the pole, in a chart onto space. -/
theorem exists_diffeomorph_chart [CompactSpace M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : ψ.target = univ) {F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} (hF : ∀ᶠ x in 𝓝 pole, F x = x) :
    ∃ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M), IsCompact L ∧ L ⊆ ψ.source ∧ (∀ x ∉ L, Φ x = x) ∧
      ∀ x ∈ ψ.source, Φ x ∈ ψ.source ∧ Knot.stereoInv (ψ (Φ x)) = F (Knot.stereoInv (ψ x)) := by
  have hp : F pole = pole := hF.self_of_nhds
  have hmem : ∀ y, y ∈ ψ.target := fun y => ht ▸ mem_univ y
  obtain ⟨N, hN, hNo, hNp⟩ := _root_.eventually_nhds_iff.1 hF
  let C : Set Space := Knot.stereoInv ⁻¹' Nᶜ
  have hC : IsCompact C := Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_preimage'
    hNo.isClosed_compl.isCompact fun z hz => exists_stereoInv_eq fun h3 => hz <| by
      rw [eq_of_apply_three h3 pole_apply]
      exact hNp
  have hl : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ.symm y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn ψ.symm
      (contMDiffOn_symm_of_mem_maximalAtlas hψ) (contMDiffOn_of_mem_maximalAtlas hψ) (hmem y)
  obtain ⟨Φ, -, hΦψ, -, hΦC⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) (I := 𝓡 3)
    (J := 𝓡 3) (ψ := ψ.symm) (g := fun _ => spaceMap F) (ψ.symm.isOpenEmbedding ht)
    (fun y => (hl y).contMDiffAt)
    (fun y => ((hl y).mfderivToContinuousLinearEquiv (by simp)).bijective)
    ((contDiff_spaceMap F hp).contMDiff.comp contMDiff_snd) (fun _ => (spaceDiffeo F hp).bijective)
    (fun _ y => (((spaceDiffeo F hp).isLocalDiffeomorph y).mfderivToContinuousLinearEquiv
      (by simp)).bijective) hC fun _ y hy => by
        rw [spaceMap, hN _ (not_not.1 hy), Knot.stereoProj_stereoInv]
  refine ⟨Φ 0, ψ.symm '' C, hC.image_of_continuousOn (ψ.continuousOn_symm.mono fun y _ => hmem y),
    ?_, hΦC 0, fun x hx => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ψ.map_target (hmem y)
  · have h1 := hΦψ 0 (ψ x)
    rw [ψ.left_inv hx] at h1
    rw [h1]
    refine ⟨ψ.map_target (hmem _), ?_⟩
    rw [ψ.right_inv (hmem _), stereoInv_spaceMap _ hp]

variable [CompactSpace M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (ht : ψ.target = univ)
  (hκ : IsFlatOutside κ R) (hA : IsClosed A) (hB : IsClosed B)
  (hAψ : ∀ x ∈ ψ.source, x ∈ A ↔ κ (ψ x) ≤ 0) (hBψ : ∀ x ∈ ψ.source, x ∈ B ↔ 0 ≤ κ (ψ x))
include hψ ht hκ hA hB hAψ hBψ

/-- The pairs of a flat chart in the sphere. -/
theorem IsDiscPair.stereoInv {a b : Circle → M} (H : IsDiscPair A B a b)
    (hab : range a ∪ range b ⊆ ψ.source) :
    IsDiscPair {y | cap κ y ≤ 0} {y | 0 ≤ cap κ y} ((Knot.stereoInv ∘ ψ) ∘ a)
      ((Knot.stereoInv ∘ ψ) ∘ b) := by
  have hK : IsCompact (range a ∪ range b) :=
    (isCompact_range H.left_isSmoothEmbedding.contMDiff.continuous).union
      (isCompact_range H.right_isSmoothEmbedding.contMDiff.continuous)
  obtain ⟨S, hS⟩ := (hK.image_of_continuousOn (ψ.continuousOn.mono hab)).isBounded.exists_norm_le
  obtain ⟨r, hr, hrA, hrψ⟩ := exists_sideMap ht hκ (σ := 1) (by norm_num) hA
    (fun x hx => by rw [hAψ x hx, one_mul]) (le_max_left R S)
  obtain ⟨r', hr', hrB, hrψ'⟩ := exists_sideMap ht hκ (σ := -1) (by norm_num) hB
    (fun x hx => by rw [hBψ x hx, neg_one_mul, Left.neg_nonpos_iff]) (le_max_left R S)
  have hn : ∀ x ∈ range a ∪ range b, ‖ψ x‖ ≤ max R S := fun x hx =>
    (hS _ (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hd : ∀ x ∈ range a ∪ range b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn ψ (contMDiffOn_of_mem_maximalAtlas hψ)
      (contMDiffOn_symm_of_mem_maximalAtlas hψ) (hab hx)
  refine H.map (r := Knot.stereoInv ∘ r) (r' := Knot.stereoInv ∘ r')
    (fun x hx => Knot.contMDiff_stereoInv.contMDiffAt.comp x (hd x hx).contMDiffAt) (fun x hx => ?_)
    (Knot.isOpenEmbedding_stereoInv.injective.comp_injOn (ψ.injOn.mono hab))
    (Knot.continuous_stereoInv.comp_continuousOn hr)
    (fun x hx => (cap_stereoInv_nonpos_iff _).2 (by simpa using hrA x hx))
    (fun x hx => congrArg Knot.stereoInv (hrψ x (hab hx) (hn x hx)))
    (Knot.continuous_stereoInv.comp_continuousOn hr')
    (fun x hx => (cap_stereoInv_nonneg_iff _).2 (by simpa using hrB x hx))
    (fun x hx => congrArg Knot.stereoInv (hrψ' x (hab hx) (hn x hx)))
  rw [mfderiv_comp x (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((hd x hx).contMDiffAt.mdifferentiableAt (by simp))]
  exact (Knot.mfderiv_stereoInv_injective _).comp
    ((hd x hx).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **Pairs with discs in a flat chart of genus one** are matched by a diffeomorphism with support
in the chart which keeps the sides. -/
theorem exists_diffeomorph_of_flatChart (hg : HasGenus (cap κ) 1) {a b a' b' : Circle → M}
    (H : IsDiscPair A B a b) (hab : range a ∪ range b ⊆ ψ.source) (H' : IsDiscPair A B a' b')
    (hab' : range a' ∪ range b' ⊆ ψ.source) :
    ∃ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M), IsCompact L ∧ L ⊆ ψ.source ∧ (∀ x ∉ L, Φ x = x) ∧
      Φ '' A = A ∧ Φ '' B = B ∧ Φ '' range a = range a' ∧ Φ '' range b = range b' := by
  have hpole : ∀ {c : Circle → M}, pole ∉ range ((Knot.stereoInv ∘ ψ) ∘ c) := by
    rintro c ⟨u, hu⟩
    exact Knot.stereoInv_apply_three_ne_one (ψ (c u)) (congrArg (fun y : S3 => y.1 3) hu |>.trans
      pole_apply)
  obtain ⟨F, hF, hFs, hFa, hFb⟩ := exists_diffeomorph_of_isDiscPair (p := pole)
    ⟨hκ.contMDiff_cap, fun x => hκ.mfderiv_cap_ne_zero,
      (isClosed_le continuous_const hκ.contMDiff_cap.continuous).isCompact⟩ hg
    (cap_of_pole pole_apply) (H.stereoInv hψ ht hκ hA hB hAψ hBψ hab)
    (H'.stereoInv hψ ht hκ hA hB hAψ hBψ hab')
    (not_or.2 ⟨hpole, hpole⟩) (not_or.2 ⟨hpole, hpole⟩)
  obtain ⟨Φ, L, hL, hLψ, hΦL, hΦψ⟩ := exists_diffeomorph_chart hψ ht hF
  have himg : ∀ {S : Set M}, (∀ x ∈ ψ.source, Φ x ∈ S ↔ x ∈ S) → Φ '' S = S := fun {S} hS => by
    have h1 : ∀ x, Φ x ∈ S ↔ x ∈ S := fun x => by
      by_cases hx : x ∈ ψ.source
      · exact hS x hx
      · rw [hΦL x fun h => hx (hLψ h)]
    ext y
    have h2 : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (h1 x).2 hx,
      fun hy => ⟨Φ.symm y, (h1 _).1 (h2.symm ▸ hy), h2⟩⟩
  have hcirc : ∀ {c c' : Circle → M}, range c ⊆ ψ.source → range c' ⊆ ψ.source →
      F '' range ((Knot.stereoInv ∘ ψ) ∘ c) = range ((Knot.stereoInv ∘ ψ) ∘ c') →
        Φ '' range c = range c' := fun {c c'} hc hc' h => by
    have hinj := Knot.stereoInv_injective.comp_injOn ψ.injOn
    have hcΦ : Φ '' range c ⊆ ψ.source := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hΦψ x (hc hx)).1
    refine (hinj.image_eq_image_iff hcΦ hc').1 ?_
    rw [← range_comp _ c', ← h, range_comp _ c, image_image, image_image]
    exact image_congr fun x hx => (hΦψ x (hc hx)).2
  refine ⟨Φ, L, hL, hLψ, hΦL, himg fun x hx => ?_, himg fun x hx => ?_,
    hcirc (subset_union_left.trans hab) (subset_union_left.trans hab') hFa,
    hcirc (subset_union_right.trans hab) (subset_union_right.trans hab') hFb⟩
  · obtain ⟨h1, h2⟩ := hΦψ x hx
    rw [hAψ _ h1, hAψ x hx, ← cap_stereoInv_nonpos_iff, h2, (hFs _).1, cap_stereoInv_nonpos_iff]
  · obtain ⟨h1, h2⟩ := hΦψ x hx
    rw [hBψ _ h1, hBψ x hx, ← cap_stereoInv_nonneg_iff, h2, (hFs _).2, cap_stereoInv_nonneg_iff]

end FurtherProofs.CrossingClass

end
