/-
The flat structure of a pseudo-Anosov piece and its place in the universal cover.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.PiecePlace
import Canon.FurtherTheorems.PseudoAnosov.Proofs.Cover

/-!
# Stretched pieces

Let an open piece of a surface carry a pair of measured foliations which is stretched by a map of
the piece.  A component of the preimage of the piece in the universal cover of the surface has a
flat cover, and it is a piece in the sense of `FurtherTheorems.FibredClass.IsPiece` when the rays at
the punctures converge in the surface.

## Main result

* `FurtherTheorems.FibredClass.exists_isPiece_of_isStretchedBy`
-/

open Complex Filter Topology Set Surface Surface.FlatCover FurtherTheorems.PseudoAnosov
open scoped Pointwise

namespace FurtherTheorems.FibredClass

open scoped Real in
/-- A lift of polar coordinates which extend to the radius zero is relatively compact on each
quarter. -/
theorem exists_isCompact_of_polar {S Y Γ : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [Group Γ] [MulAction Γ Y] [SimplyConnectedSpace Y] {p : Y → S} (hp : IsQuotientCoveringMap p Γ)
    {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → S} (hf : ContinuousOn f (Ico 0 R ×ˢ univ)) {q : ℂ → Y}
    (hq : ContinuousOn q (quarterDisc R)) (k : ℤ)
    (h : ∀ z ∈ quarterDisc R, p (q z) = f (‖z‖, k * (π / 2) + arg z)) :
    ∃ K, IsCompact K ∧ q '' quarterDisc (R / 2) ⊆ K := by
  have := hp.toContinuousConstSMul
  have hR' := half_lt_self hR
  let g : ℝ × ℝ → S := fun y => f (max 0 (min y.1 (R / 2)), k * (π / 2) + y.2)
  have hg : Continuous g := by
    refine hf.comp_continuous (by fun_prop) fun y => ⟨⟨le_max_left _ _, ?_⟩, mem_univ _⟩
    exact max_lt hR ((min_le_right _ _).trans_lt hR')
  obtain ⟨y₀, hy₀⟩ := hp.surjective (g 0)
  obtain ⟨L, hL, hpL, -⟩ := hp.exists_lift_convex convex_univ isOpen_univ hg.continuousOn
    (mem_univ 0) hy₀
  have hmono := quarterDisc_mono hR'.le
  have hc : ContinuousOn (fun z : ℂ => (‖z‖, arg z)) (quarterDisc (R / 2)) :=
    continuousOn_id.norm.prodMk fun z hz =>
      (continuousAt_arg (quarterDisc_subset_slitPlane _ hz)).continuousWithinAt
  have he : EqOn (p ∘ fun z : ℂ => L (‖z‖, arg z)) (p ∘ q) (quarterDisc (R / 2)) := fun z hz => by
    refine (hpL (mem_univ _)).trans (Eq.trans ?_ (h z (hmono hz)).symm)
    simp only [g, min_eq_left hz.2.2.2.le, max_eq_right (norm_nonneg z)]
  obtain ⟨γ, hγ⟩ := hp.exists_smul_eqOn (convex_quarterDisc (R / 2)).isPreconnected
    (hL.comp hc (mapsTo_univ _ _)) (hq.mono hmono) he
    (ofReal_mem_quarterDisc ⟨half_pos (half_pos hR), half_lt_self (half_pos hR)⟩)
  refine ⟨(fun y => γ • L y) '' (Icc 0 (R / 2) ×ˢ Icc (-π) π), (isCompact_Icc.prod
    isCompact_Icc).image_of_continuousOn ((hL.mono (subset_univ _)).const_smul γ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(‖z‖, arg z), ⟨⟨norm_nonneg _, hz.2.2.2.le⟩, (neg_pi_lt_arg z).le, arg_le_pi z⟩,
    (hγ hz).symm⟩

variable {S S' Sbar Y Γ : Type} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace Sbar]
  [TopologicalSpace Y] [Group Γ] [MulAction Γ Y] {ι : S' → Sbar} {p : Y → S} {k : S' → S} {y₀ : Y}

/-- **The flat structure of a stretched piece**, with its place in the universal cover of the whole
surface. -/
theorem exists_isPiece_of_isStretchedBy [T2Space S] [T2Space Y] [NormalSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] (hp : IsQuotientCoveringMap p Γ)
    {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    {F : TransverseMeasuredFoliations ι} {φ : S' ≃ₜ S'} {c : ℝ} (hc : 1 < c)
    (hφ : F.IsStretchedBy φ c) (hk : IsOpenEmbedding k)
    (hloc : ∀ s, ∀ N ∈ 𝓝 s, ∃ N' ∈ 𝓝 s, N' ⊆ N ∧ IsPreconnected (N' ∩ range k))
    (hpolar : ∀ M : FlatModel S', M.charts = F.charts → ∀ q, M.point q = none → ∃ f : ℝ × ℝ → S,
      ContinuousOn f (Ico 0 M.radius ×ˢ univ) ∧
        ∀ s ∈ Ioo 0 M.radius, ∀ θ, f (s, θ) = k (M.star q s θ))
    (hy₀ : p y₀ ∈ range k) {W : Set Y} (hW : W = connectedComponentIn (p ⁻¹' range k) y₀)
    [SimplyConnectedSpace W] :
    ∃ (D : FlatCover (MulAction.stabilizer Γ W) W) (b : Y → D.Special),
      IsPiece D (Subtype.val : _ → Y) (Subtype.val : _ → Γ) b ∧ D.IsIrreducible ∧
        ∀ (Φ : W ≃ₜ W) (θ : MulAction.stabilizer Γ W ≃* MulAction.stabilizer Γ W),
          (∀ (w : W) x, k x = p w → k (φ (φ x)) = p (Φ w)) → (∀ γ w, Φ (γ • w) = θ γ • Φ w) →
            D.IsStretch Φ θ (c ^ 2) ∧ D.IsStretch Φ.symm θ.symm (c ^ 2)⁻¹ := by
  subst hW
  have := hS.isOfType.pathConnectedSpace
  have hW := connectedComponentIn_subset (p ⁻¹' range k) y₀
  choose π hπ using fun w : connectedComponentIn (p ⁻¹' range k) y₀ => hW w.2
  have hpπ := isQuotientCoveringMap_component hp hk hy₀ hπ
  obtain ⟨M, D, hM, -, hD, hst, hne, hr, hquarter⟩ :=
    exists_flatModel_cover hpπ hS (by omega) hc hφ
  have := hne hgn
  obtain ⟨b, hb⟩ := exists_isPiece_component hp hk.isOpen_range hloc hy₀ (D := D) fun q hq l => by
    obtain ⟨q', hq', h⟩ := hquarter q
    rw [hq] at hq'
    obtain ⟨f, hf, hfM⟩ := hpolar M hM q' hq'.symm
    obtain ⟨K, hK, hsub⟩ := exists_isCompact_of_polar hp D.radius_pos (hr ▸ hf)
      (continuous_subtype_val.comp_continuousOn (continuousOn_quarter q l)) l fun z hz => by
        refine (hπ _).symm.trans ((congrArg k (h l z hz)).trans (hfM _ ?_ _).symm)
        exact ⟨norm_pos_iff.2 hz.2.2.1, hr ▸ hz.2.2.2⟩
    exact ⟨K, hK, by rwa [← image_comp]⟩
  refine ⟨D, b, hb, hD, fun Φ θ hΦ hθ => hst Φ θ (fun w => hk.injective ?_) hθ⟩
  rw [hπ]
  exact (hΦ w _ (hπ w)).symm

end FurtherTheorems.FibredClass
