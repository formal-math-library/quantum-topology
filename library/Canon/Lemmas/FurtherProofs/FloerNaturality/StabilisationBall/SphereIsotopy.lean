/-
An isotopy of the three-sphere at rest near the pole as an isotopy of a manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.RadialExtension

/-!
# Isotopies of the sphere in a chart

An isotopy of the three-sphere at rest near the pole is, by the stereographic projection, an isotopy
of three-space with compact support, and so an isotopy of every three-manifold with a chart onto
three-space.

## Main results

* `FurtherProofs.StabilisationBall.exists_isIsotopyOn_chart`.
-/

noncomputable section

open Set Metric Filter Function Topology FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A diffeomorphism which fixes the pole moves no other point there. -/
theorem apply_three_ne_one (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hF : F pole = pole) (y : Space) :
    (F (Knot.stereoInv y)).1 3 ≠ 1 := fun hy => Knot.stereoInv_apply_three_ne_one y <| by
  have h1 : F (Knot.stereoInv y) = F pole := (eq_of_apply_three hy pole_apply).trans hF.symm
  rw [F.injective h1]
  exact pole_apply

/-- A map of the sphere which fixes the pole, read in space. -/
def spaceMap (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (y : Space) : Space :=
  Knot.stereoProj (F (Knot.stereoInv y)).1

theorem stereoInv_spaceMap (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hF : F pole = pole) (y : Space) :
    Knot.stereoInv (spaceMap F y) = F (Knot.stereoInv y) := by
  obtain ⟨x, hx⟩ := exists_stereoInv_eq (apply_three_ne_one F hF y)
  rw [spaceMap, ← hx, Knot.stereoProj_stereoInv]

/-- A smooth map to the sphere without the pole is smooth in space. -/
theorem contDiff_stereoProj_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → S3}
    (hf : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ f) (h3 : ∀ v, (f v).1 3 ≠ 1) :
    ContDiff ℝ ∞ fun v => Knot.stereoProj (f v).1 := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContDiff ℝ ∞ fun v => (f v).1 := (contMDiff_coe_sphere.comp hf).contDiff
  exact contDiff_iff_contDiffAt.2 fun v => ContDiffAt.comp (g := Knot.stereoProj)
    (f := fun v => (f v).1) v (contDiffAt_stereoProj (h3 v)) h1.contDiffAt

theorem spaceMap_symm_spaceMap (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hF : F pole = pole) (y : Space) :
    spaceMap F.symm (spaceMap F y) = y := by
  show Knot.stereoProj (F.symm (Knot.stereoInv (spaceMap F y))).1 = y
  rw [stereoInv_spaceMap F hF, F.symm_apply_apply, Knot.stereoProj_stereoInv]

theorem contDiff_spaceMap (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hF : F pole = pole) :
    ContDiff ℝ ∞ (spaceMap F) :=
  contDiff_stereoProj_comp (F.contMDiff.comp Knot.contMDiff_stereoInv) (apply_three_ne_one F hF)

/-- A diffeomorphism of the sphere which fixes the pole, as one of space. -/
def spaceDiffeo (F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hF : F pole = pole) : Space ≃ₘ[ℝ] Space :=
  have hF' : F.symm pole = pole := F.injective ((F.apply_symm_apply pole).trans hF.symm)
  { toEquiv := ⟨spaceMap F, spaceMap F.symm, spaceMap_symm_spaceMap F hF,
      spaceMap_symm_spaceMap F.symm hF'⟩
    contMDiff_toFun := (contDiff_spaceMap F hF).contMDiff
    contMDiff_invFun := (contDiff_spaceMap F.symm hF').contMDiff }

/-- **An isotopy of the sphere at rest near the pole** is one of every manifold with a chart onto
space. -/
theorem exists_isIsotopyOn_chart {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (ht : ψ.target = univ)
    {Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} (hΨ : IsIsotopyOn univ {pole} Ψ)
    (hrest : ∀ᶠ x in 𝓝 pole, ∀ t, Ψ t x = x) :
    ∃ (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M), IsCompact L ∧ L ⊆ ψ.source ∧ IsIsotopyOn L ∅ Φ ∧
      ∀ t, ∀ x ∈ ψ.source, Φ t x ∈ ψ.source ∧
        Knot.stereoInv (ψ (Φ t x)) = Ψ t (Knot.stereoInv (ψ x)) := by
  have hp : ∀ t, Ψ t pole = pole := fun t => hΨ.eq_of_mem t _ rfl
  have hmem : ∀ y, y ∈ ψ.target := fun y => ht ▸ mem_univ y
  obtain ⟨N, hN, hNo, hNp⟩ := _root_.eventually_nhds_iff.1 hrest
  let C : Set Space := Knot.stereoInv ⁻¹' Nᶜ
  have hC : IsCompact C := Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_preimage'
    hNo.isClosed_compl.isCompact fun z hz => exists_stereoInv_eq fun h3 => hz <| by
      rw [eq_of_apply_three h3 pole_apply]
      exact hNp
  have hl : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ.symm y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn ψ.symm (contMDiffOn_symm_of_mem_maximalAtlas hψ)
      (contMDiffOn_of_mem_maximalAtlas hψ) (hmem y)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => spaceMap (Ψ p.1) p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × Space => Ψ p.1 (Knot.stereoInv p.2) :=
      hΨ.contMDiff.comp (contMDiff_fst.prodMk (Knot.contMDiff_stereoInv.comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1 ⊢
    exact (contDiff_stereoProj_comp h1 fun p => apply_three_ne_one _ (hp p.1) p.2).contMDiff
  obtain ⟨Φ, hΦ, hΦψ, hΦ0, hΦC⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) (I := 𝓡 3)
    (J := 𝓡 3) (ψ := ψ.symm) (g := fun t => spaceMap (Ψ t))
    (ψ.symm.isOpenEmbedding ht)
    (fun y => (hl y).contMDiffAt)
    (fun y => ((hl y).mfderivToContinuousLinearEquiv (by simp)).bijective)
    hsm (fun t => (spaceDiffeo (Ψ t) (hp t)).bijective)
    (fun t y => (((spaceDiffeo (Ψ t) (hp t)).isLocalDiffeomorph y).mfderivToContinuousLinearEquiv
      (by simp)).bijective) hC fun t y hy => by
        rw [spaceMap, hN _ (not_not.1 hy) t, Knot.stereoProj_stereoInv]
  refine ⟨Φ, ψ.symm '' C, hC.image_of_continuousOn (ψ.continuousOn_symm.mono fun y _ => hmem y), ?_,
    ⟨hΦ, hΦ0 0 (funext fun y => ?_), hΦC, fun t x hx => hx.elim⟩, fun t x hx => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ψ.map_target (hmem y)
  · rw [spaceMap, hΨ.apply_zero, Knot.stereoProj_stereoInv, id]
  · have h1 := hΦψ t (ψ x)
    rw [ψ.left_inv hx] at h1
    rw [h1]
    refine ⟨ψ.map_target (hmem _), ?_⟩
    rw [ψ.right_inv (hmem _), stereoInv_spaceMap _ (hp t)]

end FurtherProofs.StabilisationBall

end
