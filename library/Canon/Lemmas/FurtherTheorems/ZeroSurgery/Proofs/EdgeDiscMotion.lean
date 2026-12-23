/-
Motions of the edge of a piece, and a disc on the edge made small.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet
import Canon.Lemmas.Manifold.RadialPush

/-!
# Motions of the edge and discs on it

A motion of the plane is run in an open copy of the plane on the edge of a piece and extended to the
manifold keeping the height.  So a disc on the edge is contracted to one of its points.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_linkMotion_edge`
* `FurtherTheorems.ZeroSurgery.exists_linkMotion_edgeDisc`
-/

noncomputable section

open Set Filter Function Metric Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- A compact set of the plane is carried into a ball about the origin by a family of
diffeomorphisms with compact support, which fixes the origin. -/
theorem exists_supportedFamily_mapsTo_ball {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧ (∀ s, Θ s 0 = 0) ∧
      MapsTo (Θ 1) K (ball 0 ε) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hr0 : 0 < R + 1 := by linarith
  have hint : interior (closedBall (0 : ℂ) (R + 1)) = ball 0 (R + 1) :=
    interior_closedBall _ hr0.ne'
  obtain ⟨T, hT, hTP⟩ := Manifold.exists_supportedFamily_radialPush
    (Q := closedBall (0 : ℂ) (R + 1)) (N := (closedBall 0 R)ᶜ)
    (P := closedBall 0 (R + 1) \ ball 0 (ε / 2)) (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [hint]; exact mem_ball_self hr0) isClosed_closedBall.isOpen_compl
    (fun y hy => by
      rw [frontier_closedBall _ hr0.ne', mem_sphere_zero_iff_norm] at hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hy]
      linarith)
    sdiff_subset le_rfl zero_lt_one (c := ε / 2 / (R + 1)) (by positivity)
    (fun y hy => by
      rw [gauge_closedBall hr0.le]
      gcongr
      exact le_of_not_gt fun h => hy.2 (mem_ball_zero_iff.2 h))
  rw [hint] at hT
  obtain ⟨Θ, hΘ, hinv⟩ := hT.exists_inverse
  refine ⟨Θ, hΘ.mono (subset_univ _), fun s => hΘ.eq_of_notMem s fun h =>
    (show 0 < gauge (closedBall (0 : ℂ) (R + 1)) 0 from h.2).ne' gauge_zero, fun x hx => ?_⟩
  have hxr : x ∈ ball (0 : ℂ) (R + 1) := closedBall_subset_ball (by linarith) (hKR hx)
  rw [mem_ball_zero_iff]
  by_contra h
  have hy : Θ 1 x ∈ closedBall (0 : ℂ) (R + 1) \ ball 0 (ε / 2) :=
    ⟨ball_subset_closedBall ((hΘ.mono inter_subset_left).mapsTo 1 hxr), fun h' => h (by
      have := mem_ball_zero_iff.1 h'; linarith)⟩
  have := (hTP (mem_image_of_mem _ hy)).1
  rw [(hinv 1 x).2] at this
  exact this (hKR hx)

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Θ : ℝ → V → V}

/-- A family of diffeomorphisms of a vector space with compact support is run in an open copy of the
space in a surface. -/
theorem exists_linkMotion_plane {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z] [IsManifold (𝓡 2) ∞ Z] [T2Space Z] {e : V → Z}
    (he : IsOpenEmbedding e) (hes : ContMDiff 𝓘(ℝ, V) (𝓡 2) ∞ e)
    (hb : ∀ z, Bijective (mfderiv 𝓘(ℝ, V) (𝓡 2) e z)) (hΘ : Manifold.IsSupportedFamily univ Θ) :
    ∃ (S : LinkMotion (𝓡 2) Z) (K : Set V), IsCompact K ∧
      (∀ s z, S.toFun s (e z) = e (Θ s z)) ∧ ∀ s, ∀ x ∉ e '' K, S.toFun s x = x := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨hs, h0, -, K, hK, -, hfix⟩ := id hΘ
  have hfix' : ∀ s, ∀ x ∉ K, Θ' s x = x := fun s x hx => by
    conv_lhs => rw [← hfix s x hx]
    exact (hinv s x).1
  have key : ∀ {F : ℝ → V → V}, Manifold.IsSupportedFamily univ F → (∀ s, ∀ x ∉ K, F s x = x) →
      ∃ Φ : ℝ → Z ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Z,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Z => Φ p.1 p.2) ∧
      (∀ s p, Φ s (e p) = e (F s p)) ∧ (∀ s, F s = id → ∀ x, Φ s x = x) ∧
      ∀ s x, x ∉ e '' K → Φ s x = x := fun {F} hF hFK =>
    exists_diffeomorph_extend (I := 𝓡 2) (F := Z) (J := 𝓘(ℝ, V)) (M := V) (P := ℝ) he hes hb
      (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contMDiff_iff_contDiff.2 hF.1)
      hF.bijective (fun s p => by rw [mfderiv_eq_fderiv]; exact hF.bijective_fderiv s p) hK hFK
  obtain ⟨Φ, hΦs, hΦe, hΦ0, hΦK⟩ := key hΘ hfix
  obtain ⟨Φ', hΦs', hΦe', -, hΦK'⟩ := key hΘ' hfix'
  have hcancel : ∀ s x, Φ s (Φ' s x) = x := fun s x => by
    by_cases hx : x ∈ range e
    · obtain ⟨z, rfl⟩ := hx
      rw [hΦe', hΦe, (hinv s z).2]
    · have hx' : x ∉ e '' K := fun h => hx (image_subset_range _ _ h)
      rw [hΦK' s x hx', hΦK s x hx']
  exact ⟨{ toFun := fun s => Φ s
           invFun := fun s => Φ' s
           contMDiff_toFun := hΦs
           contMDiff_invFun := hΦs'
           left_inv := fun s x => (Φ s).injective (hcancel s _)
           right_inv := hcancel
           zero := hΦ0 0 (funext h0)
           boundary := fun s x hx => absurd BoundarylessManifold.isInteriorPoint
            ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx) },
    K, hK, hΦe, hΦK⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N}

/-- **Motions of the edge.**  A family of diffeomorphisms of a vector space with compact support is
run in an open copy of the space on the edge and extended to the manifold, keeping the height and
moving only points of a compact part of a given open set around the copy. -/
theorem exists_linkMotion_edge [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : N // P.height y = 0}]
    (hι : IsSurfaceIn (Subtype.val : {y : N // P.height y = 0} → N))
    {e : V → {y : N // P.height y = 0}} (he : IsOpenEmbedding e)
    (hes : ContMDiff 𝓘(ℝ, V) (𝓡 2) ∞ e) (hb : ∀ z, Bijective (mfderiv 𝓘(ℝ, V) (𝓡 2) e z))
    (hΘ : Manifold.IsSupportedFamily univ Θ) {W : Set N} (hW : IsOpen W)
    (heW : ∀ z, (e z : N) ∈ W) :
    ∃ (T : LinkMotion (𝓡 3) N) (L : Set N), IsCompact L ∧ L ⊆ W ∧
      (∀ s x, P.height (T.toFun s x) = P.height x) ∧ (∀ s, ∀ x ∉ L, T.toFun s x = x) ∧
      ∀ s z, T.toFun s (e z) = e (Θ s z) := by
  have := hι.isManifold
  obtain ⟨S, K, hKc, hSe, hS⟩ := exists_linkMotion_plane he hes hb hΘ
  obtain ⟨T, L, hL, hLW, -, hTh, hTL, hTι⟩ := hι.exists_linkMotion_extension
    P.isCompactSide.contMDiff (fun z => z.2) S (hKc.image he.continuous) hS
    (fun z _ => P.isCompactSide.regular _ z.2) hW (by rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩; exact heW w)
    (fun y hy => ⟨⟨y, hy.2⟩, rfl⟩)
  exact ⟨T, L, hL, hLW, hTh, hTL, fun s z => by rw [hTι, hSe]⟩

/-- **A disc on the edge is made small.**  A disc on the edge inside an open set `W` is contracted
to any of its points by a motion which keeps the height and moves only points of a compact part
of `W`. -/
theorem exists_linkMotion_edgeDisc {f : ℂ → N} (hfc : ContinuousOn f (closedBall 0 1))
    (hfi : InjOn f (closedBall 0 1)) (hfE : MapsTo f (closedBall 0 1) P.edge) {W O : Set N}
    (hW : IsOpen W) (hfW : MapsTo f (closedBall 0 1) W) (hO : IsOpen O) {v : ℂ}
    (hv : v ∈ closedBall (0 : ℂ) 1) (hvO : f v ∈ O) :
    ∃ (T : LinkMotion (𝓡 3) N) (L : Set N), IsCompact L ∧ L ⊆ W ∧
      (∀ s x, P.height (T.toFun s x) = P.height x) ∧ (∀ s, ∀ x ∉ L, T.toFun s x = x) ∧
      (∀ s, T.toFun s (f v) = f v) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, T.toFun 1 (f z) ∈ O := by
  classical
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have : CompactSpace {y : N // P.height y = 0} := isCompact_iff_compactSpace.1 P.isCompact_edge
  have : SecondCountableTopology {y : N // P.height y = 0} :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  set g : ℂ → {y : N // P.height y = 0} := fun z =>
    if h : P.height (f z) = 0 then ⟨f z, h⟩ else ⟨f v, hfE hv⟩
  have hgv : ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) = f z := fun z hz => by
    simp only [g, dif_pos (show P.height (f z) = 0 from hfE hz)]
  have hg : IsDiscMap g :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hfc.congr hgv),
      fun z hz w hw h => hfi hz hw (by rw [← hgv z hz, ← hgv w hw, h])⟩
  obtain ⟨e₀, he₀, hes₀, hd₀, hge₀, heW₀⟩ := hg.exists_smooth_plane
    (hW.preimage continuous_subtype_val) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hgv z hz]
      exact hfW hz)
  -- the plane is read from the point to which the disc is contracted
  obtain ⟨a, ha⟩ := hge₀ (mem_image_of_mem g hv)
  let e : ℂ → {y : N // P.height y = 0} := fun z => e₀ (z + a)
  have he0 : e 0 = g v := by simp [e, ha]
  have he : IsOpenEmbedding e := he₀.comp (Homeomorph.addRight a).isOpenEmbedding
  have hadd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => z + a :=
    (contDiff_id.add contDiff_const).contMDiff
  have hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := hes₀.comp hadd
  have hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z => by
    rw [show e = e₀ ∘ fun z => z + a from rfl, mfderiv_comp z
      (hes₀.mdifferentiableAt (by simp)) (hadd.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      fderiv_add_const, fderiv_fun_id]
    exact (hd₀ (z + a)).comp injective_id
  have hb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z =>
    ⟨hd z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z).toLinearMap)
      (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 (hd z)⟩
  have hre : range e = range e₀ := (Homeomorph.addRight a).surjective.range_comp e₀
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1
    (hO.preimage (continuous_subtype_val.comp he.continuous)) 0
    (show ((e 0 : {y : N // P.height y = 0}) : N) ∈ O by rwa [he0, hgv v hv])
  have hK : IsCompact (e ⁻¹' (g '' closedBall 0 1)) :=
    (he.isInducing.isCompact_preimage_iff (hre ▸ hge₀)).2
      ((isCompact_closedBall 0 1).image_of_continuousOn hg.continuousOn)
  obtain ⟨Θ, hΘ, hΘ0, hΘK⟩ := exists_supportedFamily_mapsTo_ball hK hε
  obtain ⟨T, L, hL, hLW, hTh, hTL, hTe⟩ := exists_linkMotion_edge hι he hes hb hΘ hW
    fun z => heW₀ (hre.le (mem_range_self z))
  refine ⟨T, L, hL, hLW, hTh, hTL, fun s => ?_, fun z hz => ?_⟩
  · rw [← hgv v hv, ← he0, hTe, hΘ0]
  · obtain ⟨w, hw⟩ := hre.ge (hge₀ (mem_image_of_mem g hz))
    rw [← hgv z hz, ← hw, hTe]
    exact hεO (hΘK (show e w ∈ g '' closedBall 0 1 from hw ▸ mem_image_of_mem g hz))

end Plane

end FurtherTheorems.ZeroSurgery
