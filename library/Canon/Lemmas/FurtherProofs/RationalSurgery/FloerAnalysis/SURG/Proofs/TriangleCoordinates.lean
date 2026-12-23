/-
The bands and the torus coordinates of the surgery triangle on the surface of a tube with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.SideCircle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleTorus

/-!
# Coordinates for the surgery triangle

On the Riemann surface of a tube with tunnels there are positive bands about the circles around
the tunnels and positive coordinates of the boundary torus on a cross, and the surface stays
connected when it is cut along the cores and a closed set of the torus that leaves the torus
connected, or thickened as in a triangle frame.

## Main definitions and results

* `FloerAnalysis.Surgery.IsTriangleCoordinates`: the coordinates and their properties;
* `FloerAnalysis.Surgery.SurfaceCollar.exists_triangleCoordinates`: they exist.
* `FloerAnalysis.Surgery.IsTriangleCoordinates.isPreconnected_compl`: cutting along them.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- On the surface `S`, read in the three-manifold by `ι`: positive bands `G` about the circles
around the tunnels and positive coordinates `A` of the torus on the cross of width `R`. -/
structure IsTriangleCoordinates {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y) (a₀ θ₀ R : ℝ)
    (G : Fin t → ℝ × ℝ → S) (A : ℝ × ℝ → S) : Prop where
  pos : 0 < R
  lt_half : R < 1 / 2
  isBand : ∀ i, IsBand (G i)
  band_pos : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (bandDeriv (G i) p ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (G i) p ((0 : ℝ), (1 : ℝ)))
  band_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j
  band_notMem : ∀ i (p : ℝ × ℝ), |p.2| < 1 → ι (G i p) ∉ T.boundaryTorus 0
  range_core : ∀ i, ι '' range (fun s => G i (s, 0)) = range fun u => φ i (sidePoint 0 u)
  periodic : ∀ (x : ℝ × ℝ) (m n : ℤ), A (x.1 + m, x.2 + n) = A x
  isLocalDiffeomorphAt : ∀ x ∈ cross R, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A x
  injective : ∀ x ∈ cross R, ∀ y ∈ cross R, A x = A y →
    (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n
  torus_pos : ∀ x ∈ cross R, 0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A x ((1 : ℝ), (0 : ℝ)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A x ((0 : ℝ), (1 : ℝ)))
  level_torus : ∀ x ∈ cross R, ι (A x) = torusPlane T a₀ θ₀ x
  notMem_feet : ∀ x ∈ cross R, torusPlane T a₀ θ₀ x ∉ ⋃ i, φ i '' closedFeet

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The coordinates of the boundary torus cover it. -/
theorem range_torusPlane (T : Knot.Tube K) (a₀ θ₀ : ℝ) :
    range (torusPlane T a₀ θ₀) = T.boundaryTorus 0 := by
  refine (range_subset_iff.2 (torusPlane_mem_boundaryTorus T a₀ θ₀)).antisymm ?_
  rintro _ ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
  obtain ⟨b, hb⟩ := Circle.exp_surjective ⟨w, hw⟩
  refine ⟨((b - θ₀) / (2 * π), (a₀ - a) / (2 * π)), ?_⟩
  simp only [torusPlane, torusCoord]
  congr 1
  refine Prod.ext ?_ ?_
  · show a₀ - 2 * π * ((a₀ - a) / (2 * π)) = a
    field_simp
    ring
  · show (Circle.exp (θ₀ + 2 * π * ((b - θ₀) / (2 * π))) : ℂ) = w
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel, hb]

/-- A point of the torus has coordinates in the unit square. -/
theorem torusPlane_fract (T : Knot.Tube K) (a₀ θ₀ : ℝ) (x : ℝ × ℝ) :
    torusPlane T a₀ θ₀ (Int.fract x.1, Int.fract x.2) = torusPlane T a₀ θ₀ x :=
  (torusPlane_eq_iff T a₀ θ₀).2 ⟨⟨-⌊x.1⌋, by
    have := Int.floor_add_fract x.1
    simp only [Int.cast_neg]
    linarith⟩,
    -⌊x.2⌋, by
    have := Int.floor_add_fract x.2
    simp only [Int.cast_neg]
    linarith⟩

/-- The two axes in the coordinates of the torus. -/
@[reducible] def axes : Set (ℝ × ℝ) :=
  {x | (∃ m : ℤ, x.1 = m) ∨ ∃ m : ℤ, x.2 = m}

/-- The axes are in every cross. -/
theorem axes_subset_cross {r : ℝ} (hr : 0 < r) : axes ⊆ cross r := fun x hx =>
  mem_cross.2 (hx.imp (fun ⟨m, hm⟩ => ⟨m, by simpa [hm] using hr⟩)
    fun ⟨m, hm⟩ => ⟨m, by simpa [hm] using hr⟩)

/-- The axes of the torus are closed. -/
theorem isClosed_image_axes [T2Space Y] (T : Knot.Tube K) (a₀ θ₀ : ℝ) :
    IsClosed (torusPlane T a₀ θ₀ '' axes) := by
  have h : torusPlane T a₀ θ₀ '' axes =
      torusPlane T a₀ θ₀ '' ({0} ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ {0}) := by
    refine Subset.antisymm ?_ (image_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(Int.fract x.1, Int.fract x.2), hx.imp (fun ⟨m, hm⟩ => ⟨by simp [hm],
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) (fun ⟨m, hm⟩ =>
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by simp [hm]⟩), ?_⟩
      exact torusPlane_fract T a₀ θ₀ x
    · rintro x (⟨hx, -⟩ | ⟨-, hx⟩)
      exacts [Or.inl ⟨0, by simpa using hx⟩, Or.inr ⟨0, by simpa using hx⟩]
  rw [h]
  exact (((isCompact_singleton.prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_singleton)).image
      (contMDiff_torusPlane T a₀ θ₀).continuous).isClosed

/-- The boundary torus without its axes is connected. -/
theorem isConnected_boundaryTorus_diff_axes (T : Knot.Tube K) (a₀ θ₀ : ℝ) :
    IsConnected (T.boundaryTorus 0 \ torusPlane T a₀ θ₀ '' axes) := by
  have h : T.boundaryTorus 0 \ torusPlane T a₀ θ₀ '' axes =
      torusPlane T a₀ θ₀ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
    rw [← range_torusPlane T a₀ θ₀]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      refine ⟨(Int.fract x.1, Int.fract x.2),
        ⟨⟨(Int.fract_nonneg _).lt_of_ne fun e => hx ?_, Int.fract_lt_one _⟩,
          (Int.fract_nonneg _).lt_of_ne fun e => hx ?_, Int.fract_lt_one _⟩, ?_⟩
      · exact mem_image_of_mem _ (Or.inl ⟨⌊x.1⌋, by
          have := Int.floor_add_fract x.1; linarith⟩)
      · exact mem_image_of_mem _ (Or.inr ⟨⌊x.2⌋, by
          have := Int.floor_add_fract x.2; linarith⟩)
      · exact torusPlane_fract T a₀ θ₀ x
    · rintro _ ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rintro ⟨y, hy, e⟩
      obtain ⟨⟨m, hm⟩, n, hn⟩ := (torusPlane_eq_iff T a₀ θ₀).1 e
      rcases hy with ⟨k, hk⟩ | ⟨k, hk⟩
      · have a : (0 : ℝ) < (k - m : ℤ) := by push_cast; linarith
        have b : ((k - m : ℤ) : ℝ) < 1 := by push_cast; linarith
        have a' : 0 < k - m := by exact_mod_cast a
        have b' : k - m < 1 := by exact_mod_cast b
        omega
      · have a : (0 : ℝ) < (k - n : ℤ) := by push_cast; linarith
        have b : ((k - n : ℤ) : ℝ) < 1 := by push_cast; linarith
        have a' : 0 < k - n := by exact_mod_cast a
        have b' : k - n < 1 := by exact_mod_cast b
        omega
  rw [h]
  exact ((isConnected_Ioo one_pos).prod (isConnected_Ioo one_pos)).image _
    (contMDiff_torusPlane T a₀ θ₀).continuous.continuousOn

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ}
  {φ : Fin t → E3 → Y} {T : Knot.Tube K} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- **The coordinates exist.** -/
theorem SurfaceCollar.exists_triangleCoordinates [Nonempty S] (h : SurfaceCollar oY T φ oX C)
    (hT : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ R G A, IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  obtain ⟨R, hR, hR2, hRfeet⟩ := exists_cross_avoids_feet hφ hδ hfeet hlong
  obtain ⟨A, hAp, hA⟩ := exists_torusChart hT hφ h hoS hΦ (a₀ := a₀) (θ₀ := θ₀) hRfeet
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have hιc : Continuous (level C ∘ Φ) :=
    (contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous
  have hside : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ fun u => φ i (sidePoint 0 u) :=
    fun i => isSmoothEmbedding_sideCircle hφ i (by simp)
  choose b hb hbC using fun i => exists_lift_of_range_subset_level h.isLocalDiffeomorph h.injective
    (hside i) (by
      rw [h.range_level]
      rintro _ ⟨u, rfl⟩
      exact sideCircle_mem_frontier hφ i (by simp) u)
  set c : Fin t → Circle → S := fun i => Φ.symm ∘ b i with hc
  have hcs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i) := fun i =>
    isSmoothEmbedding_diffeomorph_comp Φ.symm (hb i)
  have hιc' : ∀ i u, level C (Φ (c i u)) = φ i (sidePoint 0 u) := fun i u =>
    (congrArg (level C) (Φ.apply_symm_apply _)).trans (hbC i u)
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    show Disjoint (range (c i)) (range (c j))
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine (hφ.2.1 hij).le_bot (?_ : φ i (sidePoint 0 u) ∈ range (φ i) ∩ range (φ j))
    refine ⟨mem_range_self _, sidePoint 0 v, ?_⟩
    rw [← hιc', ← hιc', hv]
  set γ : Fin t → ℝ → S := fun i s => c i (Circle.exp s) with hγ
  have hvel := isCurveFamily_of_isSmoothEmbedding hcs hcd
  have hγs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i) := fun i =>
    (hcs i).contMDiff.comp contMDiff_circleExp
  have hrγ : ∀ i, range (γ i) = range (c i) := fun i =>
    Circle.exp_surjective.range_comp (c i)
  obtain ⟨G, hG, hGpos, hG0, hGK, hGd⟩ := exists_positive_bands hγs
    (fun i s => congrArg (c i) (Circle.periodic_exp s))
    (fun i s => by
      rw [hγ, RegionIndex.curveVelocity_comp_exp ((hγs i).of_le (by simp))]
      exact hvel.velocity_ne_zero i _)
    (fun i u v e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hcs i).isEmbedding.injective e)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by simpa only [hrγ] using hcd hij)
    (K := (level C ∘ Φ) ⁻¹' T.boundaryTorus 0)
    ((by
      rw [← range_torusPlane T a₀ θ₀]
      have hp : range (torusPlane T a₀ θ₀) = torusPlane T a₀ θ₀ '' (Icc 0 1 ×ˢ Icc 0 1) := by
        refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨x, rfl⟩
        exact ⟨(Int.fract x.1, Int.fract x.2),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
            Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          torusPlane_fract T a₀ θ₀ x⟩
      rw [hp]
      exact ((isCompact_Icc.prod isCompact_Icc).image
        (contMDiff_torusPlane T a₀ θ₀).continuous).isClosed :
      IsClosed (T.boundaryTorus 0)).preimage hιc)
    (fun i => by
      rw [hrγ, Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hu
      refine sideCircle_notMem_boundaryTorus hφ i (z := 0) (by simp) u ?_
      rw [← hιc']
      exact hu)
  refine ⟨R, G, A, hR, hR2, hG, hGpos, hGd, hGK, fun i => ?_, hAp, fun x hx => (hA x hx).2.1,
    fun x hx y hy e => (torusPlane_eq_iff T a₀ θ₀).1 ?_, fun x hx => (hA x hx).2.2,
    fun x hx => (hA x hx).1, fun x hx => hRfeet x ((mem_cross.1 hx).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.le⟩) fun ⟨m, hm⟩ => ⟨m, hm.le⟩)⟩
  · rw [hG0, hrγ, ← range_comp]
    exact congrArg range (funext (hιc' i))
  · rw [← (hA x hx).1, ← (hA y hy).1, e]

namespace IsTriangleCoordinates

variable {a₀ θ₀ R : ℝ} {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- The bands miss the cross. -/
theorem band_ne (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A) (i : Fin t)
    (p : ℝ × ℝ) (hp : |p.2| < 1) (x : ℝ × ℝ) (hx : x ∈ cross R) : G i p ≠ A x := fun e =>
  H.band_notMem i p hp (by rw [e, H.level_torus x hx]; exact torusPlane_mem_boundaryTorus T a₀ θ₀ x)

omit [RiemannSurface S] in
/-- **The surface cut along the cores and a set of the torus is connected**, if the set is closed,
misses the feet and leaves the torus connected. -/
theorem isPreconnected_compl (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ) {D : Set S} {Γ : Set Y}
    (hD : (level C ∘ Φ) '' D = Γ) (hΓ : IsClosed Γ) (hΓT : Γ ⊆ T.boundaryTorus 0)
    (hdis : Disjoint Γ (⋃ i, φ i '' closedFeet))
    (hconn : IsConnected (T.boundaryTorus 0 \ Γ)) :
    IsPreconnected ((⋃ i, range fun s => G i (s, 0)) ∪ D)ᶜ := by
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hιe : Topology.IsEmbedding (level C ∘ Φ) := (((contMDiff_level
    h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding hι).isEmbedding
  refine hιe.isInducing.isPreconnected_image.1 ?_
  rw [image_compl_eq_range_sdiff_image hι, image_union, image_iUnion, hD,
    show range (level C ∘ Φ) = range (level C) from Φ.surjective.range_comp _, h.range_level]
  simp only [H.range_core]
  exact (isConnected_surface_diff hφ hΓ hΓT hdis hconn (c := fun _ => 0)
    fun _ => by simp).isPreconnected

omit [RiemannSurface S] in
/-- The surface cut along the inner bands and a thin cross is connected. -/
theorem isPreconnected_outside (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) :
    IsPreconnected ((⋃ i, G i '' {p | |p.2| < 1 / 2}) ∪ A '' cross r)ᶜ := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hax := axes_subset_cross H.pos
  have hlev : (level C ∘ Φ) '' (A '' axes) = torusPlane T a₀ θ₀ '' axes := by
    rw [image_image]
    exact image_congr fun x hx => H.level_torus x (hax hx)
  have hcores := H.isPreconnected_compl h hφ hlev (isClosed_image_axes T a₀ θ₀)
    (range_torusPlane T a₀ θ₀ ▸ image_subset_range _ _) (by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      exact H.notMem_feet x (hax hx)) (isConnected_boundaryTorus_diff_axes T a₀ θ₀)
  refine isPreconnected_diff_cross H.periodic H.isLocalDiffeomorphAt H.injective
    (fun x hx hmem => ?_) hr hrR H.lt_half.le
    (isPreconnected_diff_strips H.isBand H.band_disjoint ?_ (by norm_num) (by norm_num) hcores)
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hmem
    exact H.band_ne i p ((show |p.2| < 1 / 2 from hp).trans (by norm_num)) x hx e
  · rintro i p hp ⟨x, hx, e⟩
    exact H.band_ne i p hp x (hax hx) e.symm

end IsTriangleCoordinates

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
