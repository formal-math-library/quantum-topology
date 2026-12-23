/-
The upper circles of the fillings on the surface of a tube with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SideCircle
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceCollar
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SlopeLoop
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.UpperDiscs

/-!
# The upper circles of a filling

One circle around each tunnel and one circle of a slope on the boundary torus, off the feet, are
smooth circles on the surface, which stays connected without them, and in every filling along
that slope they bound discs of the upper piece.

## Main definitions and results

* `FloerAnalysis.Surgery.upperCircle`: the circles in the three-manifold.
* `FloerAnalysis.Surgery.exists_upperCircles`: on the surface.
* `FloerAnalysis.Surgery.exists_upperDisc`: their discs in a filling.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}

/-- The upper circles of the slope `(p, q, r, s)` in the three-manifold: one at height `c i`
around the tunnel `i`, and the circle of the slope last. -/
def upperCircle (T : Knot.Tube K) (φ : Fin t → E3 → Y) (c : Fin t → ℝ) (p q r s : ℤ)
    (f : Circle → ℝ) : Fin (t + 1) → Circle → Y :=
  Fin.snoc (α := fun _ => Circle → Y) (fun i u => φ i (sidePoint (c i) u)) (slopeLoop T p q r s f)

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The upper circles on the surface.** -/
theorem exists_upperCircles [CompactSpace X] (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {c : Fin t → ℝ} (hc : ∀ i, |c i| < 1) {p q r s : ℤ}
    (hdet : s * p - q * r = 1) {f : Circle → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f)
    (hdis : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet)) :
    ∃ b : Fin (t + 1) → Circle → X, (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j)) ∧
      (∀ j u, level C (b j u) = upperCircle T φ c p q r s f j u) ∧
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      IsConnected (⋃ j, range (b j))ᶜ := by
  have hlast : range (slopeLoop T p q r s f) ⊆ frontier (tunnelBody T φ) := by
    rw [frontier_tunnelBody hφ]
    rintro _ ⟨u, rfl⟩
    exact Or.inl ⟨slopeLoop_mem_boundaryTorus T p q r s f u, fun hu =>
      hdis.le_bot ⟨mem_range_self _,
        iUnion_mono (fun i => image_mono fun x (hx : x ∈ tunnelFeet) =>
          (⟨hx.1, hx.2.le⟩ : x ∈ closedFeet)) hu⟩⟩
  have hemb : ∀ j,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (upperCircle T φ c p q r s f j) := fun j => by
    induction j using Fin.lastCases with
    | last => simpa [upperCircle] using isSmoothEmbedding_slopeLoop hdet hf
    | cast i => simpa [upperCircle] using isSmoothEmbedding_sideCircle hφ i (hc i).le
  have hsub : ∀ j, range (upperCircle T φ c p q r s f j) ⊆ range (level C) := fun j => by
    rw [h.range_level]
    induction j using Fin.lastCases with
    | last => simpa [upperCircle] using hlast
    | cast i =>
      rintro _ ⟨u, rfl⟩
      simpa [upperCircle] using sideCircle_mem_frontier hφ i (hc i) u
  choose b hb hbC using fun j =>
    exists_lift_of_range_subset_level h.isLocalDiffeomorph h.injective (hemb j) (hsub j)
  have hdisj : Pairwise fun i j => Disjoint (range (upperCircle T φ c p q r s f i))
      (range (upperCircle T φ c p q r s f j)) := fun i j hij => by
    have key : ∀ (i : Fin t) (j : Fin (t + 1)), i.castSucc ≠ j →
        Disjoint (range (upperCircle T φ c p q r s f i.castSucc))
          (range (upperCircle T φ c p q r s f j)) := fun i j hij => by
      simp only [upperCircle, Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        rw [disjoint_left]
        rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        exact sideCircle_notMem_boundaryTorus hφ i (hc i) u
          (by have h' := slopeLoop_mem_boundaryTorus T p q r s f v; rw [hv] at h'; exact h')
      | cast j =>
        simp only [Fin.snoc_castSucc]
        refine (hφ.2.1 (fun e => hij (congrArg Fin.castSucc e))).mono ?_ ?_
        exacts [range_comp_subset_range (sidePoint (c i)) (φ i),
          range_comp_subset_range (sidePoint (c j)) (φ j)]
    induction i using Fin.lastCases with
    | cast i => exact key i j hij
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => exact (key j _ hij.symm).symm
  have hi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  have hr : ∀ j, level C '' range (b j) = range (upperCircle T φ c p q r s f j) := fun j => by
    rw [← range_comp]
    exact congrArg range (funext (hbC j))
  refine ⟨b, hb, hbC, fun i j hij => ?_, ?_⟩
  · have h2 := hdisj hij
    dsimp only at h2
    rw [← hr i, ← hr j] at h2
    exact h2.of_image
  · have hι : Topology.IsEmbedding (level C) :=
      (Continuous.isClosedEmbedding (contMDiff_level h.isLocalDiffeomorph).continuous
        hi).isEmbedding
    have hset : level C '' (⋃ j, range (b j))ᶜ = frontier (tunnelBody T φ) \
        ((⋃ i, range fun u => φ i (sidePoint (c i) u)) ∪ range (slopeLoop T p q r s f)) := by
      rw [image_compl_eq_range_sdiff_image hi, h.range_level, image_iUnion]
      congr 1
      simp only [hr]
      ext y
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj⟩
        induction j using Fin.lastCases with
        | last => exact Or.inr (by simpa [upperCircle] using hj)
        | cast i => exact Or.inl ⟨i, by simpa [upperCircle] using hj⟩
      · rintro (⟨i, hy⟩ | hy)
        · exact ⟨i.castSucc, by simpa [upperCircle] using hy⟩
        · exact ⟨Fin.last t, by simpa [upperCircle] using hy⟩
    have hconn := isConnected_surface_diff hφ
      (isCompact_range ((isSmoothEmbedding_slopeLoop hdet hf).isEmbedding.continuous)).isClosed
      (range_subset_iff.2 (slopeLoop_mem_boundaryTorus T p q r s f)) hdis
      (isConnected_boundaryTorus_diff_range_slopeLoop hdet hf.continuous) hc
    rw [← hset] at hconn
    exact ⟨image_nonempty.1 hconn.nonempty,
      hι.toIsInducing.isPreconnected_image.1 hconn.isPreconnected⟩

omit [T2Space X] in
/-- **In a filling along the slope the upper circles bound discs of the upper piece.** -/
theorem exists_upperDisc (hφ : IsTunnelCharts T.closedTube φ) {c : Fin t → ℝ}
    (hc : ∀ i, |c i| < 1) {p q r s : ℤ} {f : Circle → ℝ} (hf : Continuous f)
    (hdis : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' closedFeet))
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM) (j : Fin (t + 1)) :
    ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ F.upperBody φ ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ F.lowerBody φ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (upperCircle T φ c p q r s f j u) := by
  induction j using Fin.lastCases with
  | last =>
    simpa [upperCircle] using F.exists_slopeDisc hφ hf (hdis.mono_right
      (iUnion_mono fun i => image_mono fun x (hx : x ∈ tunnelFeet) =>
        (⟨hx.1, hx.2.le⟩ : x ∈ closedFeet)))
  | cast i => simpa [upperCircle] using F.exists_sideDisc hφ i (hc i)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
