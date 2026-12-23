/-
The coordinates of a strip are smooth up to its ends.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension
import Canon.Lemmas.Skein.StripGraph.Cells

/-!
# The coordinates of a strip

A strip of a banded graph is an immersed injective rectangle.  Its inverse, read along a smooth
map into the strip which avoids the two long edges, is smooth, also where the map meets the ends.

## Main results

* `FurtherTheory.ColouredRelUnique.contDiffOn_stripInverse`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} (G : StripGraph F nV nE)

/-- **The coordinates of a strip are smooth**, up to the two ends. -/
theorem contDiffOn_stripInverse (e : Fin nE) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {S : Set E} (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 2) ∞ f S)
    (hS : MapsTo f S (G.strip e '' (Icc 0 1 ×ˢ Ioo (-1) 1))) :
    ContDiffOn ℝ ∞ (fun x => Function.invFunOn (G.strip e) (Icc 0 1 ×ˢ Icc (-1) 1) (f x)) S := by
  let R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  let σ : F → ℝ × ℝ := Function.invFunOn (G.strip e) R
  have hsR : Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ R := prod_mono_right Ioo_subset_Icc_self
  have hinj : InjOn (G.strip e) R := fun q hq q' hq' h => (G.strip_injective e e q hq q' hq' h).2
  have hσc : ContinuousOn σ (G.strip e '' R) :=
    Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (G.contMDiffOn_strip e).continuousOn hinj
  intro x hx
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hq⟩ := hS hx
  have hq₀R : ((x₀, y₀) : ℝ × ℝ) ∈ R := hsR ⟨hx₀, hy₀⟩
  -- a smooth extension of the strip near the point
  let P : ℝ × ℝ → ℝ × ℝ := fun p => ((p.2 + 1) / 2, p.1)
  have hPR : MapsTo P (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) R := fun p hp =>
    ⟨⟨by simp only [P]; linarith [hp.2.1], by simp only [P]; linarith [hp.2.2]⟩, hp.1⟩
  obtain ⟨O, hO, R', hR', hRR'⟩ := RibbonSurgery.exists_extension_of_contMDiffOn_rect
    (f := fun p => G.strip e (P p))
    ((G.contMDiffOn_strip e).comp (by fun_prop : ContDiff ℝ ∞ P).contMDiff.contMDiffOn hPR)
    (x := y₀) (t := 2 * x₀ - 1) hy₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    (J := 𝓡 2) BoundarylessManifold.isInteriorPoint
  let Q : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, 2 * q.1 - 1)
  have hQ : ContDiff ℝ ∞ Q := by fun_prop
  let O' : Set (ℝ × ℝ) := Q ⁻¹' interior O
  have hO' : IsOpen O' := isOpen_interior.preimage hQ.continuous
  have hqO : ((x₀, y₀) : ℝ × ℝ) ∈ O' := mem_interior_iff_mem_nhds.2 hO
  let f₂ : ℝ × ℝ → F := fun q => R' (Q q)
  have hf₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f₂ O' :=
    (hR'.mono interior_subset).comp hQ.contMDiff.contMDiffOn fun q hq => hq
  have heq : ∀ q ∈ R ∩ O', G.strip e q = f₂ q := by
    rintro q ⟨hqR, hqO'⟩
    have h : G.strip e (P (Q q)) = R' (Q q) := hRR' (Q q) (interior_subset hqO')
      (abs_le.2 ⟨by simp only [Q]; linarith [hqR.1.1], by simp only [Q]; linarith [hqR.1.2]⟩)
    have hPQ : P (Q q) = q := Prod.ext (by simp [P, Q]) rfl
    rwa [hPQ] at h
  -- its differential at the point is that of the strip
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f₂ (x₀, y₀)
  have hbij : Function.Bijective A := by
    have hd := (hf₂.contMDiffAt (hO'.mem_nhds hqO)).mdifferentiableAt (by simp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R ((x₀, y₀) : ℝ × ℝ) :=
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _
        hq₀R).uniqueMDiffWithinAt
    have h := G.mfderivWithin_strip_injective e _ hq₀R
    have he' : G.strip e =ᶠ[𝓝[R] ((x₀, y₀) : ℝ × ℝ)] f₂ :=
      mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hqO))) fun q hq => heq q hq
    rw [he'.mfderivWithin_eq (heq _ ⟨hq₀R, hqO⟩), mfderivWithin_eq_mfderiv hu hd] at h
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp)).1 h⟩
  obtain ⟨Φ, hΦ0, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2) (f := f₂) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hO'.mem_nhds hqO) fun q hq => hf₂.contMDiffAt (hO'.mem_nhds hq)) hbij
  -- near the point the inverse is the local inverse
  have hσS : ContinuousOn (fun y => σ (f y)) S :=
    hσc.comp hf.continuousOn fun y hy => image_mono hsR (hS hy)
  have hσx : σ (f x) = (x₀, y₀) := hq ▸ hinj.leftInvOn_invFunOn hq₀R
  have hfxt : f x ∈ Φ.target := by
    rw [← hq, heq _ ⟨hq₀R, hqO⟩, hΦ hΦ0]
    exact Φ.toPartialEquiv.map_source hΦ0
  have hfac : ∀ᶠ y in 𝓝[S] x, σ (f y) = Φ.symm (f y) := by
    have hev : ∀ᶠ y in 𝓝[S] x, σ (f y) ∈ O' ∩ Φ.source :=
      (hσS x hx).tendsto.eventually ((hO'.inter Φ.open_source).mem_nhds (hσx ▸ ⟨hqO, hΦ0⟩))
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hyS
    have hm : f y ∈ G.strip e '' R := image_mono hsR (hS hyS)
    have h1 : f y = Φ (σ (f y)) := by
      rw [← hΦ hy.2, ← heq _ ⟨Function.invFunOn_mem hm, hy.1⟩]
      exact (Function.invFunOn_eq hm).symm
    exact (Φ.toPartialEquiv.left_inv hy.2).symm.trans (congrArg Φ.symm h1.symm)
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hfxt)).comp_contMDiffWithinAt x
      (hf x hx))).congr_of_eventuallyEq hfac (hfac.self_of_nhdsWithin hx)

end FurtherTheory.ColouredRelUnique
