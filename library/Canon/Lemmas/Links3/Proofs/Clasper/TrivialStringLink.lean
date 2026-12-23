/-
Trivial string links in a thickened surface.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.Basic
import Canon.Clasper.TrivialStringLink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Shadow

/-!
# Trivial string links

Officially a string link over points of a surface is trivial when its arcs are the vertical arcs
over these points, as sets. In the proofs the arcs must also have the height as their parameter.
So a string link is trivial in the proofs exactly when it is officially trivial and has that
parameter, and it is officially trivial exactly when it covers the same points as a string link
which is trivial in the proofs.

## Main definitions

* `TrivialStringLink.surfaceStringLink`: official string links as string links of the proofs.

## Main results

* `TrivialStringLink.isTrivial_surfaceStringLink_iff`, `TrivialStringLink.isTrivial_iff_exists`: the
  two notions of trivial string links.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.TrivialStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-- An official string link over a surface modelled on the plane, as a string link of the proofs
with the same arcs. -/
def surfaceStringLink (γ : Clasper.StringLink I x) : Canon.SurfaceStringLink I x :=
  Clasper.CylinderLink.toSurface (γ.mapDiffeomorph
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (I.prod (𝓡∂ 1)) (S × unitInterval)
      Canon.planeLineEquiv) fun _ => rfl)

/-- The arcs of the string link of the proofs are those of the official one. -/
theorem surfaceStringLink_arc (γ : Clasper.StringLink I x) (i : Fin n) (t : unitInterval) :
    (surfaceStringLink γ).toProperLink.arc i t = γ.arc i t :=
  congrArg (γ.arc i) (projIcc_val zero_le_one t)

/-- **Trivial string links with the same arcs.** If a string link of the proofs has the same arcs
as an official one, then it is trivial exactly when the official one is trivial and the height is
the parameter of each arc. -/
theorem isTrivial_iff_of_arc_eq {γ : Clasper.StringLink I x} {L : Canon.SurfaceStringLink I x}
    (hL : ∀ i (t : unitInterval), L.toProperLink.arc i t = γ.arc i t) :
    L.IsTrivial ↔ γ.IsTrivial ∧ ∀ i t, (γ.arc i t).2 = t := by
  constructor
  · intro h
    have harc : ∀ i t, γ.arc i t = (x i, t) := fun i t => (hL i t).symm.trans ((h i t.2).trans
      (congrArg (Prod.mk (x i)) (projIcc_val zero_le_one t)))
    refine ⟨fun i => Subset.antisymm ?_ ?_, fun i t => by rw [harc]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨by rw [harc]; rfl, mem_univ _⟩
    · rintro ⟨y, t⟩ ⟨hy, -⟩
      exact ⟨t, (harc i t).trans (Prod.ext hy.symm rfl)⟩
  · rintro ⟨h, ht⟩ i t hI
    have hm : γ.arc i ⟨t, hI⟩ ∈ {x i} ×ˢ (univ : Set unitInterval) := h i ▸ mem_range_self _
    refine (hL i ⟨t, hI⟩).trans (Prod.ext hm.1 ((ht i _).trans ?_))
    exact (projIcc_of_mem zero_le_one hI).symm

/-- **Trivial string links.** An official string link, read in the proofs, is trivial there exactly
when it is officially trivial and the height is the parameter of each arc. -/
theorem isTrivial_surfaceStringLink_iff (γ : Clasper.StringLink I x) :
    (surfaceStringLink γ).IsTrivial ↔ γ.IsTrivial ∧ ∀ i t, (γ.arc i t).2 = t :=
  isTrivial_iff_of_arc_eq (surfaceStringLink_arc γ)

/-- An arc of a string link which is trivial in the proofs covers the vertical arc over its
point. -/
theorem image_arc_of_isTrivial {L : Canon.SurfaceStringLink I x} (hL : L.IsTrivial) (i : Fin n) :
    L.toProperLink.arc i '' Icc 0 1 = {x i} ×ˢ (univ : Set unitInterval) := by
  refine (image_congr (hL i)).trans (Subset.antisymm ?_ ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨rfl, mem_univ _⟩
  · rintro ⟨y, t⟩ ⟨hy, -⟩
    exact ⟨t, t.2, Prod.ext hy.symm (projIcc_val zero_le_one t)⟩

/-- **Trivial string links as sets.** A string link is officially trivial exactly when its arcs
cover the same points as the arcs of a string link which is trivial in the proofs. -/
theorem isTrivial_iff_exists (γ : Clasper.StringLink I x) :
    γ.IsTrivial ↔ ∃ L : Canon.SurfaceStringLink I x, L.IsTrivial ∧
      ∀ i, L.toProperLink.arc i '' Icc 0 1 = range (γ.arc i) := by
  refine ⟨fun h => ?_, fun ⟨L, hL, hi⟩ i => (hi i).symm.trans (image_arc_of_isTrivial hL i)⟩
  have hmem : ∀ i, ∃ t, γ.arc i t = (x i, ⟨1 / 2, by norm_num, by norm_num⟩) := fun i => by
    have : (x i, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈ range (γ.arc i) := by
      rw [h i]
      exact ⟨rfl, mem_univ _⟩
    exact this
  choose t ht using hmem
  have hint : ∀ i, I.IsInteriorPoint (x i) := fun i => by
    have hb : γ.arc i (t i) ∉ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := fun hb => by
      have h2 := congrArg (fun q => (q.2 : ℝ)) (ht i)
      rcases (γ.arc_mem_boundary_iff i (t i)).1 hb with h0 | h1
      · rw [show t i = 0 from Subtype.ext h0, γ.arc_zero] at h2
        norm_num at h2
      · rw [show t i = 1 from Subtype.ext h1, γ.arc_one] at h2
        norm_num at h2
    rw [ht, ← ModelWithCorners.compl_interior, notMem_compl_iff,
      ModelWithCorners.interior_prod] at hb
    exact hb.1
  obtain ⟨L, hL⟩ := Canon.SurfaceStringLink.exists_isTrivial hint fun i j hij =>
    (γ.arc_injective ((ht i).trans ((congrArg (Prod.mk · _) hij).trans (ht j).symm))).1
  exact ⟨L, hL, fun i => (image_arc_of_isTrivial hL i).trans (h i).symm⟩

end Published3.Links.TrivialStringLink

end
