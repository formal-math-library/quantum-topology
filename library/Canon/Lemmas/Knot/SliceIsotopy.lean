/-
The slice genus is an isotopy invariant.
-/
import Canon.Knot.Slice
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.SliceIsotopy.Core

/-!
# Isotopic knots have the same slice genus

An isotopy of knots in the three-sphere extends to a smooth family `ψ s` of diffeomorphisms of
the sphere that starts at the identity.  Such a family extends radially to a diffeomorphism of
`ℝ⁴` that preserves the norm (`Knot.radialExtension`).  This diffeomorphism carries the slice
surfaces of the first knot to slice surfaces of the second.

## Main results

* `Knot.IsSliceSurface.image_of_norm_eq`: a diffeomorphism of `ℝ⁴` that preserves the norm
  carries slice surfaces to slice surfaces.
* `Knot.Link.IsotopicB.sliceGenus_eq`: isotopic knots have the same slice genus.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Metric Module Manifold.SphereCone

noncomputable section

namespace Knot

/-- On the unit sphere the radial extension is the stage `ψ 1` of the family. -/
theorem radialExtension_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : sphere (0 : E) 1) (ψ : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1) (x : sphere (0 : E) 1) :
    radialExtension v ψ (x : E) = ψ 1 x := by
  rw [radialExtension, norm_eq_of_mem_sphere, radialTime_of_ge (by norm_num), radial_coe, one_smul]

/-! ### Slice surfaces under diffeomorphisms of the ball -/

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ}

/-- A diffeomorphism of `ℝ⁴` that preserves the norm carries the slice surfaces of a knot to the
slice surfaces of any knot whose points are the images of the points of the first. -/
theorem IsSliceSurface.image_of_norm_eq
    {Φ Ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ ∞ Φ)
    (hΨ : ContDiff ℝ ∞ Ψ) (hl : Function.LeftInverse Ψ Φ) (hr : Function.RightInverse Ψ Φ)
    (hnorm : ∀ x, ‖Φ x‖ = ‖x‖)
    (hK : Subtype.val '' K'.carrier = Φ '' (Subtype.val '' K.carrier))
    (h : IsSliceSurface K S g) : IsSliceSurface K' (Φ '' S) g := by
  let e : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := Φ
      invFun := Ψ
      left_inv := hl
      right_inv := hr
      continuous_toFun := hΦ.continuous
      continuous_invFun := hΨ.continuous }
  refine ⟨?_, ?_, h.2.2.of_homeomorph (e.image S)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨φ, hps, hφ, hφ', hB, hS⟩ := h.1 p hp
    refine ⟨e.symm.toOpenPartialHomeomorph.trans φ, ?_, ?_, ?_, ?_, ?_⟩
    · show Φ p ∈ (e.symm.toOpenPartialHomeomorph.trans φ).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨Set.mem_univ _, ?_⟩
      show Ψ (Φ p) ∈ φ.source
      rwa [hl p]
    · have h1 : ContDiffOn ℝ ∞ (φ ∘ Ψ) (Ψ ⁻¹' φ.source) :=
        hφ.comp hΨ.contDiffOn fun x hx => hx
      refine h1.mono ?_
      rw [OpenPartialHomeomorph.trans_source]
      exact fun x hx => hx.2
    · have h1 : ContDiffOn ℝ ∞ (Φ ∘ φ.symm) φ.target := hΦ.comp_contDiffOn hφ'
      refine h1.mono ?_
      rw [OpenPartialHomeomorph.trans_target]
      exact fun x hx => hx.1
    · rw [image_source_inter_eq_iff] at hB ⊢
      intro y hy
      have hy' : y ∈ φ.target := by
        rw [OpenPartialHomeomorph.trans_target] at hy
        exact hy.1
      rw [← hB y hy']
      show Φ (φ.symm y) ∈ closedBall 0 1 ↔ φ.symm y ∈ closedBall 0 1
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hnorm]
    · rw [image_source_inter_eq_iff] at hS ⊢
      intro y hy
      have hy' : y ∈ φ.target := by
        rw [OpenPartialHomeomorph.trans_target] at hy
        exact hy.1
      rw [← hS y hy']
      show Φ (φ.symm y) ∈ Φ '' S ↔ φ.symm y ∈ S
      exact hl.injective.mem_set_image
  · rw [hK, ← h.2.1]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx ⊢
      rwa [hnorm] at hx
    · rintro ⟨p, ⟨hp, hp1⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rw [mem_sphere_zero_iff_norm] at hp1 ⊢
      rwa [hnorm]

/-- A slice surface of a knot gives a slice surface of the same genus of every isotopic knot. -/
theorem Link.IsotopicB.exists_isSliceSurface (h : K.IsotopicB K') (hS : IsSliceSurface K S g) :
    ∃ S', IsSliceSurface K' S' g := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have h0 : ∀ y, ψ 0 y = y := by
    rw [hψ0]
    exact fun y => rfl
  have hinv : ∀ s y, (ψ s).symm (ψ s y) = y := fun s y => (ψ s).symm_apply_apply y
  have hinv' : ∀ s y, ψ s ((ψ s).symm y) = y := fun s y => (ψ s).apply_symm_apply y
  have hsymm : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ ((ψ s).symm : _ → _) := fun s => (ψ s).symm.contMDiff
  refine ⟨radialExtension (K 0 0) (fun s => ψ s) '' S, IsSliceSurface.image_of_norm_eq
    (contDiff_radialExtension _ _ hψ h0)
    (contDiff_radialExtension_symm _ _ (fun s => (ψ s).symm) hψ h0 hsymm hinv hinv')
    (radialExtension_leftInverse _ _ _ hinv) (radialExtension_leftInverse _ _ _ hinv')
    (norm_radialExtension _ _) ?_ hS⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    exact ⟨K i t, ⟨K i t, Link.apply_mem_carrier K i t, rfl⟩, by
      rw [radialExtension_coe, hψ1]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
    exact ⟨K' i t, Link.apply_mem_carrier K' i t, by rw [radialExtension_coe, hψ1]⟩

/-- The slice genus is an isotopy invariant of knots in the three-sphere. -/
theorem Link.IsotopicB.sliceGenus_eq (h : K.IsotopicB K') : sliceGenus K = sliceGenus K' := by
  unfold sliceGenus
  congr 1
  ext g
  exact ⟨fun ⟨_, hS⟩ => h.exists_isSliceSurface hS, fun ⟨_, hS⟩ => h.symm.exists_isSliceSurface hS⟩

end Knot
