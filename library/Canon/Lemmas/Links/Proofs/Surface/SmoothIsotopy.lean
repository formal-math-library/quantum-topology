import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Diffeomorphisms smoothly isotopic to the identity

`Manifold.IsSmoothlyIsotopicRefl φ` asks for a smooth isotopy from the identity to `φ` through
arbitrary diffeomorphisms. `Surface.smoothIsotopicToOne o P` asks for one whose stages also preserve
the orientation `o`, fix the boundary pointwise and map the set `P` of marked points onto itself.
The stages preserve the orientation in any case, so the two notions agree on manifolds without
boundary and without marked points. On the annulus they differ: a Dehn twist can be undone only if
the boundary is allowed to rotate.

## Main results

* `Published.Links.SmoothIsotopy.mem_smoothIsotopicToOne_iff`: in general the official notion adds
  the conditions on the boundary and the marked points.
* `Published.Links.SmoothIsotopy.isSmoothlyIsotopicRefl_iff`: the notions agree on manifolds without
  boundary and without marked points.
* `Published.Links.SmoothIsotopy.exists_isSmoothlyIsotopicRefl_notMem_annulus`: they differ on the
  annulus.
-/

open Manifold Surface
open scoped ContDiff

namespace Published.Links.SmoothIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (φ : S ≃ₘ⟮I, I⟯ S)

/-- A diffeomorphism `φ` belongs to `Surface.smoothIsotopicToOne o P` exactly when there is a smooth
family of diffeomorphisms from the identity to `φ`, as in `Manifold.IsSmoothlyIsotopicRefl φ`, which
moreover fix the boundary pointwise and map `P` onto itself. -/
theorem mem_smoothIsotopicToOne_iff :
    (∃ h : φ.toHomeomorph ∈ diffeoGroup o P, ⟨φ.toHomeomorph, h⟩ ∈ smoothIsotopicToOne o P) ↔
      ∃ Ψ : ℝ → S ≃ₘ⟮I, I⟯ S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => Ψ p.1 p.2) ∧
        (∀ x, Ψ 0 x = x) ∧ (∀ x, Ψ 1 x = φ x) ∧
          ∀ t, (∀ x ∈ I.boundary S, Ψ t x = x) ∧ Ψ t '' P = P := by
  constructor
  · rintro ⟨h, hφ⟩
    obtain ⟨F, hF, hs, h0, h1⟩ := SmoothIsotopicThrough.symm hφ
    exact ⟨fun t => ⟨(F t).toEquiv, (hF t).1.1.1, (hF t).1.1.2.1⟩, hs,
      fun x => congrArg (fun f : S ≃ₜ S => f x) h0, fun x => congrArg (fun f : S ≃ₜ S => f x) h1,
      fun t => ⟨(hF t).1.2, (hF t).2⟩⟩
  · rintro ⟨Ψ, hs, h0, h1, h⟩
    have hΨ : ∀ t, (Ψ t).toHomeomorph ∈ diffeoGroup o P := fun t =>
      ⟨⟨⟨(Ψ t).contMDiff, (Ψ t).symm.contMDiff,
        o.preserves_of_diffeomorph_family Ψ hs (Diffeomorph.ext h0) t⟩, (h t).1⟩, (h t).2⟩
    have hφ : (Ψ 1).toHomeomorph = φ.toHomeomorph := Homeomorph.ext h1
    exact ⟨hφ ▸ hΨ 1, SmoothIsotopicThrough.symm
      ⟨fun t => (Ψ t).toHomeomorph, hΨ, hs, Homeomorph.ext h0, hφ⟩⟩

/-- **Diffeomorphisms smoothly isotopic to the identity.** On an oriented manifold without boundary,
`Manifold.IsSmoothlyIsotopicRefl φ` holds exactly when `φ` belongs to the subgroup
`Surface.smoothIsotopicToOne o ∅` of the diffeomorphisms without marked points. -/
theorem isSmoothlyIsotopicRefl_iff [BoundarylessManifold I S] :
    IsSmoothlyIsotopicRefl φ ↔ ∃ h : φ.toHomeomorph ∈ diffeoGroup o ∅,
      ⟨φ.toHomeomorph, h⟩ ∈ smoothIsotopicToOne o ∅ := by
  rw [mem_smoothIsotopicToOne_iff]
  constructor
  · intro h
    obtain ⟨Ψ, hs, h0, h1⟩ := h.exists_family
    exact ⟨Ψ, hs, h0, h1, fun t => ⟨by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
      Set.image_empty _⟩⟩
  · rintro ⟨Ψ, hs, h0, h1, -⟩
    exact .of_family hs h0 h1

/-- **The boundary matters.** On the annulus, the Dehn twist `φ` about the core circle fixes the
boundary pointwise and satisfies `Manifold.IsSmoothlyIsotopicRefl φ`, because turning one boundary
circle back undoes it; but it does not belong to `Surface.smoothIsotopicToOne o ∅`. -/
theorem exists_isSmoothlyIsotopicRefl_notMem_annulus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) :
    ∃ (φ : (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
        (Circle × Set.Icc (0 : ℝ) 1)) (h : φ.toHomeomorph ∈ diffeoGroup o ∅),
      IsSmoothlyIsotopicRefl φ ∧ ⟨φ.toHomeomorph, h⟩ ∉ smoothIsotopicToOne o ∅ := by
  let Ψ : ℝ → (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (Circle × Set.Icc (0 : ℝ) 1) := fun s =>
    ⟨(AnnulusTwist.twist s).toEquiv, AnnulusTwist.contMDiff_twist s,
      AnnulusTwist.contMDiff_twist_symm s⟩
  have h1 : (Ψ 1).toHomeomorph = AnnulusTwist.twist (1 : ℤ) := by
    rw [Int.cast_one]
    rfl
  refine ⟨Ψ 1, ⟨⟨⟨AnnulusTwist.contMDiff_twist 1, AnnulusTwist.contMDiff_twist_symm 1,
    AnnulusTwist.twist_preserves o 1⟩, fun p hp => ?_⟩, Set.image_empty _⟩,
    .of_family (Ψ := Ψ) AnnulusTwist.contMDiff_twist_joint (fun x => ?_) fun _ => rfl, ?_⟩
  · rw [h1]
    exact AnnulusTwist.twist_intCast_apply_of_mem_boundary 1 hp
  · exact congrArg (fun f : _ ≃ₜ _ => f x) AnnulusTwist.twist_zero
  · rintro ⟨F, hF, hs, hF0, hF1⟩
    exact one_ne_zero (AnnulusTwist.eq_zero_of_isotopy_twist hs.continuous
      (fun r p hp => (hF r).1.2 p hp) (hF0.trans h1) hF1)

end Published.Links.SmoothIsotopy
