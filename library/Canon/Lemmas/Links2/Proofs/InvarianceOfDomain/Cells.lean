/-
Cells and spheres in a normed space, by images of the cube and by homeomorphisms with the ball.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Models.InvarianceOfDomain.Header
import Canon.Published2.InvarianceOfDomain.Cells

/-!
# Embedded cells and spheres

The proofs' `InvarianceOfDomain.IsCell k K` says that the subset `K` of a normed space is the image
of the cube `[0, 1]ᵏ` under a map which is continuous and injective on the cube, and
`InvarianceOfDomain.IsSphere k K` the same for the unit sphere of `ℝᵏ⁺¹`.  The official notions ask
for a homeomorphism of `K` with the closed unit ball of `ℝᵏ`, or with the unit sphere of `ℝᵏ⁺¹`.

## Main results

* `Published2.Links.InvarianceOfDomain.isCell_iff`: the two notions of a cell agree.
* `Published2.Links.InvarianceOfDomain.isSphere_iff`: the two notions of a sphere agree.
-/

open Set Metric

namespace Published2.Links.InvarianceOfDomain

/-- A subset `K` of a Hausdorff space is the image of the compact set `C` under a map that is
continuous and injective on `C` exactly when `K` and `C` are homeomorphic. -/
theorem exists_image_eq_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty Y] {C : Set X} (hC : IsCompact C) {K : Set Y} :
    (∃ h : X → Y, ContinuousOn h C ∧ InjOn h C ∧ h '' C = K) ↔ Nonempty (K ≃ₜ C) := by
  constructor
  · rintro ⟨h, hc, hi, rfl⟩
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    have hb : Continuous ((Equiv.Set.imageOfInjOn h C hi : C ≃ h '' C) : C → h '' C) :=
      (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
    exact ⟨(Continuous.homeoOfEquivCompactToT2 hb).symm⟩
  · rintro ⟨e⟩
    have hv : ∀ c : C, Function.extend (Subtype.val : C → X) (fun c => (e.symm c : Y))
        (fun _ => Classical.arbitrary Y) c = e.symm c := fun c =>
      Subtype.val_injective.extend_apply _ _ c
    refine ⟨Function.extend (Subtype.val : C → X) (fun c => (e.symm c : Y))
      fun _ => Classical.arbitrary Y, ?_, fun x hx y hy hxy => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.symm.continuous).congr fun c => (hv c).symm
    · rw [hv ⟨x, hx⟩, hv ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hv ⟨x, hx⟩]
        exact (e.symm ⟨x, hx⟩).2
      · intro hy
        exact ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2, by rw [hv, e.symm_apply_apply]⟩

/-- A subset of a normed space is a `k`-cell in the proofs' sense, the image of the cube
`[0, 1]ᵏ` under a map that is continuous and injective on it, exactly when it is a `k`-cell in the
official sense, homeomorphic to the closed unit ball of `ℝᵏ`. -/
theorem isCell_iff {E : Type} [NormedAddCommGroup E] {k : ℕ} {K : Set E} :
    _root_.InvarianceOfDomain.IsCell k K ↔ Published2.InvarianceOfDomain.IsCell k K := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_cube (EuclideanSpace ℝ (Fin k))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  exact (exists_image_eq_iff isCompact_Icc).trans
    ⟨fun ⟨f⟩ => ⟨f.trans ((unitInterval.iccPiHomeomorph k).trans e.symm)⟩,
      fun ⟨f⟩ => ⟨f.trans (e.trans (unitInterval.iccPiHomeomorph k).symm)⟩⟩

/-- A subset of a normed space is a `k`-sphere in the proofs' sense, the image of the unit
sphere of `ℝᵏ⁺¹` under a map that is continuous and injective on it, exactly when it is a `k`-sphere
in the official sense, homeomorphic to that sphere. -/
theorem isSphere_iff {E : Type} [NormedAddCommGroup E] {k : ℕ} {K : Set E} :
    _root_.InvarianceOfDomain.IsSphere k K ↔ Published2.InvarianceOfDomain.IsSphere k K :=
  exists_image_eq_iff (isCompact_sphere 0 1)

end Published2.Links.InvarianceOfDomain
