/-
The boundary of the body without holes is the three-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Planar
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The body without holes

Its boundary is the unit sphere of four-space, so the complement of each of its points is a copy
of space.

## Main results

* `HandleCalculus.IsRound.exists_punctured`
-/

open Set Metric Function Manifold Manifold.SpunDomain Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The equation of the body without holes in the coordinates of four-space. -/
theorem spinFun_roundFun_zero (c : Fin 0 → Plane) (r : ℝ) (x : E4) :
    spinFun (roundFun c r) (splitEquiv x) = ‖x‖ ^ 2 - 1 := by
  simp [spinFun, roundFun, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four,
    splitEquiv]
  ring

/-- **The boundary of the body without holes, less a point, is a copy of space.** -/
theorem IsRound.exists_punctured {c : Fin 0 → Plane} {r : ℝ} (h : IsRound c r)
    (p : h.isDefining.Carrier) :
    ∃ ι : EuclideanSpace ℝ (Fin 3) → h.isDefining.Carrier,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ Injective ι ∧ range ι = {p}ᶜ := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let hd := h.isDefining
  have hmem : ∀ y : hd.Carrier, splitEquiv.symm (hd.val y) ∈ sphere (0 : E4) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 ?_)
    rw [← spinFun_roundFun_zero c r, splitEquiv.apply_symm_apply]
    exact hd.spinFun_val y
  let d : sphere (0 : E4) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ hd.Carrier :=
    { toFun := fun x => hd.point (splitEquiv (x : E4)) (by
        rw [spinFun_roundFun_zero, mem_sphere_zero_iff_norm.1 x.2]
        norm_num)
      invFun := fun y => ⟨splitEquiv.symm (hd.val y), hmem y⟩
      left_inv := fun x => Subtype.ext (splitEquiv.symm_apply_apply _)
      right_inv := fun y => hd.val_injective (splitEquiv.apply_symm_apply _)
      contMDiff_toFun := hd.contMDiff_of_comp_val
        (splitEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere)
      contMDiff_invFun :=
        ((splitEquiv.symm.contDiff.contMDiff).comp hd.contMDiff_val).codRestrict_sphere hmem }
  set v := d.symm p
  set e := stereographic' 3 v
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : E4) 1) :=
    IsManifold.subset_maximalAtlas ⟨v, rfl⟩
  have hs : e.source = {v}ᶜ := stereographic'_source v
  have ht : e.target = univ := stereographic'_target v
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (sphere (0 : E4) 1) ∞ :=
    { toPartialEquiv := e.toPartialEquiv.symm
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }
  have hu : ∀ u, u ∈ e.target := fun u => ht ▸ mem_univ u
  refine ⟨d ∘ e.symm, fun u => IsLocalDiffeomorphAt.comp _ _ ⟨Ψ, hu u, fun _ _ => rfl⟩
    (d.isLocalDiffeomorph _), fun a b hab => e.symm.injOn (hu a) (hu b) (d.injective hab), ?_⟩
  have hrange : range e.symm = {v}ᶜ := by
    rw [← image_univ, ← ht, ← hs]
    exact e.symm.image_source_eq_target
  rw [range_comp, hrange, image_compl_eq (f := d) d.bijective, image_singleton,
    d.apply_symm_apply]

end HandleCalculus
