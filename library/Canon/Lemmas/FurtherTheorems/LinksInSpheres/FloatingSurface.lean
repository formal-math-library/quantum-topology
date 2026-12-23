/-
Small surfaces in the middle of a thickened 3-sphere.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductSurface

/-!
# Small surfaces in a thickened 3-sphere

A surface in the shell of radii from one half to one of four-space is one in every thickened
3-sphere.  So every surface of the unit ball has a small copy there, away from the boundary.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_shellSurface`: surfaces in the shell.
* `FurtherTheorems.LinksInSpheres.exists_floatingSurface`: the small copy.
* `FurtherTheorems.LinksInSpheres.exists_surface_cylinder`: the small copy in a cylinder.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric FoamCat BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The shell of radii from one half to one is the image of the thickened 3-sphere. -/
theorem mem_range_shellMap
    (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1)) {v : E4}
    (hv : ‖v‖ ∈ Icc (1 / 2 : ℝ) 1) : v ∈ range (shellMap e) := by
  have h0 : ‖v‖ ≠ 0 := by linarith [hv.1] |> fun h : 0 < ‖v‖ => h.ne'
  refine ⟨e.symm (⟨2 * ‖v‖ - 1, by linarith [hv.1], by linarith [hv.2]⟩, direction v), ?_⟩
  rw [shellMap, e.apply_symm_apply, coe_direction (norm_ne_zero_iff.1 h0), smul_smul]
  refine (congrArg (· • v) ?_).trans (one_smul ℝ v)
  field_simp
  ring

variable [IsManifold (𝓡∂ 4) ∞ W]

/-- An oriented surface that is immersed in the shell of radii from one half to one without double
points lies in the thickened 3-sphere. -/
theorem exists_shellSurface
    (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1))
    {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 4) V]
    [IsManifold (𝓡∂ 4) ∞ V] (F : OrientedSurface (𝓡∂ 4) V) {κ : V → E4}
    (hκ : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ κ) (hi : Injective κ)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 4) κ x))
    (hF : ∀ x ∈ F.carrier, ‖κ x‖ ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ P : OrientedSurface (𝓡∂ 4) W, shellMap e '' P.carrier = κ '' F.carrier ∧
      shellMap e '' P.boundary = κ '' F.boundary := by
  obtain ⟨S, _, _, _, _, _, oS, ι, hι, hinj, hdι, hc, hb, -⟩ := F.exists_parametrization'
  have h := isSpaceEmbedding_shellMap e
  have hmem : ∀ s, κ (ι s) ∈ range (shellMap e) := fun s =>
    mem_range_shellMap e (hF (ι s) (hc ▸ mem_range_self s))
  have hκι : ∀ s, shellMap e ((shellInverse e ∘ κ ∘ ι) s) = (κ ∘ ι) s := fun s => by
    obtain ⟨w, hw⟩ := hmem s
    rw [comp_apply, comp_apply, ← hw, h.leftInverse]
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (shellInverse e ∘ κ ∘ ι) :=
    h.contMDiffOn_inverse.comp_contMDiff (hκ.comp hι) hmem
  have hdκ : ∀ s (v : TangentSpace (𝓡∂ 2) s), (mfderiv (𝓡∂ 4) (𝓡 4) (shellMap e)
      ((shellInverse e ∘ κ ∘ ι) s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (shellInverse e ∘ κ ∘ ι) s v) : E4) =
      mfderiv (𝓡∂ 4) (𝓡 4) κ (ι s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v) := fun s v => by
    rw [← h.mfderiv_comp_apply hsm, show shellMap e ∘ (shellInverse e ∘ κ ∘ ι) = κ ∘ ι from
      funext hκι]
    exact DFunLike.congr_fun (mfderiv_comp s ((hκ _).mdifferentiableAt (by simp))
      ((hι s).mdifferentiableAt (by simp))) v
  refine ⟨⟨range (shellInverse e ∘ κ ∘ ι), _, _, S, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, oS, shellInverse e ∘ κ ∘ ι, hsm, fun s t hst =>
      hinj (hi ((hκι s).symm.trans ((congrArg _ hst).trans (hκι t)))), fun s v w hvw =>
      hdι s (hd _ ((hdκ s v).symm.trans ((congrArg _ hvw).trans (hdκ s w)))), rfl, rfl, rfl⟩,
    ?_, ?_⟩
  · change shellMap e '' range _ = _
    rw [hc, ← range_comp, ← range_comp]
    exact congrArg range (funext hκι)
  · change shellMap e '' (_ '' _) = _
    rw [hb, image_image, image_image]
    exact image_congr fun s _ => hκι s

/-- The unit ball of four-space, made small and moved into the shell. -/
private def place (x : UnitBall.Pt) : E4 :=
  (1 / 8 : ℝ) • UnitBall.val x + EuclideanSpace.single 0 (3 / 4)

/-- A small copy of every surface of the unit ball lies in a thickened 3-sphere, away from the
boundary. -/
theorem exists_floatingSurface {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) (F : OrientedSurface (𝓡∂ 4) UnitBall.Pt) :
    ∃ P : OrientedSurface (𝓡∂ 4) W, (P.carrier.Nonempty ↔ F.carrier.Nonempty) ∧
      (P.boundary.Nonempty ↔ F.boundary.Nonempty) ∧
      ∀ w ∈ P.carrier, height e w ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hn : ∀ x, ‖place x‖ ∈ Icc (5 / 8 : ℝ) (7 / 8) := fun x => by
    have h1 : ‖(1 / 8 : ℝ) • UnitBall.val x‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [UnitBall.norm_val_le x]
    have h2 : ‖(EuclideanSpace.single 0 (3 / 4) : E4)‖ = 3 / 4 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have h3 := norm_add_le ((1 / 8 : ℝ) • UnitBall.val x) (EuclideanSpace.single 0 (3 / 4))
    have h4 := norm_sub_le_norm_add (EuclideanSpace.single 0 (3 / 4) : E4)
      ((1 / 8 : ℝ) • UnitBall.val x)
    rw [add_comm (EuclideanSpace.single 0 (3 / 4) : E4)] at h4
    exact ⟨by unfold place; linarith, by unfold place; linarith⟩
  let g : E4 → E4 := fun y => (1 / 8 : ℝ) • y + EuclideanSpace.single 0 (3 / 4)
  have hg : ∀ y, HasFDerivAt g ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ E4) y := fun y =>
    ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ E4).hasFDerivAt.add_const _
  have hsm : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ place :=
    (show ContDiff ℝ ∞ g by fun_prop).contMDiff.comp UnitBall.contMDiff_val
  have hdp : ∀ x (v : TangentSpace (𝓡∂ 4) x), (mfderiv (𝓡∂ 4) (𝓡 4) place x v : E4) =
      (1 / 8 : ℝ) • mfderiv (𝓡∂ 4) (𝓡 4) UnitBall.val x v := fun x v =>
    DFunLike.congr_fun (HasMFDerivAt.comp x (hg _).hasMFDerivAt
      ((UnitBall.contMDiff_val x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  have h8 : (1 / 8 : ℝ) ≠ 0 := by norm_num
  obtain ⟨P, hc, hb⟩ := exists_shellSurface (unitSphereProduct e ν) F hsm
    (fun x y h => UnitBall.val_injective (smul_right_injective E4 h8 (add_right_cancel h)))
    (fun x u v h => (UnitBall.bijective_mfderiv_val x).1 (smul_right_injective E4 h8
      ((hdp x u).symm.trans (h.trans (hdp x v)))))
    fun x _ => ⟨by linarith [(hn x).1], by linarith [(hn x).2]⟩
  refine ⟨P, ?_, ?_, fun w hw => ?_⟩
  · rw [← image_nonempty (f := shellMap (unitSphereProduct e ν)), hc, image_nonempty]
  · rw [← image_nonempty (f := shellMap (unitSphereProduct e ν)), hb, image_nonempty]
  · obtain ⟨x, -, hx⟩ := hc.le (mem_image_of_mem _ hw)
    have h1 := hn x
    have h2 : ‖shellMap (unitSphereProduct e ν) w‖ = (1 + height e w) / 2 := norm_shellMap _ w
    rw [← hx] at h2
    exact ⟨by linarith [h1.1.trans_eq h2], by linarith [h2.symm.trans_le h1.2]⟩

/-- What lies at the middle heights of a cylinder over a 3-sphere is away from its two ends. -/
theorem disjoint_boundary_of_height {M : ClosedOrientedManifold 3} {P : Set (cylinder M).carrier}
    (hh : ∀ w ∈ P, height (cylinderDiffeomorph M) w ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    Disjoint P ((𝓡∂ (3 + 1)).boundary (cylinder M).carrier) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 4 →
        (cylinder M).inCollar p ∉ P ∧ (cylinder M).outCollar p ∉ P := by
  refine ⟨disjoint_left.2 fun w hw h => ?_, fun p hp => ?_⟩
  · rcases (mem_boundary_iff_height (cylinderDiffeomorph M) w).1 h with h | h
    · linarith [(hh w hw).1]
    · linarith [(hh w hw).2]
  · have hp : collarProfile (Manifold.halfLineCoord p.1) < 1 / 4 :=
      (div_le_self (Manifold.halfLineCoord_nonneg p.1)
        (by linarith [Manifold.halfLineCoord_nonneg p.1])).trans_lt hp
    exact ⟨fun h => by linarith [(hh _ h).1.trans_eq (cylinderInCollar_fst p)],
      fun h => by linarith [(cylinderOutCollar_fst p).symm.trans_le (hh _ h).2]⟩

/-- A small copy of every surface of the unit ball lies in the cylinder over a 3-sphere, away from
the two ends. -/
theorem exists_surface_cylinder (M : ClosedOrientedManifold 3)
    (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) (F : OrientedSurface (𝓡∂ 4) UnitBall.Pt) :
    ∃ P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier,
      (P.carrier.Nonempty ↔ F.carrier.Nonempty) ∧ (P.boundary.Nonempty ↔ F.boundary.Nonempty) ∧
      Disjoint P.carrier ((𝓡∂ (3 + 1)).boundary (cylinder M).carrier) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 4 →
        (cylinder M).inCollar p ∉ P.carrier ∧ (cylinder M).outCollar p ∉ P.carrier := by
  obtain ⟨P, hc, hb, hh⟩ := exists_floatingSurface (cylinderDiffeomorph M) ν F
  exact ⟨P, hc, hb, disjoint_boundary_of_height hh⟩

end FurtherTheorems.LinksInSpheres

end
