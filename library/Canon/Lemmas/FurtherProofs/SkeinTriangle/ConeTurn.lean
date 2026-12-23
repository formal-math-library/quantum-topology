/-
Equations of the matrices of rank one after a third of a turn.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Axis
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Cone
import Mathlib.Analysis.Complex.Isometry

/-!
# Turns of the symmetric matrices

Let local equations of the matrices of rank one have square roots on the double cover.  A cyclic
permutation of the coordinates acts on the matrices and on the double cover.  So it keeps the
equations, up to factors and conjugation.

## Main definition

* `FurtherProofs.SkeinTriangle.coneTurn`: the permutation of the matrices.

## Main results

* `FurtherProofs.SkeinTriangle.coneTurn_mem_cone_iff`: it keeps the matrices of rank one.
* `FurtherProofs.SkeinTriangle.isConformalAt_comp_coneTurn`: it keeps the equations.
-/

open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane
open FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (IsRootAt)
open scoped ContDiff Topology
open Function Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-! ### The projective plane -/

/-- The cyclic permutation of the coordinates. -/
private def shift : (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ := LinearMap.funLeft ℂ ℂ (· + 1)

private theorem injective_shift : Injective shift :=
  LinearMap.funLeft_injective_of_surjective ℂ ℂ _ (add_right_surjective 1)

private theorem shift_ne_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) : shift v ≠ 0 :=
  (map_ne_zero_iff _ injective_shift).2 hv

/-- The cyclic permutation of the homogeneous coordinates. -/
private def turn : ProjectivePlane → ProjectivePlane := Projectivization.map shift injective_shift

private theorem turn_mk {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    turn (mk ⟨v, hv⟩) = mk ⟨shift v, shift_ne_zero hv⟩ := rfl

private theorem turn_turn_turn (p : ProjectivePlane) : turn (turn (turn p)) = p := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  rw [turn_mk, turn_mk, turn_mk]
  refine congrArg mk (Subtype.ext (funext fun i => ?_))
  exact congrArg v (by decide +revert : i + 1 + 1 + 1 = i)

private theorem conjugate_turn (p : ProjectivePlane) : conjugate (turn p) = turn (conjugate p) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  rfl

private theorem contMDiff_turn : ContMDiff (𝓡 4) (𝓡 4) ∞ turn := fun p => by
  obtain ⟨k, hp⟩ := exists_mem_affine p
  let T (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
    toR4 (vec k (toR4.symm x) ((k - 1).succAbove 0 + 1),
      vec k (toR4.symm x) ((k - 1).succAbove 1 + 1))
  have hT : ContDiff ℝ ∞ T := toR4.contDiff.comp
    ((((contDiff_vec k _).restrict_scalars ℝ).comp toR4.symm.contDiff).prodMk
      (((contDiff_vec k _).restrict_scalars ℝ).comp toR4.symm.contDiff))
  refine (((contMDiff_chartInv (k - 1)).comp hT.contMDiff).contMDiffAt.comp p
    (contMDiffAt_chartFun hp)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affine k).mem_nhds hp] with q hq
  refine (congrArg turn (chartInv_chartFun hq)).symm.trans ((turn_mk _).trans
    (congrArg mk (Subtype.ext (funext fun i => ?_))))
  show vec k _ (i + 1) = vec (k - 1) (toR4.symm (T _)) i
  rw [toR4.symm_apply_apply]
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (k - 1) i
  · rw [sub_add_cancel, vec_self, vec_self]
  · rw [vec_succAbove]
    fin_cases j <;> rfl

/-- The cyclic permutation of the homogeneous coordinates as a diffeomorphism. -/
private def turnDiffeomorph : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane where
  toFun := turn
  invFun p := turn (turn p)
  left_inv := turn_turn_turn
  right_inv := turn_turn_turn
  contMDiff_toFun := contMDiff_turn
  contMDiff_invFun := contMDiff_turn.comp contMDiff_turn

/-! ### The matrices -/

/-- A third of a turn of the symmetric matrices. -/
def coneTurn : (ℂ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ℂ × EuclideanSpace ℝ (Fin 3) :=
  (rotation (root 2)).toContinuousLinearEquiv.prodCongr Knot.thirdTurn.toContinuousLinearEquiv

theorem coneTurn_apply (A : ℂ × EuclideanSpace ℝ (Fin 3)) :
    coneTurn A = (root 2 * A.1, Knot.thirdTurn A.2) := rfl

/-- The turn lifts to the double cover. -/
private theorem coneMap_turn {x : ℝ × ProjectivePlane} (hx : 0 < x.1) :
    coneMap (x.1, turn x.2) = coneTurn (coneMap x) := by
  obtain ⟨z, hz, rfl⟩ := exists_mk_eq hx
  have h1 : ∑ j, ‖shift z j‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun j => ‖z j‖ ^ 2
  rw [turn_mk, coneMap_mk hz, ← h1, coneMap_mk]
  refine Prod.ext ?_ ?_
  · show ∑ k, ((‖z (k + 1)‖ ^ 2 : ℝ) : ℂ) * root k = root 2 * ∑ k, ((‖z k‖ ^ 2 : ℝ) : ℂ) * root k
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
      fun k => (root 2 : ℂ) * (((‖z k‖ ^ 2 : ℝ) : ℂ) * root k))
    have h2 : root k = root 2 * root (k + 1) :=
      (congrArg root (by decide +revert : k = 2 + (k + 1))).trans (root_add _ _)
    rw [h2, Circle.coe_mul]
    exact mul_left_comm _ _ _
  · ext k
    fin_cases k <;> rfl

variable {ι : Type*} {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {e : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ} {A : ℂ × EuclideanSpace ℝ (Fin 3)}

/-- **The turned matrices of rank one** have rank one. -/
theorem coneTurn_mem_cone_iff (hA : A ≠ 0) : coneTurn A ∈ cone ↔ A ∈ cone := by
  obtain ⟨x, hx, rfl⟩ := exists_coneMap_eq hA
  rw [← coneMap_turn hx, coneMap_mem_cone_iff hx, coneMap_mem_cone_iff (x := (x.1, turn x.2)) hx,
    conjugate_turn]
  exact turnDiffeomorph.injective.eq_iff

/-- **Equations of the turned matrices.** -/
theorem isConformalAt_comp_coneTurn
    (he : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U e)
    (hw : ∀ i, ∀ x : ℝ × ProjectivePlane, 0 < x.1 → coneMap x ∈ U i → ∃ w,
      IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (e i) w x)
    (hA : A ≠ 0) {i j : ι} (hi : coneTurn A ∈ U i) (hj : A ∈ U j) :
    IsConformalAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) (e i ∘ coneTurn) (e j) A := by
  obtain ⟨x, hx, rfl⟩ := exists_coneMap_eq hA
  have hE {k : ι} {B : ℂ × EuclideanSpace ℝ (Fin 3)} (hB : B ∈ U k) : ∀ᶠ C in 𝓝 B,
      ContMDiffAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ (e k) C := by
    filter_upwards [(he.isOpen k).mem_nhds hB] with C hC
      using (he.contMDiffOn k).contMDiffAt ((he.isOpen k).mem_nhds hC)
  let φ : (ℝ × ProjectivePlane) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 4), 𝓘(ℝ, ℝ).prod (𝓡 4)⟯ ℝ × ProjectivePlane :=
    (Diffeomorph.refl _ _ _).prodCongr turnDiffeomorph
  obtain ⟨w, hw₁⟩ := hw j x hx hj
  obtain ⟨w', hw₂⟩ := hw i (φ x) hx (by rwa [← coneMap_turn hx] at hi)
  have h1 := (hw₂.comp (φ.isLocalDiffeomorph x)).congr (p' := coneTurn ∘ coneMap) (by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      using (coneMap_turn hy).symm)
  have h2 : IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3))
      (coneTurn.symm ∘ coneTurn ∘ coneMap) (e i ∘ coneTurn) (w' ∘ φ) x :=
    IsRootAt.postcomp (by
      rw [comp_assoc, coneTurn.self_comp_symm]
      exact h1) (coneTurn.symm.toDiffeomorph.isLocalDiffeomorph _)
  rw [← comp_assoc, coneTurn.symm_comp_self, id_comp] at h2
  have h3 := coneTurn.continuous.continuousAt.eventually (hE hi)
  refine hw₁.isConformalAt h2 (by simp) (hE hj)
    (fun h => he.surjective hj ((he.eq_zero_iff hj).1 h)) ?_ fun h => ?_
  · filter_upwards [h3] with B hB using hB.comp B coneTurn.contDiff.contMDiff.contMDiffAt
  · have h4 := he.surjective hi ((he.eq_zero_iff hi).1 h)
    rw [mfderiv_comp _ (h3.self_of_nhds.mdifferentiableAt (by simp))
      (coneTurn.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)]
    refine h4.comp ?_
    rw [mfderiv_eq_fderiv, coneTurn.fderiv]
    exact coneTurn.surjective

end FurtherProofs.SkeinTriangle
