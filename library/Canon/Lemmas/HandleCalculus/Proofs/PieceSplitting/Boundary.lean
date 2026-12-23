/-
The boundary of the four-dimensional model as a closed three-manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain

/-!
# The boundary of the model one-handlebody

The boundary of `Trisection.model k` is, in the coordinates `((q₀, q₁), (q₂, q₃))`, the spun disc
with all the holes of `Manifold3.GenusBound`.  It gets its smooth structure, its orientation and a
collar in four-space on which the height of the model has the sign of the time.

## Main definitions

* `HandleCalculus.PieceSplitting.boundary k`: the closed oriented manifold.
* `HandleCalculus.PieceSplitting.incl`: its inclusion in four-space.

## Main results

* `HandleCalculus.PieceSplitting.range_incl`: it covers exactly the boundary of the model.
* `HandleCalculus.PieceSplitting.exists_collar`: the collar.
-/

open Set Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.PieceSplitting

open Manifold3.GenusBound

/-- The boundary of the model, a closed oriented three-manifold. -/
def boundary (k : ℕ) : Canon.ClosedOrientedManifold 3 where
  carrier := (isDefining_profileFun k Finset.univ).Carrier
  orientation := (isDefining_profileFun k Finset.univ).orientation.toOther

/-- The four coordinates of a point of `ℝ² × ℝ²`. -/
def toFour : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1 0, w.1 1, w.2 0, w.2 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a w => by ext i; fin_cases i <;> simp }

/-- The values of the four coordinates. -/
theorem toFour_apply (w : Ambient) : toFour w = !₂[w.1 0, w.1 1, w.2 0, w.2 1] :=
  rfl

/-- The coordinates determine the point. -/
theorem toFour_injective : Injective toFour := fun v w h => by
  have h' := fun i => congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u i) h
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
  · simpa [toFour_apply] using h' 0
  · simpa [toFour_apply] using h' 1
  · simpa [toFour_apply] using h' 2
  · simpa [toFour_apply] using h' 3

/-- The height of the model is the equation of the spun disc. -/
theorem height_toFour (k : ℕ) (w : Ambient) :
    Model.height k (toFour w) = spinFun (profileFun k Finset.univ) w := by
  simp [Model.height, toFour_apply, spinFun, profileFun_univ, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  ring

variable {k : ℕ}

/-- The inclusion of the boundary in four-space. -/
def incl (x : (boundary k).carrier) : EuclideanSpace ℝ (Fin 4) :=
  toFour ((isDefining_profileFun k Finset.univ).val x)

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 3) (𝓡 4) ∞ (incl (k := k)) :=
  toFour.contDiff.contMDiff.comp (isDefining_profileFun k Finset.univ).contMDiff_val

/-- The inclusion is continuous. -/
theorem continuous_incl : Continuous (incl (k := k)) :=
  contMDiff_incl.continuous

/-- The inclusion is injective. -/
theorem incl_injective : Injective (incl (k := k)) :=
  toFour_injective.comp (isDefining_profileFun k Finset.univ).val_injective

/-- The inclusion is a closed embedding. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding (incl (k := k)) :=
  continuous_incl.isClosedEmbedding incl_injective

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_incl (x : (boundary k).carrier) :
    Injective (mfderiv (𝓡 3) (𝓡 4) incl x) := by
  have hd : HasMFDerivAt 𝓘(ℝ, Ambient) (𝓡 4) toFour
      ((isDefining_profileFun k Finset.univ).val x) toFour :=
    toFour.hasFDerivAt.hasMFDerivAt
  have h := hd.comp x
    (((isDefining_profileFun k Finset.univ).contMDiff_val.mdifferentiableAt (by simp)).hasMFDerivAt)
  have he : mfderiv (𝓡 3) (𝓡 4) incl x = _ := h.mfderiv
  rw [he]
  exact toFour_injective.comp ((isDefining_profileFun k Finset.univ).injective_mfderiv_val x)

/-- The inclusion covers exactly the boundary of the model. -/
theorem range_incl : range (incl (k := k)) = frontier (Trisection.model k) := by
  rw [Model.frontier_model]
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    show Model.height k (toFour _) = 0
    exact (height_toFour k _).trans ((isDefining_profileFun k Finset.univ).spinFun_val x)
  · intro (hq : Model.height k q = 0)
    have he : toFour (!₂[q 0, q 1], !₂[q 2, q 3]) = q := by
      ext i
      fin_cases i <;> simp [toFour_apply]
    refine ⟨(isDefining_profileFun k Finset.univ).point (!₂[q 0, q 1], !₂[q 2, q 3]) ?_, he⟩
    rw [← height_toFour, he, hq]

/-- A point of the boundary has height zero. -/
theorem height_incl (x : (boundary k).carrier) : Model.height k (incl x) = 0 := by
  have h : incl x ∈ frontier (Trisection.model k) := range_incl ▸ mem_range_self x
  rwa [Model.frontier_model] at h

/-- The boundary is connected. -/
instance connectedSpace_boundary : ConnectedSpace (boundary k).carrier := by
  have h : IsConnected (range (incl (k := k))) :=
    range_incl ▸ (Model.isPathConnected_frontier k).isConnected
  have : ConnectedSpace (range (incl (k := k))) := Subtype.connectedSpace h
  exact (isClosedEmbedding_incl.toIsEmbedding.toHomeomorph).symm.surjective.connectedSpace
    (isClosedEmbedding_incl.toIsEmbedding.toHomeomorph).symm.continuous

/-- **A collar of the boundary in four-space**, on which the height of the model has the sign of
the time. -/
theorem exists_collar (k : ℕ) :
    ∃ c : (boundary k).carrier × ℝ → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ c ∧ Injective c ∧ (∀ y, c (y, 0) = incl y) ∧
        ∀ y t, c (y, t) ∈ Trisection.model k ↔ t ≤ 0 := by
  have hrange : range (incl (k := k)) = Model.height k ⁻¹' {0} := by
    rw [range_incl, Model.frontier_model]
    rfl
  have hC : IsCompact (Model.height k ⁻¹' {0}) := hrange ▸ isCompact_range continuous_incl
  obtain ⟨δ, hδ, c, hc, hi, h0, -, hh⟩ :=
    Canon.exists_levelCollar_subset (n := 3) (M := EuclideanSpace ℝ (Fin 4))
      (f := Model.height k) (e := incl (k := k)) isOpen_univ (subset_univ _) hC
      (Model.contDiff_height k).contMDiff contMDiff_incl incl_injective
      (fun y => injective_mfderiv_incl y) hrange fun y h => Model.fderiv_height_ne_zero
        (height_incl y) (by rwa [Canon.differential, mfderiv_eq_fderiv] at h)
  refine ⟨c, hc, hi, h0, fun y t => ?_⟩
  rw [Model.mem_model_iff, hh (y, t)]
  exact Canon.collarHeight_nonpos_iff hδ

end HandleCalculus.PieceSplitting

end
