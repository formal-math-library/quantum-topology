/-
Identity walls, and foams confined to half planes by them.
-/
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.FurtherProofs.SplitProduct.UnionBuild

/-!
# Walls over webs in half planes

The trace of the constant isotopy over a web has collars of height `1 / 6`, whatever the web.
Under or over it a foam is sheared into the half plane of the web, with its class or its values,
and then has collars of one height.

* `FurtherProofs.SplitProduct.idWall`: the wall.
* `FurtherProofs.SplitProduct.exists_confined_into`: foams into a web confined.
* `FurtherProofs.SplitProduct.exists_confined_out`: foams out of a web confined.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween

set_option maxSynthPendingDepth 3

/-- The wall over a web: two straight product foams, stacked. -/
noncomputable def idWall (Γ : PlaneWeb) : FoamBetween Γ Γ :=
  (IsSubdivision.refl Γ).downFoam.stack (IsSubdivision.refl Γ).downFoam

theorem foamMap_idWall (N : ℕ) (k : Type) [CommRing k] (Γ : PlaneWeb) :
    StateSpace.foamMap N k (idWall Γ) = LinearMap.id :=
  FoamCat.foamMap_stack_self (IsSubdivision.refl Γ).carriesColourings_down

/-- The straight product foam has collars of height `1 / 3`. -/
theorem collars_downFoam_refl (Γ : PlaneWeb) :
    (IsSubdivision.refl Γ).downFoam.toFoam.HasLowerCollar Γ (1 / 3) ∧
      (IsSubdivision.refl Γ).downFoam.toFoam.HasUpperCollar Γ (1 / 3) := by
  refine ⟨⟨subdivisionLowerFan Γ Γ, fun e j => ⟨?_, 0, fun k => ?_⟩, fun t k hk =>
      (exists_fan_of_level (rev := false) (l := 0) (k := k) (hk.trans
        (by norm_num [subdivisionLevel]))).1 rfl⟩,
    ⟨subdivisionUpperFan Γ Γ, fun e j => ⟨?_, 0, fun k => ?_⟩, fun t k hk =>
      (exists_fan_of_level (rev := false) (l := 3) (k := k) (hk.trans
        (by norm_num [subdivisionLevel]))).2 rfl⟩⟩
  · show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
    simp [subdivisionLabel]
  · show subdivisionVertex Γ Γ id false (subdivisionLowerFan Γ Γ (e, j)) (k + 0) = _
    rw [subdivisionLowerFan, subdivisionVertex_lower, add_zero]
    norm_num [fanStart, fanFinish, subdivisionLevel]
  · show subdivisionLabel Γ Γ (subdivisionCell Γ Γ _) = _
    simp [subdivisionLabel]
  · show subdivisionVertex Γ Γ id false (subdivisionUpperFan Γ Γ (e, j)) (k + 0) = _
    rw [subdivisionUpperFan, subdivisionVertex_upper, add_zero]
    norm_num [fanStart, fanFinish, subdivisionLevel]

theorem hasLowerCollar_idWall (Γ : PlaneWeb) :
    (idWall Γ).toFoam.HasLowerCollar Γ (1 / 6) := by
  have h := hasLowerCollar_stack (IsSubdivision.refl Γ).downFoam (IsSubdivision.refl Γ).downFoam
    (collars_downFoam_refl Γ).1
  rwa [show (1 / 3 : ℝ) / 2 = 1 / 6 by norm_num] at h

theorem hasUpperCollar_idWall (Γ : PlaneWeb) :
    (idWall Γ).toFoam.HasUpperCollar Γ (1 / 6) := by
  have h := hasUpperCollar_stack (IsSubdivision.refl Γ).downFoam (IsSubdivision.refl Γ).downFoam
    (collars_downFoam_refl Γ).2
  rwa [show (1 / 3 : ℝ) / 2 = 1 / 6 by norm_num] at h

/-- The wall over a web in a half plane lies over it. -/
theorem inHalf_idWall {σ : ℝ} {Γ : PlaneWeb}
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) : InHalf σ (idWall Γ) := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  have hs : (idWall Γ).vertex t k ∈ FoamCat.foamSupport (idWall Γ) :=
    Set.mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨k, rfl⟩⟩
  rw [show FoamCat.foamSupport (idWall Γ) = _ from FoamCat.foamSupport_stack _ _,
    FoamCat.foamSupport_downFoam_refl] at hs
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 < σ * p.1} :=
    convex_halfSpace_gt (σ • LinearMap.fst ℝ ℝ ℝ).isLinear 0
  have hweb : ∀ p ∈ FoamCat.webSupport Γ, 0 < σ * p.1 := fun p hp => by
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hp
    exact hconv.segment_subset (h e).1 (h e).2 he
  rcases hs with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;>
    exact (congrArg (fun u : Space => σ * u.1.1) e) ▸ hweb w.1 hw.1

/-- The map of space that shears the upper half of a stack above its middle. -/
noncomputable def upperShearPoint (b : ℝ) (v : Space) : Space :=
  ((v.1.1 + b * max 0 (2 * v.2 - 3 / 2), v.1.2), v.2)

theorem upperShearPoint_injective (b : ℝ) : Function.Injective (upperShearPoint b) :=
  fun v w h => by
  simp only [upperShearPoint, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h3] at h1
  exact Prod.ext (Prod.ext (add_right_cancel h1) h2) h3

variable {Γ Γ' : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ')
  (G : FoamBetween Γ' PlaneWeb.empty) (b : ℝ)

/-- A stack under a sheared foam is the stack, moved. -/
noncomputable def stackShearMove :
    Move (F.stack (shearAbove b W G)).toFoam (F.stack (W.stack G)).toFoam where
  tri := Equiv.refl _
  point := upperShearPoint b
  trans := ⟨Function.injective_id, upperShearPoint_injective b, fun t k => by
    change Fin (F.numTriangles + (W.stack G).numTriangles) at t
    show F.stackVertex (shearAbove b W G) t k = upperShearPoint b (F.stackVertex (W.stack G) t k)
    induction t using Fin.addCases with
    | left t =>
      rw [F.stackVertex_castAdd (W.stack G)]
      show F.stackVertex (shearAbove b W G) (Fin.castAdd _ t) k = _
      rw [F.stackVertex_castAdd (shearAbove b W G)]
      have h := (F.height_mem t k).2
      simp only [upperShearPoint, lowerHalf]
      rw [max_eq_left (by linarith)]
      simp
    | right t =>
      rw [F.stackVertex_natAdd (W.stack G)]
      refine (congrFun (Fin.append_right _ _ t) k).trans ?_
      show upperHalf (shear 0 b ((W.stack G).vertex t k)) = _
      simp only [upperShearPoint, upperHalf, shear, shearShift, zero_mul, zero_add]
      ring_nf, fun _ => rfl⟩
  thickness t := by
    change Fin (F.numTriangles + (W.stack G).numTriangles) at t
    induction t using Fin.addCases with
    | left t =>
      exact (F.stack_thickness_castAdd (shearAbove b W G) t).trans
        (F.stack_thickness_castAdd (W.stack G) t).symm
    | right t =>
      exact ((F.stack_thickness_natAdd (shearAbove b W G) t).trans rfl).trans
        (F.stack_thickness_natAdd (W.stack G) t).symm

/-- A foam sheared above has the values of the stack. -/
theorem polynomialValue_shearAbove (N : ℕ) (k : Type) [CommRing k] :
    (F.stack (shearAbove b W G)).toDecoratedFoam.polynomialValue N k =
      (F.stack (W.stack G)).toDecoratedFoam.polynomialValue N k := by
  have e : (F.stack (shearAbove b W G)).evaluation N = (F.stack (W.stack G)).evaluation N := by
    refine (stackShearMove F W G b).relabelling.evaluation_eq_of_numerator N fun c => ?_
    rw [F.numerator_stack (shearAbove b W G), F.numerator_stack (W.stack G)]
    congr 1
    · congr 1
      refine Colouring.ext_pigments fun t => ?_
      exact (stackShearMove F W G b).relabelling.pigments_colouringEquiv c (Fin.castAdd _ t)
    · rw [← keeps_shearAboveMove b W G]
      congr 1
      refine Colouring.ext_pigments fun t => ?_
      exact ((stackShearMove F W G b).relabelling.pigments_colouringEquiv c (Fin.natAdd _ t)).trans
        ((shearAboveMove b W G).relabelling.pigments_colouringEquiv
          (F.upperColouring (W.stack G) c) t).symm
  have h : (F.stack (shearAbove b W G)).toDecoratedFoam.integralValue N =
      (F.stack (W.stack G)).toDecoratedFoam.integralValue N :=
    DecoratedFoam.integralValue_eq _ N (F.isClosed_stack _) _
      ((DecoratedFoam.algebraMap_integralValue _ N (F.isClosed_stack _)).trans e.symm)
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val h))

variable {F W G b}

/-- **Foams into a web in a half plane, confined**: a foam over the half plane with the class of
a given one and an upper collar of height `1 / 12`. -/
theorem exists_confined_into {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) (N : ℕ) (k : Type) [CommRing k]
    (F : FoamBetween PlaneWeb.empty Γ) :
    ∃ F' : FoamBetween PlaneWeb.empty Γ, InHalf σ F' ∧
      F'.toFoam.HasUpperCollar Γ (1 / 12) ∧
        StateSpace.foamClass N k F' = StateSpace.foamClass N k F := by
  obtain ⟨a, ha⟩ := exists_inHalf_shearBelow hσ F (inHalf_idWall h)
  refine ⟨shearBelow a F (idWall Γ), ha, ?_, ?_⟩
  · have h := hasUpperCollar_shearStack F (idWall Γ) a (by norm_num) (hasUpperCollar_idWall Γ)
    rw [show (1 / 6 : ℝ) / 2 = 1 / 12 by norm_num] at h
    exact h
  · rw [foamClass_shearBelow, ← StateSpace.foamMap_foamClass, foamMap_idWall, LinearMap.id_apply]

/-- **Foams out of a web in a half plane, confined**: a foam over the half plane with the values
of a given one and a lower collar of height `1 / 12`. -/
theorem exists_confined_out {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) (N : ℕ) (k : Type) [CommRing k]
    (G : FoamBetween Γ PlaneWeb.empty) :
    ∃ G' : FoamBetween Γ PlaneWeb.empty, InHalf σ G' ∧
      G'.toFoam.HasLowerCollar Γ (1 / 12) ∧
        StateSpace.pairingWith N k G' = StateSpace.pairingWith N k G := by
  obtain ⟨b, hb⟩ := exists_inHalf_shearAbove hσ (inHalf_idWall h) G
  refine ⟨shearAbove b (idWall Γ) G, hb, ?_, ?_⟩
  · have h := hasLowerCollar_shearStack (idWall Γ) G b (by norm_num) (hasLowerCollar_idWall Γ)
    rw [show (1 / 6 : ℝ) / 2 = 1 / 12 by norm_num] at h
    exact h
  · refine StateSpace.linearMap_ext fun F => ?_
    have h1 : StateSpace.pairingWith N k G (StateSpace.foamMap N k (idWall Γ)
        (StateSpace.foamClass N k F)) =
          StateSpace.pairingWith N k G (StateSpace.foamClass N k F) := by
      rw [foamMap_idWall, LinearMap.id_apply]
    rw [StateSpace.foamMap_foamClass, StateSpace.pairingWith_foamClass] at h1
    rw [StateSpace.pairingWith_foamClass, polynomialValue_shearAbove, ← h1]
    exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val
      (DecoratedFoam.integralValue_eq _ N (F.isClosed_stack _) _
        ((DecoratedFoam.algebraMap_integralValue _ N (isClosed_stack _ _)).trans
          (FoamBetween.evaluation_stack_assoc F (idWall Γ) G N)))))

end FurtherProofs.SplitProduct
