/-
Slab foams turned upside down induce dual maps.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.DualMaps
import Canon.Lemmas.FoamCategories.Reidemeister.TurnedFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingEmpty
import Canon.Lemmas.LinkPoly.FoamEvaluation.MovedFoamClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# The dual of the map of a foam

A foam between two webs and the same foam upside down induce maps that are dual to each other: the
matrices on the colourings are transposed up to factors of the coloured webs.  Dual maps move the
degree alike.

* `FoamCat.isDual_overturned`, `FoamCat.isDual_turnedFoam`: **foams upside down** induce dual maps.
* `FoamCat.foamMap_emptyBetween`, `FoamCat.emptyPairing_foamMap`: classes and pairings as maps.
* `FoamCat.IsDual.mem_part`: **the dual of a homogeneous map** has its degree.
-/

open GlFoam Triangulation Witness

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb}

section Turned

variable (W : SlabFoam Γ Γ')

/-- The colour matrix of a foam turned upside down is the transposed one, up to the factors of the
coloured webs. -/
theorem colourMatrix_overturned_mul_dualFactor
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ)
    (γ γ') :
    SlabFoam.colourMatrix N (overturned W) γ' γ * dualFactor N Γ' γ' =
      SlabFoam.colourMatrix N W γ γ' * dualFactor N Γ γ := by
  classical
  unfold SlabFoam.colourMatrix
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_equiv (colouringOverturned W) (fun y => ?_) fun y hy => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, topPigments_overturned,
      bottomPigments_overturned, and_comm]
  · obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
    rw [mul_assoc, mul_assoc]
    refine (congrArg₂ (· * ·) (congrArg _ (numerator_upended W.toDecoratedFoam y))
      (transferWeight_mul_dualFactor (bottomPigments_overturned W y) (topPigments_overturned W y)
        (hΓ _ (W.isColouring_bottomPigments y)) (hΓ' _ (W.isColouring_topPigments y))
        (fun i => eulerChar_upended W.toDecoratedFoam _)
        (fun i j => eulerChar_upended W.toDecoratedFoam _) fun _ _ _ =>
          (openCircleCount_upended W.toDecoratedFoam y _ _ _ _).symm)).symm

/-- **A slab foam and the same foam upside down induce dual maps.** -/
theorem isDual_overturned (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') :
    IsDual (W.map hΓ hΓ') ((overturned W).map hΓ' hΓ) :=
  ⟨_, _, SlabFoam.hasColourBlock_map _ _ _, SlabFoam.hasColourBlock_map _ _ _, fun γ γ' =>
    colourMatrix_overturned_mul_dualFactor W hΓ.isFillable hΓ'.isFillable γ.1 γ'.1⟩

end Turned

/-- **A foam between webs and the same foam upside down induce dual maps.** -/
theorem isDual_turnedFoam (W : FoamBetween Γ Γ') (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') :
    IsDual (StateSpace.foamMap N ℤ W) (StateSpace.foamMap N ℤ (turnedFoam W)) := by
  have h := isDual_overturned W.toSlab hΓ hΓ'
  rwa [SlabFoam.map_toSlab, show overturned W.toSlab = (turnedFoam W).toSlab from rfl,
    SlabFoam.map_toSlab] at h

/-- A foam upside down moves the degree as much. -/
theorem foamMap_turnedFoam_mem_part {W : FoamBetween Γ Γ'} {d : ℤ}
    (hW : SlabFoam.HasWeightDegree N W.toSlab d) (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') {j : ℤ}
    {x : StateSpace N ℤ Γ'} (hx : x ∈ StateSpace.part N ℤ Γ' j) :
    StateSpace.foamMap N ℤ (turnedFoam W) x ∈ StateSpace.part N ℤ Γ (j + d) := by
  have h := SlabFoam.map_mem_part hΓ' hΓ (W := (turnedFoam W).toSlab) (d := d) (fun y => by
    obtain ⟨y, rfl⟩ := (colouringOverturned W.toSlab).surjective y
    obtain ⟨a, ha, e⟩ := hW y
    refine ⟨a, (numerator_upended W.toDecoratedFoam y).symm ▸ ha, ?_⟩
    rw [← e]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => eulerChar_upended W.toDecoratedFoam _)) hx
  rwa [SlabFoam.map_toSlab] at h

section Empty

/-- A foam out of the empty web, squeezed above the empty foam. -/
noncomputable def squeezedAbove (F : FoamBetween PlaneWeb.empty Γ) :
    F.toFoam.Relabelling (emptyBetween.stack F).toFoam where
  tri :=
    { toFun := Fin.natAdd emptyBetween.numTriangles
      invFun := Fin.cast (Nat.zero_add F.numTriangles)
      left_inv := fun t => Fin.ext (Nat.zero_add _)
      right_inv := fun t => Fin.ext (Nat.zero_add _) }
  point := upperHalf
  shift _ := 0
  injOn := upperHalf_injective.injOn
  vertex_eq t k := by
    rw [add_zero]
    exact congrFun (emptyBetween.stackVertex_natAdd F t) k
  next_eq s := by
    simp only [add_zero]
    exact emptyBetween.stackNext_upperSide F s
  thickness_eq t := by
    show emptyBetween.stackLabel F (Fin.natAdd emptyBetween.numTriangles t) = _
    simp [FoamBetween.stackLabel]

/-- A foam into the empty web, squeezed below the empty foam. -/
noncomputable def squeezedBelow (F : FoamBetween Γ PlaneWeb.empty) :
    F.toFoam.Relabelling (F.stack emptyBetween).toFoam where
  tri :=
    { toFun := Fin.castAdd emptyBetween.numTriangles
      invFun := fun t => t
      left_inv := fun t => rfl
      right_inv := fun t => rfl }
  point := lowerHalf
  shift _ := 0
  injOn := lowerHalf_injective.injOn
  vertex_eq t k := by
    rw [add_zero]
    exact congrFun (F.stackVertex_castAdd emptyBetween t) k
  next_eq s := by
    simp only [add_zero]
    exact F.stackNext_lowerSide emptyBetween s
  thickness_eq t := by
    show F.stackLabel emptyBetween (Fin.castAdd emptyBetween.numTriangles t) = _
    simp [FoamBetween.stackLabel]

/-- The empty foam has no facets. -/
instance : IsEmpty (Facet emptyBetween.vertex) :=
  ⟨by rintro ⟨t⟩; exact t.elim0⟩

/-- **The class of a foam into a web** is the image of that of the empty foam. -/
theorem foamMap_emptyBetween (F : FoamBetween PlaneWeb.empty Γ) :
    StateSpace.foamMap N ℤ F (StateSpace.foamClass N ℤ emptyBetween) =
      StateSpace.foamClass N ℤ F := by
  rw [StateSpace.foamMap_foamClass]
  refine StateSpace.foamClass_moved N ℤ (squeezedAbove F) (fun v _ h => Prod.ext rfl ?_)
    (fun v _ h => ?_) fun c => ?_
  · show (v.2 + 1) / 2 = v.2
    linarith
  · show (v.2 + 1) / 2 < 1
    linarith
  · have h : emptyBetween.upperColouring F ((squeezedAbove F).colouringEquiv N c) = c :=
      Colouring.ext_pigments fun t => (squeezedAbove F).pigments_colouringEquiv c t
    rw [FoamBetween.numerator_stack, h]
    exact (congrArg (· * F.numerator c) (Finset.prod_of_isEmpty _)).trans (one_mul _)

/-- **The pairing with a foam out of a web** is that of its map with the empty foam. -/
theorem emptyPairing_foamMap (G : FoamBetween Γ PlaneWeb.empty) (x : StateSpace N ℤ Γ) :
    StateSpace.emptyPairing N ℤ (StateSpace.foamMap N ℤ G x) = StateSpace.pairingWith N ℤ G x := by
  refine LinearMap.congr_fun (StateSpace.linearMap_ext
    (f := (StateSpace.emptyPairing N ℤ).comp (StateSpace.foamMap N ℤ G))
    (g := StateSpace.pairingWith N ℤ G) fun F => ?_) x
  rw [LinearMap.comp_apply, StateSpace.foamMap_foamClass, StateSpace.emptyPairing_foamClass,
    StateSpace.pairingWith_foamClass]
  refine (((F.stack G).stack emptyBetween).toDecoratedFoam.polynomialValue_eq_sum {()}
    (fun _ => (F.stack G).toDecoratedFoam) (FoamBetween.isClosed_stack _ _)
    (fun _ => FoamBetween.isClosed_stack F G) ?_ ℤ).trans (Finset.sum_singleton _ _)
  rw [Finset.sum_singleton]
  refine (squeezedBelow (F.stack G)).evaluation_eq_of_numerator N fun c => ?_
  have h : (F.stack G).lowerColouring emptyBetween
      ((squeezedBelow (F.stack G)).colouringEquiv N c) = c :=
    Colouring.ext_pigments fun t => (squeezedBelow (F.stack G)).pigments_colouringEquiv c t
  rw [FoamBetween.numerator_stack, h]
  exact (congrArg ((F.stack G).numerator c * ·) (Finset.prod_of_isEmpty _)).trans (mul_one _)

end Empty

namespace IsDual

/-- Over the empty web, which has one colouring, dual maps are equal. -/
theorem eq_of_empty {φ ψ : StateSpace N ℤ PlaneWeb.empty →ₗ[SymPoly N ℤ]
    StateSpace N ℤ PlaneWeb.empty} (h : IsDual φ ψ) : ψ = φ := by
  obtain ⟨B, B', hB, hB', e⟩ := h
  obtain rfl : B' = B := Matrix.ext fun γ γ' => by
    obtain rfl : γ = γ' := Subtype.ext (funext fun e => e.elim0)
    exact mul_right_cancel₀ (dualFactor_ne_zero γ.1) (e γ γ)
  exact hB'.unique hB

/-- **The dual of a homogeneous map** has its degree. -/
theorem mem_part {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ} (h : IsDual φ ψ)
    (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') {d : ℤ}
    (hφ : ∀ j, ∀ x ∈ StateSpace.part N ℤ Γ j, φ x ∈ StateSpace.part N ℤ Γ' (j + d)) {j : ℤ}
    {x : StateSpace N ℤ Γ'} (hx : x ∈ StateSpace.part N ℤ Γ' j) :
    ψ x ∈ StateSpace.part N ℤ Γ (j + d) := by
  have h₀ := (hasIntegralSplitting_empty N).isDualWeb
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, show 2 * (n : ℤ) + F.toDecoratedFoam.degree N + d =
      F.toDecoratedFoam.degree N + d + 2 * n by ring]
    refine StateSpace.smul_mem_part N ℤ hp (StateSpace.mem_part_of_pairing fun G hG => ?_)
    have e := ((isDual_turnedFoam G hΓ h₀).comp
      (h.symm.comp (isDual_turnedFoam F h₀ hΓ'))).eq_of_empty
    have hunit : StateSpace.foamClass N ℤ emptyBetween ∈ StateSpace.part N ℤ PlaneWeb.empty 0 :=
      Submodule.subset_span ⟨1, 0, emptyBetween, MvPolynomial.isHomogeneous_one _ _,
        fun f => isEmptyElim f, by simp [degree_emptyBetween], one_smul _ _⟩
    have hdeg := foamMap_turnedFoam_mem_part (hΓ'.hasWeightDegree_lower F hF) h₀ hΓ'
      (hφ _ _ (foamMap_turnedFoam_mem_part (hΓ.hasWeightDegree_upper G hG) hΓ h₀ hunit))
    rw [← emptyPairing_foamMap, ← foamMap_emptyBetween F]
    have e' := LinearMap.congr_fun e (StateSpace.foamClass N ℤ emptyBetween)
    simp only [LinearMap.comp_apply] at e'
    rw [← e']
    intro s hs
    rw [StateSpace.two_mul_degree_emptyPairing N ℤ hdeg s hs]
    ring
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

end IsDual

end FoamCat
