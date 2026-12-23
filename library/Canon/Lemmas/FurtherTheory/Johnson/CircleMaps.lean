/-
Maps to the circle and the action on the fundamental group of a surface with one boundary circle.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SurfaceClass
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Surface.TorelliGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Maps to the circle see the exponent vectors

Let the fundamental group of a surface of type `(g, 1, 0)` be marked by a free group on `2 g`
letters. Every character of the free group is the winding of a map to the circle, so a self-map
which changes no winding fixes all exponent vectors; a diffeomorphism with this property acts
trivially on the first homology.

## Main results

* `FurtherTheory.Johnson.exists_circleMap_winding`: every character is a winding.
* `FurtherTheory.Johnson.winding_mapOfEq`, `FurtherTheory.Johnson.winding_eq_degree`: windings of
  images of loops and of representatives of free loops.
* `FurtherTheory.Johnson.expo_eq_of_forall_winding`: windings determine the exponent vector.
* `FurtherTheory.Johnson.mk_mem_torelliGroup_of_forall_expo`: fixed exponent vectors give an element
  of the Torelli group.
-/

open CategoryTheory AlgebraicTopology Bruschlinsky FundamentalGroup
open scoped Manifold ContDiff
open Surface.Johnson (expo expo_of expo_inv expo_mul)

noncomputable section

namespace FurtherTheory.Johnson

/-- The winding of a class of maps to the circle along a loop. -/
abbrev winding {X : Type*} [TopologicalSpace X] {x : X} (b : H1 X) (a : FundamentalGroup X x) :
    ℤ :=
  loopPairing x b (Additive.ofMul (Abelianization.of a))

section Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {x : S}

/-- **Every character is a winding** on a surface of type `(g, 1, 0)`. -/
theorem exists_circleMap_winding (hS : _root_.Surface.IsOfType S g 1 0)
    (E : FundamentalGroup S x ≃* FreeGroup (Fin g ⊕ Fin g))
    (χ : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ) :
    ∃ b : H1 S, ∀ a, winding b a = (χ (E a)).toAdd := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨hfin, hrank, -⟩ := hS.finrank_H1
  have hr : g + g ≤ Module.finrank ℤ (H1 S) := by have := hrank one_pos; omega
  let s : Fin (g + g) → Additive (Abelianization (FundamentalGroup S x)) := fun i =>
    Additive.ofMul (Abelianization.of (E.symm (FreeGroup.of (finSumFinEquiv.symm i))))
  have hs : AddSubgroup.closure (Set.range s) = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.toMul
    obtain ⟨w, rfl⟩ := E.symm.surjective a
    rw [← ofMul_toMul z, ← ha]
    change Additive.ofMul (Abelianization.of (E.symm w)) ∈ _
    clear ha
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact zero_mem _
    | of y =>
      exact AddSubgroup.subset_closure ⟨finSumFinEquiv y, by simp [s]⟩
    | inv_of y hy => rw [map_inv, map_inv]; exact neg_mem hy
    | mul p q hp hq => rw [map_mul, map_mul]; exact add_mem hp hq
  obtain ⟨e⟩ := nonempty_addEquiv_abelianization_of_closure_eq_top x s hs hr
  obtain ⟨b, hb⟩ := exists_loopPairing_eq_of_rank x e hr
    (MonoidHom.toAdditiveLeft (Abelianization.lift (χ.comp E.toMonoidHom)))
  exact ⟨b, fun a => by rw [winding, hb]; rfl⟩

/-- **Windings determine the exponent vector.** -/
theorem expo_eq_of_forall_winding (hS : _root_.Surface.IsOfType S g 1 0)
    (E : FundamentalGroup S x ≃* FreeGroup (Fin g ⊕ Fin g)) {a a' : FundamentalGroup S x}
    (h : ∀ b : H1 S, winding b a = winding b a') : expo (E a) = expo (E a') := by
  refine Finsupp.ext fun y => ?_
  obtain ⟨b, hb⟩ := exists_circleMap_winding hS E
    ((AddMonoidHom.toMultiplicative (Finsupp.applyAddHom y)).comp
      (FreeGroup.exponentVector (Fin g ⊕ Fin g)))
  have := h b
  rw [hb, hb] at this
  exact this

end Surface

section Loops

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The winding along the image of a loop is the winding of the pulled back class. -/
theorem winding_mapOfEq (F : C(X, Y)) {x : X} {y : Y} (hF : F x = y) (b : H1 Y)
    (a : FundamentalGroup X x) :
    winding b (mapOfEq F hF a) = winding (pullback F b) a := by
  obtain ⟨u, rfl⟩ := cls_surjective b
  subst hF
  rw [winding, winding, pullback_cls, loopPairing_cls, loopPairing_cls,
    FundamentalGroup.mapOfEq_rfl_apply]
  induction a using Path.Homotopic.Quotient.ind with | mk p => rfl

/-- The winding along a representative of a free loop is the degree along the loop. -/
theorem winding_eq_degree {x : X} {a : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop a γ) (b : H1 X) : winding b a = Bruschlinsky.degree γ b := by
  obtain ⟨u, rfl⟩ := cls_surjective b
  rw [winding, loopPairing_cls, degree_cls, (Circle.representsLoop_iff _ _).1 (h.map u)]
  rfl

end Loops

section Torelli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- **A diffeomorphism which fixes all exponent vectors is in the Torelli group.** -/
theorem mk_mem_torelliGroup_of_forall_expo [PathConnectedSpace S] (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (f : _root_.Surface.diffeoGroup o (∅ : Set S))
    (h : ∀ a, expo (E (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a)) = expo (E a)) :
    (QuotientGroup.mk f : _root_.Surface.Mod o (∅ : Set S)) ∈ _root_.Surface.torelliGroup o := by
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ :=
    ULift.moduleEquiv (R := ℤ) (M := ℤ)
  -- the class of a loop factors through the exponent vector
  let L : ((Fin g ⊕ Fin g) →₀ ℤ) →+ _ := Finsupp.liftAddHom fun y =>
    zmultiplesHom _ (Hurewicz.loopClass ψ x₀ (Additive.ofMul (E.symm (FreeGroup.of y))))
  have hL : ∀ w, Hurewicz.loopClass ψ x₀ (Additive.ofMul (E.symm w)) = L (expo w) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, ofMul_one, map_zero, Surface.Johnson.expo_one, map_zero]
    | of y => simp [L]
    | inv_of y hy => rw [map_inv, ofMul_inv, map_neg, hy, expo_inv, map_neg]
    | mul p q hp hq => rw [map_mul, ofMul_mul, map_add, hp, hq, expo_mul, map_add]
  have key : ∀ (u : C(S, S)) {y : S} (hy : u x₀ = y) (a : FundamentalGroup S x₀),
      Hurewicz.loopClass ψ y (Additive.ofMul (mapOfEq u hy a)) =
        (_root_.Surface.torelliGroup.homology.map (TopCat.ofHom u)).hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul a)) := by
    intro u y hy a
    subst hy
    rw [FundamentalGroup.mapOfEq_rfl_apply]
    exact (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul a)).symm
  change _root_.Surface.torelliGroup.diffeoAction o f = 1
  ext : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ x₀ z
  have hkey := key ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) a.toMul
  refine hkey.symm.trans ?_
  rw [← E.symm_apply_apply (mapOfEq _ _ a.toMul), hL, h, ← hL, E.symm_apply_apply]
  rfl

end Torelli

end FurtherTheory.Johnson
