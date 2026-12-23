import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.Hopf.CoendForm
import Canon.Lemmas.Hopf.Proofs.TangleFormValue
import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lyubashenko.Proofs.Contraction.SlabValue

/-!
# The morphism of a cut tangle is its tangle form

Let `A` be a finite-dimensional ribbon Hopf algebra with universal R-matrix `R` and pivotal element
`κ`, and let `X` be a finite-dimensional module.  A tangle whose `2m` ends lie on the bottom line
gives a morphism `X ⊗ X∨ ⊗ ⋯ ⊗ X ⊗ X∨ ⟶ 𝟙`.  Its values on tensors of basis vectors are the state
sums `Hopf.tangleForm` of a diagram of the tangle, for the matrices of `A` on the dual module.

## Main results

* `Hopf.cTangleMorphism_cutTensor_eq_eventForm`: the values are those of the word of events.
* `Hopf.cTangleMorphism_cutTensor_eq_tangleForm`: the values are those of the sliced diagram.
-/

open CategoryTheory MonoidalCategory TensorProduct Canon Canon.SlicedTangle
open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Diagram Diagram.Sliced Lyubashenko Lyubashenko.Contraction

namespace Lyubashenko.Contraction

/-- A word of slabs whose class has no closed component has no closing minimum. -/
theorem noClose_of_noCircles : ∀ {W : List (Slab sig)} {v : List Bool}
    (h : WordCat.IsPath v W []), (FramedHom.stacking.wordClass W h).NoCircles →
      NoClose (W.map evOfSlab)
  | [], _, _, _ => trivial
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, hc => by
    have hW := noClose_of_noCircles h (FramedHom.stacking.noCircles_comp hc).2
    cases g with
    | cup s => exact ⟨mate_ne_of_noCircles ⟨rfl, h⟩ hc, hW⟩
    | _ => exact hW

end Lyubashenko.Contraction

namespace Hopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {n m : ℕ} {X : FDRep k A}

attribute [local instance] FDRep.rigidCategory

/-- The identification of a module with the double dual is the evaluation. -/
theorem rightDualIso_leftDual_apply (x : X.V) (φ : (ᘁX : FDRep k A).V) :
    (show Module.Dual k (ᘁX : FDRep k A).V from
      (rightDualIso (X := (ᘁX : FDRep k A)) (Y₁ := X) inferInstance
        (RightRigidCategory.rightDual (ᘁX : FDRep k A)).exact).hom.1 x) φ =
      (show Module.Dual k X.V from φ) x := by
  have h := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (X := (ᘁX : FDRep k A)) (Y₁ := X) inferInstance
    (RightRigidCategory.rightDual (ᘁX : FDRep k A)).exact
  refine (congrArg (fun f : X ⊗ (ᘁX : FDRep k A) ⟶ 𝟙_ (FDRep k A) => f.1 (x ⊗ₜ[k] φ)) h).trans ?_
  exact contractFlip_tmul x φ

/-- The tensor at the cuts, read on the line of their ends, is a tensor of basis vectors. -/
theorem isLineVec_cutTensor {b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V} {x : Fin n → X.V}
    (hx : ∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) : ∀ (m : ℕ) (a c : Fin m → Fin n),
    IsLineVec b ((List.finRange m).flatMap fun j => [(false, a j), (true, c j)])
      (cutColours m fun _ => X)
      (((cutObjIso m fun _ => X).hom ≫ (lineIso (cutColours m fun _ => X)).hom).1
        (FDRep.cutTensor m (fun _ => X) fun j => x (a j) ⊗ₜ[k] b (c j)))
  | 0, _, _ => .nil
  | m + 1, a, c => by
    have ih := isLineVec_cutTensor hx m (fun j => a j.succ) fun j => c j.succ
    have h := (ih.cons (true, c 0)).cons (false, a 0)
    have e : (show Module.Dual k (ᘁX : FDRep k A).V from
        (rightDualIso (X := (ᘁX : FDRep k A)) (Y₁ := X) inferInstance
          (RightRigidCategory.rightDual (ᘁX : FDRep k A)).exact).hom.1 (x (a 0))) =
        b.coord (a 0) :=
      LinearMap.ext fun φ => (rightDualIso_leftDual_apply _ φ).trans (hx _ _).symm
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine (congrArg (IsLineVec b _ _) ?_).mpr h
    exact congrArg (fun t : Module.Dual k (ᘁX : FDRep k A).V => t ⊗ₜ[k] (b (c 0) ⊗ₜ[k]
      ((cutObjIso m fun _ => X).hom ≫ (lineIso (cutColours m fun _ => X)).hom).1
        (FDRep.cutTensor m (fun _ => X) fun j => x (a j.succ) ⊗ₜ[k] b (c j.succ)))) e

variable {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ)
  {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)}
  (hθ : letI := FDRep.braidedCategory hR; TensorCat.IsRibbon θ)
  (ht : ∀ X : FDRep k A, (θ.hom.app X).1 = X.ρ (twistElement k R κ))

section Value

variable {b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V} {x : Fin n → X.V}
  (hx : ∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) {f : FT.of (cutWord m) ⟶ FT.of []}
  {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f L) {W : List (Slab sig)}
  (h : WordCat.IsPath (cutWord m) W [])
  (hW : (FramedHom.stacking.wordClass W h : FT.of (cutWord m) ⟶ FT.of []) = f)
  (a c : Fin m → Fin n)

include hκ ht hx h hW in
/-- The morphism of a cut tangle, on a tensor of basis vectors, is the state sum of a word of events
that gives the tangle. -/
theorem cTangleMorphism_cutTensor_eq_eventForm :
    letI := FDRep.braidedCategory hR
    (cTangleMorphism hθ hf fun _ => X).1
        (FDRep.cutTensor m (fun _ => X) fun j => x (a j) ⊗ₜ[k] b (c j)) =
      eventForm (toMatrixRep b) R κ (W.map evOfSlab)
        ((List.finRange m).flatMap fun j => [(false, a j), (true, c j)]) := by
  let _ := FDRep.braidedCategory hR
  let _ := TensorCat.toOtherRibbonCategory θ hθ
  subst hW
  have h1 := zv_evOfSlab hθ (fun _ => rfl) (F := 𝟙_ (FDRep k A)) (fun _ => 0) 0 h hf.1
    (cutColours_map_snd m fun _ => X) (hf.admits_cutColours fun _ => X)
  have h2 := (cTangleMorphism_eq_cval hθ hf fun _ => X).trans
    ((congrArg (_ ≫ ·) h1.symm).trans (Category.assoc _ _ _).symm)
  refine (LinearMap.congr_fun (congrArg Subtype.val h2) _).trans ?_
  exact (isLineVec_cutTensor hx m a c).zv_apply hR hκ hθ ht _ _
    ((cutColours_map_snd m fun _ => X).symm ▸ valid_evOfSlab h) (noClose_of_noCircles h hf.1)

include hκ ht hx h hW in
/-- **The morphism of a cut tangle is its tangle form.**  Let the tangle be given by a sliced
diagram `T` whose `2m` ends lie on the bottom line, and let `x` and `b` be dual bases of a module
`X` and of its dual.  The morphism `X ⊗ X∨ ⊗ ⋯ ⊗ X ⊗ X∨ ⟶ 𝟙` of the tangle takes the tensor of the
`x (a j) ⊗ b (c j)` to the state sum of `T` for the matrices of the dual module. -/
theorem cTangleMorphism_cutTensor_eq_tangleForm {T : List (List Elementary)}
    (hT : IsSliced T (2 * m) 0) {dir : ℕ × ℕ → TangleEnd Unit}
    (hWT : W.map evOfSlab = evs (toSlices dir (wordPieces 0 T))) :
    letI := FDRep.braidedCategory hR
    (cTangleMorphism hθ hf fun _ => X).1
        (FDRep.cutTensor m (fun _ => X) fun j => x (a j) ⊗ₜ[k] b (c j)) =
      tangleForm (toMatrixRep b) R κ T
        ((List.finRange m).flatMap fun j => [(false, a j), (true, c j)]) := by
  rw [cTangleMorphism_cutTensor_eq_eventForm hR hκ hθ ht hx hf h hW, hWT,
    tangleForm_eq_eventForm _ R κ dir T hT (by simp [Nat.mul_comm])]

end Value

end Hopf
