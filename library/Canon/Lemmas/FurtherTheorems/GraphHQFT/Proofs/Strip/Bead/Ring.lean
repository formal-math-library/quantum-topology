/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.ConstructionCrossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualReps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfStrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Coupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# Half an arc and the annulus of triangles around it

Four triangles are around half an arc.  Its weight is given by their labels and states.  If it
passes behind faces of one degree, then its vector is that of a strand through a cell.

## Main definitions

* `FurtherTheory.GraphHQFT.PassesBehind`: a strand passes behind faces of one degree.
* `FurtherTheory.GraphHQFT.ringArc`: the weight of half an arc.
* `FurtherTheory.GraphHQFT.beadVector`, `FurtherTheory.GraphHQFT.beadCovector`: the vector of half
  an arc that starts at a coupon, and the covector of one that ends there.

## Main results

* `FurtherTheory.GraphHQFT.ringArc_true`, `FurtherTheory.GraphHQFT.finsum_ringArc`: the weight of
  one half, and of two halves at a coupon with the identity.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum TensorCat.Grading
open FurtherTheorems.GraphHQFT (asOutput_strand_eq_strandCovector cellNumber inverseBraiding_dual
  ringSide slotLabel strand_eq_strandVector strandCovector strandVector throughCell)
open FieldTheoryResults.CouponRows (Cell)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {S : BraidedGCrossed k G γ.GCentre} {R : Reps k γ} {V U : γ.GCentre}

section Middle

variable (V) (hi lo : R.Label) (n : ℕ)

open scoped Classical in
/-- A vector at the middle of an arc. -/
def midVector : R.obj hi ⟶ R.obj lo ⊗ V.1 :=
  if h : γ.component 1 (R.obj lo) then
    vec k (R.obj hi) (V.1 ⊗ R.obj lo) n ≫ (V.2.β _ h).hom else 0

open scoped Classical in
/-- A covector at the middle of an arc. -/
def midCovector : R.obj lo ⊗ V.1 ⟶ R.obj hi :=
  if h : γ.component 1 (R.obj lo) then
    (V.2.β _ h).inv ≫ covec k (R.obj hi) (V.1 ⊗ R.obj lo) n else 0

variable (hS : IsGCentreConstruction γ S) (hγ : γ.IsGFusion k) (g : G) (v : R.Label)
  (z : Cell R.Label ℕ)

/-- **The vector of half an arc** that starts at a coupon, through the cell `z`. -/
def beadVector : R.obj v ⟶ ((S.action.F g).obj V).1 ⊗ R.obj z.side :=
  strandVector (hS.crossing hγ) (V := fun _ : Unit => V) (T := R.obj) (hi := fun _ => hi)
    (lo := fun _ => lo) (fun a b c n => vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (fun _ _ _ n => covec k _ _ n) (fun _ => midVector V hi lo n) (g, ()) v z

/-- **The covector of half an arc** that ends in a coupon, through the cell `z`. -/
def beadCovector : ((S.action.F g).obj V).1 ⊗ R.obj z.side ⟶ R.obj v :=
  strandCovector (hS.crossing hγ) (V := fun _ : Unit => V) (T := R.obj) (hi := fun _ => hi)
    (lo := fun _ => lo) (fun a b c n => vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
    (fun _ _ _ n => covec k _ _ n) (fun _ => midCovector V hi lo n) (g, ()) v z

variable {V hi lo n}

theorem beadVector_eq_zero (h : Module.finrank k (R.obj hi ⟶ V.1 ⊗ R.obj lo) ≤ n) :
    beadVector V hi lo n hS hγ g v z = 0 := by
  have h₀ : midVector V hi lo n = 0 := by
    rw [midVector]
    split_ifs
    · rw [vec_eq_zero h, Limits.zero_comp]
    · rfl
  have key : ∀ {v A d h B l c s V U : C} (x₀ : v ⟶ A ⊗ d) (x₁ : d ⟶ h ⊗ B) (x₂ : A ⊗ l ⟶ c)
      (κ : c ⊗ V ⟶ U ⊗ c) (x₃ : c ⊗ B ⟶ s), throughCell x₀ x₁ 0 x₂ κ x₃ = 0 := by
    intros
    simp [throughCell]
  rw [beadVector, strandVector, h₀]
  split_ifs
  exacts [key _ _ _ _ _, rfl]

end Middle

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]

/-- **A strand passes behind faces of the degree `g`**, where its colour changes from `V` to `U`. -/
structure PassesBehind (hS : IsGCentreConstruction γ S) (g : G) (θ : U ≅ (S.action.F g).obj V)
    (κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A) : Prop where
  eq_of_mem (e : Bool) {A : C} (hA : γ.component g A) : κ e A =
    (hS.inverseBraiding hA (signed e V)).hom ≫
      (signedIso (S.action.F g) θ (rfl : e = e)).inv.f ▷ A
  eq_zero (e : Bool) {A : C} (hA : ¬ γ.component g A) : κ e A = 0

section Arc

variable (κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A) (e : Bool)
  (l : Fin 4 → Fin 3 → R.Label) (s : Fin 4 → ℕ) (m n : ℕ)

/-- The vector of half an arc with the end `e`, by the labels `l` and states `s` of the annulus of
triangles around it.  These are read backwards. -/
def ringStrand :=
  halfStrand k (fun L R => fromMiddle k (GCentre.forget γ) V m L R e) (κ (e != false))
    (fun o => o == e) (fun near o i => R.obj (l (cellNumber near (o == e)) i.rev))
    fun near o => s (cellNumber near (o == e))

/-- **The weight of half an arc** with the end `e`, by the labels `l` and states `s` of the annulus
of triangles around it.  These are read backwards. -/
def ringArc : k :=
  halfArc (GCentre.forget γ) (fun o => o == e) e (κ (e != false))
    (fun near o i => R.obj (l (cellNumber near (o == e)) i.rev))
    (fun near o => s (cellNumber near (o == e))) m n

end Arc

variable {hS : IsGCentreConstruction γ S} (hγ : γ.IsGFusion k) {g : G} {hi lo : R.Label} (n : ℕ)
  (v : R.Label) (z : Cell R.Label ℕ) {θ : U ≅ (S.action.F g).obj V}
  {κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A} (hκ : PassesBehind hS g θ κ)
  (hlo : γ.component 1 (R.obj lo))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
private theorem whiskerRight_comp_cancel {X Y Z A B : C} {f : A ⟶ B} {f' : B ⟶ A}
    (h : f ≫ f' = 𝟙 A) (x : X ⟶ A ⊗ Y) (y : A ⊗ Y ⟶ Z) : (x ≫ f ▷ Y) ≫ f' ▷ Y ≫ y = x ≫ y := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]

include hκ hlo

theorem ringStrand_true_comp :
    (ringStrand κ true (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n :
      R.obj v ⟶ U.1 ⊗ R.obj z.side) ≫ θ.hom.f ▷ R.obj z.side =
        beadVector V hi lo n hS hγ g v z := by
  have h₁ : θ.inv.f ≫ θ.hom.f = 𝟙 _ := congrArg (fun m => m.f) θ.inv_hom_id
  refine strand_eq_strandVector (hS.crossing hγ) (T := R.obj) (V := fun _ : Unit => V)
    (hi := fun _ => hi) (lo := fun _ => lo) (deg := fun j => j.1) R.component_obj_iff (g, ()) θ.hom
    (κ true) (fun A hA => ?_) (fun A hA => hκ.eq_zero true hA) (fun _ => midVector V hi lo n)
    (vec k (R.obj hi) (V.1 ⊗ R.obj lo) n) hlo (dif_pos hlo) v z
  rw [hκ.eq_of_mem true hA]
  change ((hS.inverseBraiding hA V).hom ≫ θ.inv.f ▷ A) ≫ θ.hom.f ▷ A = (hS.inverseBraiding hA V).hom
  rw [Category.assoc, ← comp_whiskerRight, h₁, id_whiskerRight, Category.comp_id]

theorem comp_asOutput_ringStrand_false (hF : IsPivotalFunctor (S.action.F g)) :
    θ.inv.f ▷ R.obj z.side ≫ asOutput (GCentre.forget γ) U false
      (ringStrand κ false (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n :
        R.obj z.side ⟶ (signed false U).1 ⊗ R.obj v) = beadCovector V hi lo n hS hγ g v z := by
  refine asOutput_strand_eq_strandCovector (hS.crossing hγ) (T := R.obj) (V := fun _ : Unit => V)
    (hi := fun _ => hi) (lo := fun _ => lo) (deg := fun j => j.1) R.component_obj_iff (g, ()) θ
    (κ false) (fun A hA => ?_) (fun A hA => hκ.eq_zero false hA) (fun _ => midCovector V hi lo n) n
    hlo (dif_pos hlo) v z
  rw [hκ.eq_of_mem false hA]
  exact inverseBraiding_dual hS hγ hA hF θ

/-- **The weight of half an arc** that starts at a coupon. -/
theorem ringArc_true (n' : ℕ) :
    ringArc κ true (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n n' =
      StateSum.sphericalTrace k (R.obj v)
        (beadVector V hi lo n hS hγ g v z ≫ θ.inv.f ▷ R.obj z.side ≫ covec k _ _ n') := by
  rw [← ringStrand_true_comp hγ n v z hκ hlo]
  exact congrArg (StateSum.sphericalTrace k (R.obj v)) (whiskerRight_comp_cancel
    (congrArg (fun m => m.f) θ.hom_inv_id) _ _).symm

/-- **The weight of two halves of arcs** at a coupon with the identity. -/
theorem finsum_ringArc (hF : IsPivotalFunctor (S.action.F g)) {hi' lo' : R.Label}
    (hlo' : γ.component 1 (R.obj lo')) (n' : ℕ) (z' : Cell R.Label ℕ) (hz : z.side = z'.side)
    (c : k) :
    ∑ᶠ (n₁ : ℕ) (n₂ : ℕ),
        ringArc κ true (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n n₁ *
        ringArc κ false (fun t i => slotLabel v z'.side hi' lo' z' (ringSide t i)) z'.state n' n₂ *
        c * StateSum.sphericalTrace k (R.obj v) (vec k _ (U.1 ⊗ R.obj z.side) n₁ ≫
          asOutput (GCentre.forget γ) U false (vec k (R.obj z.side) (_ ⊗ R.obj v) n₂)) =
      c * StateSum.sphericalTrace k (R.obj v) (beadVector V hi lo n hS hγ g v z ≫
        _ ◁ eqToHom (congrArg R.obj hz) ≫ beadCovector V hi' lo' n' hS hγ g v z') := by
  obtain ⟨a₀, a₁, a₂, a₃, s, st⟩ := z'
  obtain rfl : z.side = s := hz
  let z' : Cell R.Label ℕ := ⟨a₀, a₁, a₂, a₃, z.side, st⟩
  let x : R.obj v ⟶ U.1 ⊗ R.obj z.side :=
    ringStrand κ true (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n
  let y : R.obj z.side ⟶ (signed false U).1 ⊗ R.obj v :=
    ringStrand κ false (fun t i => slotLabel v z.side hi' lo' z' (ringSide t i)) st n'
  have hx : ∀ m, ringArc κ true (fun t i => slotLabel v z.side hi lo z (ringSide t i)) z.state n m =
      StateSum.sphericalTrace k (R.obj v) (x ≫ covec k (R.obj v) (U.1 ⊗ R.obj z.side) m) :=
    fun _ => rfl
  simp only [hx]
  refine (finsum_asOutput hγ.isNonDegenerate (F := GCentre.forget γ) U x y c).trans ?_
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← ringStrand_true_comp hγ n v z hκ hlo, ← comp_asOutput_ringStrand_false hγ n' v z' hκ hlo' hF]
  exact congrArg (fun f => c * StateSum.sphericalTrace k (R.obj v) f) (whiskerRight_comp_cancel
    (congrArg (fun m => m.f) θ.hom_inv_id) _ _).symm

end FurtherTheory.GraphHQFT

end
