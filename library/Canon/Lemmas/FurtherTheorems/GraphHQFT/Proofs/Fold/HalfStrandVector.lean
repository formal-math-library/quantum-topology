/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Crossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualCrossing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotSides

/-!
# The vectors of the half strands of a graph

A half strand of a graph at a coupon has the vector of its slot, for the labels on the sides of the
four triangles of the slot.

## Main definitions

* `FurtherTheorems.GraphHQFT.cellNumber`: the triangle near or far, on the left or on the right.
* `FurtherTheorems.GraphHQFT.slotLabel`: the labels by the numbers of the sides.

## Main results

* `FurtherTheorems.GraphHQFT.halfStrand_comp_eq_strandVector`,
  `FurtherTheorems.GraphHQFT.comp_asOutput_halfStrand_eq_strandCovector`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading FurtherTheory.GraphHQFT
open FieldTheoryResults.CouponRows (Cell)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The number of the triangle of a slot that is near the coupon or not, on the left or on the right
of the strand. -/
def cellNumber (near left : Bool) : Fin 4 :=
  bif left then bif near then 0 else 1 else bif near then 3 else 2

/-- The labels on the sides of the triangles of a slot. -/
def slotLabel {J I₀ : Type*} (v v' hi lo : J) (z : Cell J I₀) : Fin 8 → J :=
  ![z.upLeft, v, z.downLeft, z.upRight, hi, lo, z.cut, v']

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  (hγ : γ.IsGFusion k) {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  (hS : IsGCentreConstruction γ (Crossing.structure' (k := k) hγ.anchor cr)) {ι : Type}
  {V : ι → γ.GCentre} {J : Type*} {T : J → C} {deg : J → G}
  (hT : ∀ {j g}, γ.component g (T j) ↔ deg j = g) {hi lo : ι → J}

include hT

/-- **The vector of a strand below a coupon** is that of its cell. -/
theorem halfStrand_comp_eq_strandVector {ε : Bool} (hε : ε = true) {V₀ U : γ.GCentre} (s : G × ι)
    (hV : V₀ = V s.2)
    (θ₀ : U ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1).obj V₀)
    {κ : ∀ A : C, A ⊗ (signed (ε != false) V₀).1 ⟶ (signed (ε != false) U).1 ⊗ A}
    (hκ : ∀ A (hA : γ.component s.1 A),
      κ A = (hS.inverseBraiding hA (signed (ε != false) V₀)).hom ≫
        (signedIso ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1) θ₀
          (rfl : (ε != false) = (ε != false))).inv.f ▷ A)
    (hκ' : ∀ A, ¬ γ.component s.1 A → κ A = 0)
    (θ : signed (ε != false) U ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1).obj
      (V s.2)) (hθ : θ.hom ≍ θ₀.hom) {n : ℕ} {y : ∀ a, T (hi a) ⟶ T (lo a) ⊗ (V a).1}
    (hl : γ.component 1 (T (lo s.2)))
    (hy : y s.2 = vec k (T (hi s.2)) ((V s.2).1 ⊗ T (lo s.2)) n ≫ ((V s.2).2.β _ hl).hom)
    {ρ : Bool → Bool} (hρ : ∀ o, ρ o = o) {v v' : J} {z : Cell J ℕ} (hz : z.side = v') :
    (halfStrand k (fun L R => fromMiddle k (GCentre.forget γ) V₀ n L R ε) κ ρ
        (fun near o t =>
          T (slotLabel v v' (hi s.2) (lo s.2) z (ringSide (cellNumber near o) t.rev)))
        fun near o => z.state (cellNumber near o)) ≫ θ.hom.f ▷ T v' =
      strandVector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n) y s
        v z ≫ _ ◁ eqToHom (congrArg T hz) := by
  subst hε hV hz
  obtain rfl : ρ = id := funext hρ
  obtain rfl : θ = θ₀ := Iso.ext (eq_of_heq hθ)
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  refine Eq.trans ?_ (strand_eq_strandVector (T := T) (k := k) cr hT s θ.hom κ
    (fun A hA => ?_) hκ' y (vec k (T (hi s.2)) ((V s.2).1 ⊗ T (lo s.2)) n) hl hy v z)
  · rfl
  · have h₁ : θ.inv.f ≫ θ.hom.f = 𝟙 _ := congrArg (fun m => m.f) θ.inv_hom_id
    have h₂ : ∀ {X Y Z : C} (a : X ⟶ Y ⊗ A) (b : Y ⟶ Z) (c : Z ⟶ Y), b ≫ c = 𝟙 _ →
        (a ≫ b ▷ A) ≫ c ▷ A = a := fun a b c h => by
      rw [Category.assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]
    exact (congrArg (· ≫ θ.hom.f ▷ A) (hκ A hA)).trans ((h₂ _ _ _ h₁).trans
      (hS.inverseBraiding_hom_eq hγ hA (V s.2)))

/-- **The covector of a strand above a coupon** is that of its cell. -/
theorem comp_asOutput_halfStrand_eq_strandCovector
    (hF : ∀ g, IsPivotalFunctor ((Crossing.structure' (k := k) hγ.anchor cr).action.F g))
    {ε : Bool} (hε : ε = false) {V₀ U : γ.GCentre} (s : G × ι) (hV : V₀ = V s.2)
    (θ₀ : U ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1).obj V₀)
    {κ : ∀ A : C, A ⊗ (signed (ε != false) V₀).1 ⟶ (signed (ε != false) U).1 ⊗ A}
    (hκ : ∀ A (hA : γ.component s.1 A),
      κ A = (hS.inverseBraiding hA (signed (ε != false) V₀)).hom ≫
        (signedIso ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1) θ₀
          (rfl : (ε != false) = (ε != false))).inv.f ▷ A)
    (hκ' : ∀ A, ¬ γ.component s.1 A → κ A = 0)
    (θ : signed (ε != true) U ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F s.1).obj
      (V s.2)) (hθ : θ.hom ≍ θ₀.hom) {n : ℕ} {y : ∀ a, T (lo a) ⊗ (V a).1 ⟶ T (hi a)}
    (hl : γ.component 1 (T (lo s.2)))
    (hy : y s.2 = ((V s.2).2.β _ hl).inv ≫ covec k (T (hi s.2)) ((V s.2).1 ⊗ T (lo s.2)) n)
    {ρ : Bool → Bool} (hρ : ∀ o, ρ o = !o) {v v' : J} {z : Cell J ℕ} (hz : v' = z.side) :
    θ.inv.f ▷ T v' ≫ asOutput (GCentre.forget γ) U ε
        (halfStrand k (fun L R => fromMiddle k (GCentre.forget γ) V₀ n L R ε) κ ρ
          (fun near o t => T (slotLabel v v' (hi s.2) (lo s.2) z
            (ringSide (cellNumber near !o) t.rev)))
          fun near o => z.state (cellNumber near !o)) =
      _ ◁ eqToHom (congrArg T hz) ≫
        strandCovector cr (fun a b c n => vec k (T b) (T a ⊗ T c) n) (fun _ _ _ n => covec k _ _ n)
          y s v z := by
  subst hε hV hz
  obtain rfl : ρ = not := funext hρ
  obtain rfl : θ = θ₀ := Iso.ext (eq_of_heq hθ)
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine Eq.trans ?_ (asOutput_strand_eq_strandCovector (T := T) (k := k) cr hT s θ κ
    (fun A hA => ?_) hκ' y n hl hy v z)
  · rfl
  · have h₁ := inverseBraiding_dual hS hγ hA (hF s.1) θ
    rw [hκ A hA]
    have h₂ : hS.inverseBraiding hA (V s.2) = (cr s.1 (V s.2)).e A hA :=
      Iso.ext (hS.inverseBraiding_hom_eq hγ hA (V s.2))
    rw [h₂] at h₁
    exact h₁

end FurtherTheorems.GraphHQFT

end
