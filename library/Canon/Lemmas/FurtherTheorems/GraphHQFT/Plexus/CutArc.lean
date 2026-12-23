/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.CouponStates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusPresentation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.StrandIso

/-!
# Arcs between two coupons without other arcs

In the torus two coupons are joined by an arc. If the arc has the colour `V` and the coupons have
the colours `v : 𝟙 ⟶ V` and `w : V ⟶ 𝟙`, then the scalar of a colouring of the faces is the number
`v ≫ w` times the scalar of the arc with the colour `𝟙`.

## Main definitions

* `FurtherTheory.GraphHQFT.TorusPlexus.ends`: the colours `v` and `w` of the coupons.

## Main results

* `FurtherTheory.GraphHQFT.finsum_vec_mul_covec`: morphisms slide along an arc through its middle.
* `FurtherTheory.GraphHQFT.TorusPlexus.scalar_ends`: the scalar of a colouring of the faces.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal
open StateSum (sphericalTrace)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-! ### The states of rims -/

section States

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- **Morphisms slide along an arc** through its middle. -/
theorem finsum_vec_mul_covec (hC : IsNonDegenerate C) {L Y Y' : C} (Φ : (L ⟶ Y') →ₗ[k] k)
    (Ψ : (Y' ⟶ L) →ₗ[k] k) {p : Y ⟶ Y'} {q : Y' ⟶ Y} {a : k} (h : q ≫ p = a • 𝟙 Y') :
    ∑ᶠ n, Φ (vec k L Y n ≫ p) * Ψ (q ≫ covec k L Y n) =
      a * ∑ᶠ n, Φ (vec k L Y' n) * Ψ (covec k L Y' n) := by
  have key : ∀ {Z : C} (u : ℕ → k), (∀ n, Module.finrank k (L ⟶ Z) ≤ n → u n = 0) →
      ∑ᶠ n, u n = ∑ n : Fin (Module.finrank k (L ⟶ Z)), u n := fun u hu => by
    rw [← Finset.sum_range]
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    rw [Finset.coe_range, mem_Iio]
    exact not_le.1 fun h => hn (hu n h)
  rw [key (Z := Y) _ fun n hn => by rw [vec_eq_zero hn, Limits.zero_comp, map_zero, zero_mul],
    key (Z := Y') _ fun n hn => by rw [vec_eq_zero hn, map_zero, zero_mul], Finset.mul_sum]
  have h₁ : ∀ f : L ⟶ Y', Φ f = ∑ i : Fin (Module.finrank k (L ⟶ Y')),
      sphericalTrace k L (f ≫ covec k L Y' i) * Φ (vec k L Y' i) := fun f => by
    conv_lhs => rw [← sum_trace_covec (k := k) hC f]
    simp
  simp only [fun n : Fin (Module.finrank k (L ⟶ Y)) => h₁ (vec k L Y n ≫ p), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ : ∑ n : Fin (Module.finrank k (L ⟶ Y)),
      sphericalTrace k L (vec k L Y n ≫ p ≫ covec k L Y' i) * Ψ (q ≫ covec k L Y n) =
        a * Ψ (covec k L Y' i) := by
    have h₃ := congrArg (fun g => Ψ (q ≫ g)) (sum_trace_vec (k := k) hC (p ≫ covec k L Y' i))
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul] at h₃
    rw [h₃, ← Category.assoc, h, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul]
  rw [mul_left_comm, ← h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Category.assoc]
  ring

end States

/-! ### Coupons with one arc -/

section Coupon

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- **A coupon with one input and no outputs.** -/
theorem exists_couponWeight_input (i : Fin 2 → C) (j : Fin 1 → C) :
    ∃ Φ : (i 0 ⟶ F.obj (𝟙_ D) ⊗ i 1) →ₗ[k] k, ∀ (A : Fin 1 → D) (B : Fin 0 → D) (w : A 0 ⟶ 𝟙_ D)
      (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
      (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc),
        couponWeight k F (A := A) (B := B) ((ρ_ (A 0)).hom ≫ w) i j x y =
          Φ (x 0 ≫ F.map w ▷ _) := by
  by_cases h : j 0 = i 0 ∧ i 1 = j 0
  · refine ⟨(sphericalTrace k (i 0)).comp (Linear.rightComp k (i 0)
      (_ ◁ eqToHom h.2 ≫ (η F ▷ _ ≫ (λ_ _).hom) ≫ eqToHom h.1)), fun A B w x y => ?_⟩
    refine (dif_pos h).trans (congrArg (sphericalTrace k (i 0)) ?_)
    change (x 0 ≫ F.obj (A 0) ◁ ((λ_ (i 1)).inv ≫ ε F ▷ i 1) ≫ (α_ _ _ _).inv ≫ μ F _ _ ▷ i 1) ≫
      F.map ((ρ_ (A 0)).hom ≫ w) ▷ i 1 ≫ _ ◁ eqToHom h.2 ≫ (η F ▷ _ ≫ (λ_ _).hom) ≫ eqToHom h.1 =
        (x 0 ≫ F.map w ▷ i 1) ≫ _ ◁ eqToHom h.2 ≫ (η F ▷ _ ≫ (λ_ _).hom) ≫ eqToHom h.1
    have hr : F.obj (A 0) ◁ ((λ_ (i 1)).inv ≫ ε F ▷ i 1) ≫ (α_ _ _ _).inv ≫ μ F _ _ ▷ i 1 =
        F.map (ρ_ (A 0)).inv ▷ i 1 := by
      rw [← right_unitality_inv F (A 0)]
      monoidal
    rw [hr, F.map_comp, comp_whiskerRight]
    simp only [Category.assoc, ← comp_whiskerRight_assoc, ← F.map_comp, Iso.inv_hom_id_assoc]
  · exact ⟨0, fun A B w x y => dif_neg h⟩

/-- **A coupon with one output and no inputs.** -/
theorem exists_couponWeight_output (i : Fin 1 → C) (j : Fin 2 → C) :
    ∃ Φ : (F.obj (𝟙_ D) ⊗ j 1 ⟶ j 0) →ₗ[k] k, ∀ (A : Fin 0 → D) (B : Fin 1 → D) (v : 𝟙_ D ⟶ B 0)
      (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
      (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc),
        couponWeight k F (A := A) (B := B) (v ≫ (ρ_ (B 0)).inv) i j x y =
          Φ (F.map v ▷ _ ≫ y 0) := by
  by_cases h : j 0 = i 0 ∧ i 0 = j 1
  · refine ⟨(sphericalTrace k (i 0)).comp ((Linear.leftComp k (i 0)
      (((λ_ (i 0)).inv ≫ ε F ▷ i 0) ≫ _ ◁ eqToHom h.2)).comp (Linear.rightComp k _ (eqToHom h.1))),
        fun A B v x y => ?_⟩
    refine (dif_pos h).trans (congrArg (sphericalTrace k (i 0)) ?_)
    change ((λ_ (i 0)).inv ≫ ε F ▷ i 0) ≫ F.map (v ≫ (ρ_ (B 0)).inv) ▷ i 0 ≫ _ ◁ eqToHom h.2 ≫
      (δ F _ _ ▷ j 1 ≫ (α_ _ _ _).hom ≫ F.obj (B 0) ◁ (η F ▷ j 1 ≫ (λ_ (j 1)).hom) ≫ y 0) ≫
        eqToHom h.1 = (((λ_ (i 0)).inv ≫ ε F ▷ i 0) ≫ _ ◁ eqToHom h.2) ≫
          (F.map v ▷ j 1 ≫ y 0) ≫ eqToHom h.1
    have hr : δ F (B 0) (𝟙_ D) ▷ j 1 ≫ (α_ _ _ _).hom ≫
        F.obj (B 0) ◁ (η F ▷ j 1 ≫ (λ_ (j 1)).hom) = F.map (ρ_ (B 0)).hom ▷ j 1 := by
      rw [← right_unitality_hom F (B 0)]
      monoidal
    have hr' := congrArg (· ≫ y 0) hr
    simp only [Category.assoc] at hr' ⊢
    rw [reassoc_of% hr', ← whisker_exchange_assoc, F.map_comp, comp_whiskerRight_assoc]
    simp [← comp_whiskerRight_assoc, ← F.map_comp]
  · exact ⟨0, fun A B v x y => dif_neg h⟩

end Coupon

/-! ### Duals -/

section Mate

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]

/-- The dual of a morphism. -/
def mate {U V : D} (f : U ⟶ V) : signed false V ⟶ signed false U :=
  (fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D))

theorem mate_id (V : D) : mate (𝟙 V) = 𝟙 _ :=
  rightAdjointMate_id

/-- The morphisms `v` and `w` on a strand with the colour `V` or its dual. -/
def toUnit {V : D} (v : 𝟙_ D ⟶ V) (w : V ⟶ 𝟙_ D) : ∀ e : Bool, signed e V ⟶ signed e (𝟙_ D)
  | true => w
  | false => mate v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [PivotalCategoryB D] (F : D ⥤ C)
  [F.Monoidal] {U V : D} (f : U ⟶ V) {i j : C}

/-- A morphism before a strand that is turned to an output. -/
theorem comp_asOutput (x : i ⟶ F.obj (signed false V) ⊗ j) : F.map f ▷ i ≫ asOutput F V false x =
    asOutput F U false (x ≫ F.map (mate f) ▷ j) := by
  have h : (f ⊗ₘ 𝟙 (signed false V)) ≫ cap V false = (𝟙 U ⊗ₘ mate f) ≫ cap U false := by
    rw [tensorHom_id, id_tensorHom]
    exact mate_comp_leftEvaluation f
  have h₁ := bend_comp F f (𝟙 (signed false V)) (c := cap V false) rfl x
  have h₂ := bend_comp F (𝟙 U) (mate f) (c := cap U false) h.symm x
  rw [F.map_id, id_whiskerRight, Category.comp_id] at h₁
  rw [F.map_id, id_whiskerRight, Category.id_comp] at h₂
  exact h₁.trans h₂.symm

end Mate

theorem isLinearMap_turnBack (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
    [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] (V : D) {i j : C} :
    IsLinearMap k (turnBack F V : (F.obj V ⊗ i ⟶ j) → (i ⟶ F.obj (Vᘁ : D) ⊗ j)) where
  map_add y y' := by simp [turnBack]
  map_smul a y := by simp [turnBack]

namespace TorusPlexus

open PlexusPresentation (strandVec strandVec_comp middleFace middleFace_eq stripWeight
  stripWeight_eq_trace exists_strandVec_eq)

/-- The colours of the coupons: a strand with the colour `V` starts with `v` and ends with `w`. -/
def ends {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] {V : D}
    {X : Type v'} [TopologicalSpace X] {x : X} {f : C(TorusCobordism.Torus, X)}
    {hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x} (v : 𝟙_ D ⟶ V) (w : V ⟶ 𝟙_ D) :
    ∀ d : Fin (gGraph f hf).graph.coupons,
      tensorObj (fun i => signed ((((gGraph f hf).graph.legs d false).get i).2 != false) V) ⟶
        tensorObj fun i => signed ((((gGraph f hf).graph.legs d true).get i).2 != true) V
  | (0 : Fin 2) => v ≫ (ρ_ V).inv
  | (1 : Fin 2) => (ρ_ V).hom ≫ w

section Value

variable {X : Type v'} [TopologicalSpace X] {x : X} {f : C(TorusCobordism.Torus, X)}
  {hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x} {Q : PlexusPresentation (gGraph f hf)}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal] [RightRigidCategory D] [PivotalCategoryB D]

/-- The sum over the states of the rims at the coupons. -/
theorem exists_finsum_eq (hC : IsNonDegenerate C) (c : Q.Face → C) :
    ∃ Φ : ∀ a, (c (Q.beside (leg x a) true) ⟶ F.obj (signed ((leg x a).tip.2 != false) (𝟙_ D)) ⊗
        c (Q.beside (leg x a) false)) →ₗ[k] k,
      ∀ (V : D) (v : 𝟙_ D ⟶ V) (w : V ⟶ 𝟙_ D)
        (z : ∀ l, c (Q.beside l true) ⟶ F.obj (signed (l.tip.2 != false) V) ⊗
          c (Q.beside l false)),
        ∑ᶠ o : (gGraph f hf).graph.Leg → ℕ,
          (∏ l, sphericalTrace k _ (z l ≫ covec k _ _ (o l))) *
            ∏ d, couponWeight k F (ends (f := f) (hf := hf) v w d)
              (PlexusPresentation.around c d false) (PlexusPresentation.around c d true)
                (fun i => vec k _ _ (o ⟨d, false, i⟩))
                  (fun i => asOutput F _ _ (vec k _ _ (o ⟨d, true, i⟩))) =
          ∏ a, Φ a (z (leg x a) ≫ F.map (toUnit v w _) ▷ _) := by
  let A := PlexusPresentation.around c
  obtain ⟨Φ, hΦ⟩ := exists_couponWeight_output k F (A (0 : Fin 2) false) (A (0 : Fin 2) true)
  obtain ⟨Ψ, hΨ⟩ := exists_couponWeight_input k F (A (1 : Fin 2) false) (A (1 : Fin 2) true)
  let asOut (j i : C) : (i ⟶ F.obj (signed false (𝟙_ D)) ⊗ j) →ₗ[k] (F.obj (𝟙_ D) ⊗ i ⟶ j) :=
    (Linear.rightComp k _ ((α_ _ _ _).inv ≫ (μ F (𝟙_ D) (signed false (𝟙_ D)) ≫
      F.map (cap (𝟙_ D) false) ≫ η F) ▷ _ ≫ (λ_ _).hom)).comp
        ((tensorLeft (F.obj (𝟙_ D))).mapLinearMap k)
  refine ⟨fun | (0 : Fin 2) => Φ.comp (asOut _ _) | (1 : Fin 2) => Ψ, fun V v w z => ?_⟩
  let X₀ : ∀ (d : Fin (gGraph f hf).graph.coupons)
      (l : Fin ((gGraph f hf).graph.legs d false).length), A d false l.castSucc ⟶
        F.obj (signed ((((gGraph f hf).graph.legs d false).get l).2 != false) V) ⊗
          A d false l.succ := fun
    | (0 : Fin 2), l => l.elim0
    | (1 : Fin 2), (0 : Fin 1) => z (leg x 1)
  let Y₀ : ∀ (d : Fin (gGraph f hf).graph.coupons)
      (l : Fin ((gGraph f hf).graph.legs d true).length), A d true l.succ ⟶
        F.obj (signed ((((gGraph f hf).graph.legs d true).get l).2 != false) V) ⊗
          A d true l.castSucc := fun
    | (0 : Fin 2), (0 : Fin 1) => z (leg x 0)
    | (1 : Fin 2), l => l.elim0
  refine (finsum_prod_couponWeight F hC (fun _ => V) (ends (f := f) (hf := hf) v w) A X₀ Y₀
    (w := fun l n => sphericalTrace k _ (z l ≫ covec k _ _ n)) ?_ ?_).trans ?_
  · exact fun
      | (0 : Fin 2), l, _ => l.elim0
      | (1 : Fin 2), (0 : Fin 1), _ => rfl
  · exact fun
      | (0 : Fin 2), (0 : Fin 1), _ => rfl
      | (1 : Fin 2), l, _ => l.elim0
  let E (d : Fin (gGraph f hf).graph.coupons) (top : Bool)
      (i : Fin ((gGraph f hf).graph.legs d top).length) :=
    signed ((((gGraph f hf).graph.legs d top).get i).2 != top) V
  refine (Fin.prod_univ_two _).trans ((congrArg₂ (· * ·) ?_ ?_).trans (Fin.prod_univ_two _).symm)
  · exact (hΦ (E (0 : Fin 2) false) (E (0 : Fin 2) true) v (X₀ (0 : Fin 2)) fun l =>
      asOutput F V _ (Y₀ (0 : Fin 2) l)).trans (congrArg Φ (comp_asOutput F v
        (i := c (Q.beside (leg x 0) true)) (j := c (Q.beside (leg x 0) false)) (z (leg x 0))))
  · exact hΨ (E (1 : Fin 2) false) (E (1 : Fin 2) true) w (X₀ (1 : Fin 2)) fun l =>
      asOutput F V _ (Y₀ (1 : Fin 2) l)

end Value

section Scalar

variable {X : Type v'} [TopologicalSpace X] {x : X} {f : C(TorusCobordism.Torus, X)}
  {hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x} {Q : PlexusPresentation (gGraph f hf)}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S) (hQ : ∀ l, Q.number l = 2)
  (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
  {g : (gGraph f hf).graph.Leg → G}
  {ψ₁ : ∀ l, signed (l.tip.2 != false) (𝟙_ γ.GCentre) ⟶
    (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (𝟙_ γ.GCentre))}

include hQ hK in
open scoped Classical in
/-- The sum over the states of the rims of the arc. -/
theorem exists_finsum_eq_finsum (hC : IsNonDegenerate C) (c : Q.Face → C) (s : Q.Side → ℕ) :
    ∃ (L R : C) (Ω : (L ⟶ (𝟙_ γ.GCentre).1 ⊗ R) →ₗ[k] k) (Ξ : ((𝟙_ γ.GCentre).1 ⊗ R ⟶ L) →ₗ[k] k),
      ∀ (V : γ.GCentre) (v : 𝟙_ γ.GCentre ⟶ V) (w : V ⟶ 𝟙_ γ.GCentre)
        (ψ : ∀ l, signed (l.tip.2 != false) V ⟶
          (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) V))
        (_ : ∀ l, toUnit v w _ ≫ ψ₁ l = ψ l ≫ (S.action.F (g l)⁻¹).map (toUnit v w _)),
        ∑ᶠ (m : Fin (gGraph f hf).graph.arcs → ℕ) (o : (gGraph f hf).graph.Leg → ℕ),
          (∏ l, stripWeight c hS (U := fun _ => V) (V := fun _ => V) g ψ s m o l) *
            ∏ d, couponWeight k (Grading.GCentre.forget γ) (ends (f := f) (hf := hf) v w d)
              (PlexusPresentation.around c d false) (PlexusPresentation.around c d true)
                (fun i => vec k _ _ (o ⟨d, false, i⟩))
                  (fun i => asOutput _ _ _ (vec k _ _ (o ⟨d, true, i⟩))) =
          ∑ᶠ n, Ω (vec k L (V.1 ⊗ R) n ≫ w.f ▷ R) * Ξ (v.f ▷ R ≫ covec k L (V.1 ⊗ R) n) := by
  let F := Grading.GCentre.forget γ
  obtain ⟨Φ, hΦ⟩ := exists_finsum_eq (k := k) F hC c
  let κ (V : γ.GCentre) (ψ : ∀ l, signed (l.tip.2 != false) V ⟶
      (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) V)) (l : (gGraph f hf).graph.Leg)
      (A : C) : A ⊗ (signed (l.tip.2 != false) V).1 ⟶ (signed (l.tip.2 != false) V).1 ⊗ A :=
    if h : γ.component (g l) A then A ◁ (ψ l).f ≫ (hS.enhancedBraiding h _).inv else 0
  let L := c (middleFace hQ (leg x 1) true)
  let R := c (middleFace hQ (leg x 1) false)
  obtain ⟨Θ, hΘ⟩ := exists_strandVec_eq (k := k) hQ c s (κ (𝟙_ _) ψ₁ (leg x 1)) (leg x 1)
  have h₀ := exists_strandVec_eq (k := k) hQ c s (κ (𝟙_ _) ψ₁ (leg x 0)) (leg x 0)
  have hl : (leg x 0).tip.1 = (leg x 1).tip.1 := Subsingleton.elim (α := Fin 1) _ _
  have hne : leg x 0 ≠ leg x 1 := fun h => zero_ne_one (α := Fin 2) (congrArg Sigma.fst h)
  rw [middleFace_eq hQ hK hl hne true,
    middleFace_eq hQ hK hl hne false] at h₀
  obtain ⟨Θ₀, hΘ₀⟩ := h₀
  let turn : ((𝟙_ γ.GCentre).1 ⊗ R ⟶ L) →ₗ[k] (R ⟶ F.obj (signed false (𝟙_ γ.GCentre)) ⊗ L) :=
    (isLinearMap_turnBack k F (𝟙_ γ.GCentre)).mk'
  refine ⟨L, R, (Φ 1).comp Θ, (Φ 0).comp (Θ₀.comp turn), fun V v w ψ hψ => ?_⟩
  have hκ (l : (gGraph f hf).graph.Leg) (A : C) : κ V ψ l A ≫ (toUnit v w _).f ▷ A =
      A ◁ (toUnit v w _).f ≫ κ (𝟙_ _) ψ₁ l A := by
    by_cases h : γ.component (g l) A
    · let b := toUnit v w (l.tip.2 != false)
      have h₁ : (hS.enhancedBraiding h _).inv ≫ b.f ▷ A =
          A ◁ ((S.action.F (g l)⁻¹).map b).f ≫ (hS.enhancedBraiding h _).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hS.enhancedBraiding_naturality_left h b
      have h₂ : A ◁ b.f ≫ A ◁ (ψ₁ l).f = A ◁ (ψ l).f ≫ A ◁ ((S.action.F (g l)⁻¹).map b).f := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
        exact congrArg (fun m => A ◁ m.f) (hψ l)
      simp only [κ, dif_pos h]
      rw [Category.assoc, h₁, reassoc_of% h₂]
    · simp only [κ, dif_neg h, Limits.zero_comp, Limits.comp_zero]
  refine (finsum_congr fun m => ?_).trans (finsum_comp_equiv (Equiv.funUnique (Fin 1) ℕ))
  let y (l : (gGraph f hf).graph.Leg) (L R : C) := fromMiddle k F V (m l.tip.1) L R l.tip.2
  have h₁ (o : (gGraph f hf).graph.Leg → ℕ) (l) := stripWeight_eq_trace c s hS (U := fun _ => V)
    (V := fun _ => V) g ψ m o l
  have h₂ (l) := strandVec_comp (k := k) (c := c) (s := s) (y := y l) (hκ l) l
  simp only [h₁]
  refine (hΦ V v w fun l => strandVec k c s (y l) (κ V ψ l) l).trans ?_
  refine (Fin.prod_univ_two _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact congrArg (Φ 1) ((h₂ (leg x 1)).trans (hΘ _))
  · refine congrArg (Φ 0) ((h₂ (leg x 0)).trans ((hΘ₀ _).trans (congrArg Θ₀ ?_)))
    exact (turnBack_comp F v (covec k L (V.1 ⊗ R) (m (0 : Fin 1)))).symm

include hQ hK in
/-- **A strand that ends at two coupons**: the scalar of the morphisms `v` and `w` is the number
`v ≫ w` times the scalar of the strand with the colour `𝟙`. -/
theorem scalar_ends (hC : IsNonDegenerate C) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (c : Q.FaceColouring φ I) {V : γ.GCentre} {v : 𝟙_ γ.GCentre ⟶ V} {w : V ⟶ 𝟙_ γ.GCentre} {a : k}
    (h : v ≫ w = a • 𝟙 _) {ψ : ∀ l, signed (l.tip.2 != false) V ⟶
      (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) V)}
    (hψ : ∀ l, toUnit v w _ ≫ ψ₁ l = ψ l ≫ (S.action.F (g l)⁻¹).map (toUnit v w _)) :
    PlexusPresentation.scalar hS (U := fun _ => V) (V := fun _ => V) g ψ (ends v w) c =
      a * PlexusPresentation.scalar hS (U := fun _ => 𝟙_ _) (V := fun _ => 𝟙_ _) g ψ₁
        (ends (𝟙 _) (𝟙 _)) c := by
  have hid (e : Bool) : toUnit (𝟙 (𝟙_ γ.GCentre)) (𝟙 (𝟙_ γ.GCentre)) e = 𝟙 _ := by
    cases e
    exacts [mate_id _, rfl]
  rw [PlexusPresentation.scalar_eq, PlexusPresentation.scalar_eq, mul_finsum]
  refine finsum_congr fun s => ?_
  obtain ⟨L, R, Ω, Ξ, hΩ⟩ := exists_finsum_eq_finsum hS hQ hK (ψ₁ := ψ₁) hC c.1 s.1
  simp only [mul_assoc, ← mul_finsum]
  rw [hΩ V v w ψ hψ, hΩ (𝟙_ _) (𝟙 _) (𝟙 _) ψ₁ fun l => by
    rw [hid, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id], mul_left_comm]
  have hR : (𝟙 (𝟙_ γ.GCentre) : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre).f ▷ R = 𝟙 ((𝟙_ γ.GCentre).1 ⊗ R) :=
    id_whiskerRight _ _
  have hvw : v.f ▷ R ≫ w.f ▷ R = a • 𝟙 ((𝟙_ γ.GCentre).1 ⊗ R) := by
    rw [← comp_whiskerRight]
    exact (congrArg (fun m => m.f ▷ R) h).trans
      ((MonoidalLinear.smul_whiskerRight _ _ _).trans (congrArg (a • ·) hR))
  refine congrArg _ ((finsum_vec_mul_covec hC Ω Ξ hvw).trans ?_)
  simp only [hR, Category.comp_id, Category.id_comp]

end Scalar

end TorusPlexus

end FurtherTheory.GraphHQFT
