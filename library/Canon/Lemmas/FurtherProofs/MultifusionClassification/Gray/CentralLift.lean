/-
Central functors and strict functors that are faithful on 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Lifts of morphisms of linear Gray categories with central functors

Let `Ψ : Y ⟶ Z` be faithful on 2-morphisms.  If the strict functor of a morphism `X ⟶ Z` and its
isomorphisms lift to `Y`, then so does the morphism.

## Main definitions

* `Cells.liftHom`: the lift.

## Main results

* `Cells.exists_lift`: a morphism lifts to a given lift of its strict functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion MonoidalCategory

namespace FurtherProofs.Cells

variable {k : Type w} [Field k]

/-- 2-morphisms with equal ends have the same element if they have after a strict 2-functor that is
faithful on 2-morphisms. -/
theorem cell_of_mapFun {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    (hΦ : ∀ x y, (Φ.map x y).Faithful) {x y x' y' : B} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (hx : x = x') (hy : y = y') (hf : f ≍ f') (hg : g ≍ g')
    (h : mapFun Φ (cell θ) = mapFun Φ (cell θ')) : cell θ = cell θ' := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  have := hΦ x y
  exact congrArg cell ((Φ.map x y).map_injective (cell_injective h))

/-- Equal products with the element of an isomorphism have equal first factors. -/
theorem mul_cell_cancel {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g)
    {c c' : Cells B} (h : c * cell e.hom = c' * cell e.hom) : c = c' := by
  have h' := congrArg (· * cell e.inv) h
  simpa only [mul_assoc, ← cell_comp, e.hom_inv_id, cell_id, mul_one] using h'

/-- Two factors in the middle of a product of five are exchanged. -/
theorem mul_exchange {M : Type*} [Monoid M] {a b c d m b' c' : M} (h : c' * b' = b * c) :
    a * b * (c * d) * m = a * c' * (b' * d * m) := by
  simp only [mul_assoc]
  rw [← mul_assoc b, ← h, mul_assoc]

/-- Whiskering on the left by an endomorphism of a renamed object. -/
theorem left_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (f : a ⟶ a) :
    left ((LinearTwoCat.castEnd h).obj f) = left f := by
  subst h; rfl

/-- Whiskering on the right by an endomorphism of a renamed object. -/
theorem right_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (f : a ⟶ a) :
    right ((LinearTwoCat.castEnd h).obj f) = right f := by
  subst h; rfl

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {X Y Z : CentralCat.{w, u} k ι E} (Ψ : Y ⟶ Z)
  (hΨ : ∀ i j x y, ((Ψ.functor.fn i j).map x y).Faithful) {A : X ⟶ Z}
  {S : X.toGrayCat ⟶ Y.toGrayCat} (hS : S ≫ Ψ.functor = A.functor)
  (τ : ∀ i e, (S.endMap i).obj ((X.central.fn i).obj e) ≅ (Y.central.fn i).obj e)
  (hτ : ∀ i e, mapFun (Ψ.functor.fn i i) (cell (τ i e).hom) * cell (compatIso Ψ i e).hom =
    cell (compatIso A i e).hom)

/-- The lift of a morphism. -/
def liftHom : X ⟶ Y :=
  centralHom S τ
    (fun i e e' a => by
      obtain ⟨Φ, c⟩ := A
      obtain rfl := hS
      have h := compatIso_natural (Y := Z) ⟨S ≫ Ψ.functor, c⟩ i a
      rw [← hτ, ← hτ, mul_assoc _ _ (cell ((Z.central.fn i).map a)), ← compatIso_natural,
        ← mul_assoc, ← mul_assoc] at h
      rw [← cell_endMap, ← cell_comp, ← cell_comp]
      refine cell_of_mapFun (Ψ.functor.fn i i) (hΨ i i) rfl rfl HEq.rfl HEq.rfl ?_
      rw [cell_comp, cell_comp, cell_endMap, map_mul, map_mul]
      exact mul_cell_cancel (compatIso Ψ i e') h)
    (fun i => by
      obtain ⟨Φ, c⟩ := A
      obtain rfl := hS
      have h := compatIso_unit (Y := Z) ⟨S ≫ Ψ.functor, c⟩ i
      rw [← hτ, ← compatIso_unit Ψ, ← mul_assoc] at h
      rw [← cell_endMap, ← cell_comp]
      refine cell_of_mapFun (Ψ.functor.fn i i) (hΨ i i) rfl rfl (heq_of_eq (S.endMap_id i))
        HEq.rfl ?_
      rw [cell_comp, cell_endMap, map_mul]
      exact mul_cell_cancel (compatIso Ψ i (𝟙_ E)) h)
    (fun i e e' => by
      obtain ⟨Φ, c⟩ := A
      obtain rfl := hS
      have h := compatIso_mul (Y := Z) ⟨S ≫ Ψ.functor, c⟩ i e e'
      have h' := exchange (compatIso Ψ i e).hom ((Ψ.functor.endMap i).map (τ i e').hom)
      rw [cell_endMap] at h'
      rw [← cell_endMap, right_cell, left_cell, ← cell_comp, ← cell_comp, ← cell_comp]
      refine cell_of_mapFun (Ψ.functor.fn i i) (hΨ i i) rfl rfl (heq_of_eq (S.endMap_comp i _ _))
        HEq.rfl ?_
      rw [cell_comp, cell_comp, cell_comp, cell_endMap, map_mul, map_mul, map_mul, ← right_cell,
        ← left_cell, mapFun_right, mapFun_left]
      refine mul_cell_cancel (compatIso Ψ i (e ⊗ e')) ?_
      have hA : right (((S ≫ Ψ.functor).endMap i).obj ((X.central.fn i).obj e')) =
          right ((Ψ.functor.endMap i).obj ((S.endMap i).obj ((X.central.fn i).obj e'))) :=
        congrArg right (CategoryTheory.Functor.congr_obj (S.endMap_comp_eq Ψ.functor i) _)
      rw [mul_assoc, hτ]
      refine h.trans ?_
      rw [mul_assoc _ _ (cell (compatIso Ψ i (e ⊗ e')).hom), compatIso_mul Ψ, ← hτ, ← hτ, map_mul,
        map_mul, hA, ← mapFun_cell, ← mapFun_cell, ← left_castEnd (Ψ.functor.obj_unit i),
        ← right_castEnd (Ψ.functor.obj_unit i)]
      exact mul_exchange h')
    (fun e i j x => by
      obtain ⟨Φ, c⟩ := A
      obtain rfl := hS
      have h := compatIso_half (Y := Z) ⟨S ≫ Ψ.functor, c⟩ e x
      rw [← hτ, ← hτ, map_mul, map_mul] at h
      have h' := compatIso_half Ψ e (S.obj i j x)
      have e₁ : mapFun (S.fn i j) (cell (X.central.halfBraiding e x).hom) *
            tensorLeft Y.toGrayCat (S.obj i j x) (cell (τ j e).hom) =
          cell (((S.fn i j).map x x).map (X.central.halfBraiding e x).hom ≫
              eqToHom (CategoryTheory.Functor.congr_obj (S.actLeft_comp_fn x) _) ≫
              (Y.toGrayCat.actLeft (S.obj i j x)).map (τ j e).hom) := by
        rw [cell_comp, cell_comp, cell_eqToHom, one_mul, cell_actLeft, mapFun_cell]
      rw [← cell_actRight, ← cell_comp]
      refine e₁.trans (cell_of_mapFun (Ψ.functor.fn i j) (hΨ i j) rfl rfl
        (heq_of_eq (CategoryTheory.Functor.congr_obj (S.actRight_comp_fn x) _)) HEq.rfl ?_)
      rw [← e₁, cell_comp, cell_actRight, map_mul, map_mul, mapFun_tensorLeft, mapFun_tensorRight]
      refine mul_cell_cancel
        ((Z.toGrayCat.actLeft (Ψ.functor.obj i j (S.obj i j x))).mapIso (compatIso Ψ j e)) ?_
      rw [Functor.mapIso_hom, cell_actLeft, mul_assoc, mul_assoc, h']
      exact h.trans (mul_assoc _ _ _))

/-- Morphisms lift along morphisms that are equivalences on the categories of 1-morphisms if their
strict functors do. -/
theorem exists_lift (hΨ : ∀ i j x y, ((Ψ.functor.fn i j).map x y).IsEquivalence) (A : X ⟶ Z)
    (S : X.toGrayCat ⟶ Y.toGrayCat) (hS : S ≫ Ψ.functor = A.functor) :
    ∃ Θ : X ⟶ Y, Θ.functor = S ∧ Θ ≫ Ψ = A := by
  have hE (i : ι) : (Ψ.functor.endMap i).IsEquivalence := by
    have := hΨ i i (Y.toGrayCat.unit i) (Y.toGrayCat.unit i)
    have (a b : Z.toGrayCat.hom i i) (h : a = b) : (LinearTwoCat.castEnd h).IsEquivalence := by
      subst h; exact inferInstanceAs (𝟭 _).IsEquivalence
    have := this _ _ (Ψ.functor.obj_unit i)
    exact inferInstanceAs (_ ⋙ LinearTwoCat.castEnd _).IsEquivalence
  have e (i : ι) (z : X.toGrayCat.EndUnit i) :
      (Ψ.functor.endMap i).obj ((S.endMap i).obj z) = (A.functor.endMap i).obj z := by
    rw [← hS]
    exact (CategoryTheory.Functor.congr_obj (S.endMap_comp_eq Ψ.functor i) z).symm
  let τ (i : ι) (z : E) : (S.endMap i).obj ((X.central.fn i).obj z) ≅ (Y.central.fn i).obj z :=
    (Ψ.functor.endMap i).preimageIso (eqToIso (e i _) ≪≫ compatIso A i z ≪≫ (compatIso Ψ i z).symm)
  have hτ (i : ι) (z : E) : mapFun (Ψ.functor.fn i i) (cell (τ i z).hom) *
      cell (compatIso Ψ i z).hom = cell (compatIso A i z).hom := by
    rw [← cell_endMap, Functor.preimageIso_hom, Functor.map_preimage, ← cell_comp]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (cell_comp _ _).trans ((congrArg (· * _) (cell_eqToHom (e i _))).trans (one_mul _))
  refine ⟨liftHom Ψ (fun i j x y => have := hΨ i j x y; inferInstance) hS τ hτ, rfl,
    centralHom_ext hS fun i z => ?_⟩
  rw [cell_compatIso_comp]
  exact hτ i z

end FurtherProofs.Cells
