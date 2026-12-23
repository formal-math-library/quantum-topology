/-
Linear Gray monoids with semisimple base changes are locally semisimple.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.ActMul
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.CoverSemisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.HomObject
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.UniversalArrow
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.BaseChanges

/-!
# Base changes reflect local semisimplicity

The unit of a symmetric multifusion category is a summand of the sum of the algebras of functions of
finitely many super fibre functors.  So the base changes of a linear Gray monoid along them see all
2-morphisms: a 2-morphism has a generalised inverse if its images do, and a 1-morphism is a summand
of one of finitely many 1-morphisms.

* `FurtherProofs.MultifusionClassification.valueCounit`: the counit on the values of the action.
* `FurtherProofs.MultifusionClassification.eq_zero_of_map_eq_zero`: a 2-morphism is zero if its
  images are.
* `FurtherProofs.MultifusionClassification.HasBaseChanges.isFiniteSemisimple_of_cover`: linear
  Gray monoids with base changes are locally finite semisimple.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {X : CentralCat.{u, u} k (Fin 1) E}

section

variable {t : SuperFiberFunctor k E} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- A composite of morphisms with an isomorphism and its inverse. -/
private theorem comp_comp_inv_of_eq {C : Type*} [Category* C] {a b c d b' f g : C} {p : a ⟶ b}
    {q : b ⟶ c} {u : c ⟶ d} {u' : b ⟶ b'} {n : b' ⟶ d} (h₁ : q ≫ u = u' ≫ n) {z : a ⟶ f}
    {w : f ⟶ b'} (h₂ : p ≫ u' = z ≫ w) {U : f ≅ g} {m : g ⟶ b'} (h₃ : w = U.hom ≫ m) {e : d ⟶ g}
    (h₄ : m ≫ n ≫ e = 𝟙 g) : (p ≫ q) ≫ u ≫ e ≫ U.inv = z := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, reassoc_of% h₄,
    U.hom_inv_id, Category.comp_id]

/-- A morphism from the value of an object to the unit acts as a 2-morphism to the identity. -/
def valueCounit (Φ : X ⟶ restricted t.functor Y) (y : X.toGrayCat.hom 0 0) {a : E}
    (e : t.functor.obj a ⟶ 𝟙_ (SuperVec k).1) :
    ((Φ.functor.fn 0 0).map y y).obj ((centralAct X y).obj a) ⟶ 𝟙 (Φ.functor.obj 0 0 y) :=
  (valueActIso Φ y a).hom ≫ (centralAct Y (Φ.functor.obj 0 0 y)).map e ≫
    (centralActUnit Y (Φ.functor.obj 0 0 y)).inv

/-- The counit of a morphism that splits on the value. -/
theorem map_comp_valueCounit (Φ : X ⟶ restricted t.functor Y) (y : X.toGrayCat.hom 0 0) {a : E}
    {e : t.functor.obj a ⟶ 𝟙_ (SuperVec k).1} {c : 𝟙_ E ⟶ a}
    (h : t.functor.map c ≫ e = η t.functor) :
    ((Φ.functor.fn 0 0).map y y).map ((centralActUnit X y).hom ≫ (centralAct X y).map c) ≫
      valueCounit Φ y e = eqToHom ((Φ.functor.fn 0 0).map_id y) := by
  let J := centralAct Y (Φ.functor.obj 0 0 y)
  have h₁ : ((Φ.functor.fn 0 0).map y y).map ((centralAct X y).map c) ≫ (valueActIso Φ y a).hom =
      (valueActIso Φ y (𝟙_ E)).hom ≫ J.map (t.functor.map c) := (centralActIso Φ y).hom.naturality c
  have h₄ : J.map (ε t.functor) ≫ J.map (t.functor.map c) ≫ J.map e = 𝟙 _ := by
    rw [← J.map_comp, ← J.map_comp, h, Functor.Monoidal.ε_η, J.map_id]
  exact (congrArg (· ≫ _) (((Φ.functor.fn 0 0).map y y).map_comp _ _)).trans
    (comp_comp_inv_of_eq h₁ (map_centralActUnit Φ y) (centralActUnit_restricted t.functor Y _) h₄)

/-- The map on 2-morphisms with coefficients in the unit. -/
theorem coefficientMap_comp_inv (Φ : X ⟶ restricted t.functor Y) {x y : X.toGrayCat.hom 0 0}
    {f g : x ⟶ y} {a : E} (e : t.functor.obj a ⟶ 𝟙_ (SuperVec k).1)
    (η : f ⟶ g ≫ (centralAct X y).obj a) :
    coefficientMap Φ e η ≫ Bicategory.whiskerLeft (((Φ.functor.fn 0 0).map x y).obj g)
        (centralActUnit Y (Φ.functor.obj 0 0 y)).inv =
      ((Φ.functor.fn 0 0).map x y).map η ≫ eqToHom ((Φ.functor.fn 0 0).map_comp _ _) ≫
        Bicategory.whiskerLeft (((Φ.functor.fn 0 0).map x y).obj g) (valueCounit Φ y e) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Bicategory.whiskerLeft _) (Category.assoc _ _ _))))))

/-- The map on 2-morphisms with coefficients takes zero to zero. -/
theorem coefficientMap_zero (Φ : X ⟶ restricted t.functor Y) {x y : X.toGrayCat.hom 0 0}
    (f g : x ⟶ y) {a : E} {s : (SuperVec k).1} (e : t.functor.obj a ⟶ s) :
    coefficientMap Φ e (0 : f ⟶ g ≫ (centralAct X y).obj a) = 0 := by
  have := ((Φ.functor.fn 0 0).linear x y).1
  exact (congrArg (· ≫ _) (Functor.map_zero _ _ _)).trans zero_comp

end

/-- A 2-morphism is zero if its multiples by summands of the identity are. -/
private theorem eq_zero_of_comp_whiskerLeft {B : LinearTwoCat.{u, u} k} {x y : B} {I : Type*}
    [Fintype I] {Q : I → (y ⟶ y)} {κ : ∀ i, 𝟙 y ⟶ Q i} {κ' : ∀ i, Q i ⟶ 𝟙 y}
    (hκ : ∑ i, κ i ≫ κ' i = 𝟙 (𝟙 y)) {f g : x ⟶ y} {θ : f ⟶ g}
    (h : ∀ i, θ ≫ (Bicategory.rightUnitor g).inv ≫ Bicategory.whiskerLeft g (κ i) = 0) : θ = 0 := by
  have a₃ : (Bicategory.precomp y g).Additive :=
    ⟨fun {_ _ _ _} => Bicategory.LocallyLinear.whiskerLeft_add (k := k) g _ _⟩
  have h₁ : ∑ i, Bicategory.whiskerLeft g (κ i ≫ κ' i) = 𝟙 (g ≫ 𝟙 y) := by
    refine ((Bicategory.precomp y g).map_sum _ _).symm.trans ?_
    rw [hκ]
    exact (Bicategory.precomp y g).map_id _
  have h₂ : θ ≫ (Bicategory.rightUnitor g).inv ≫
      ∑ i, Bicategory.whiskerLeft g (κ i ≫ κ' i) = 0 := by
    simp only [Preadditive.comp_sum, Bicategory.whiskerLeft_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h' := h i =≫ Bicategory.whiskerLeft g (κ' i)
    simpa using h'
  rw [h₁] at h₂
  exact (cancel_mono (Bicategory.rightUnitor g).inv).1
    (((congrArg (θ ≫ ·) (Category.comp_id _)).symm.trans h₂).trans zero_comp.symm)

/-- The identity of an object is a summand of the sum of the actions of objects that have the unit
as a summand of their sum. -/
theorem sum_centralAct_comp (X : CentralCat.{u, u} k (Fin 1) E) (y : X.toGrayCat.hom 0 0) {n : ℕ}
    {A : Fin n → E} {c : ∀ i, 𝟙_ E ⟶ A i} {r : ∀ i, A i ⟶ 𝟙_ E}
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E)) :
    ∑ i, ((centralActUnit X y).hom ≫ (centralAct X y).map (c i)) ≫
      (centralAct X y).map (r i) ≫ (centralActUnit X y).inv = 𝟙 (𝟙 y) := by
  let U := centralActUnit X y
  let J := centralAct X y
  have h₃ (i : Fin n) : (U.hom ≫ J.map (c i)) ≫ J.map (r i) ≫ U.inv =
      U.hom ≫ J.map (c i ≫ r i) ≫ U.inv := by
    simp only [Category.assoc, Functor.map_comp]
  rw [Finset.sum_congr rfl fun i _ => h₃ i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Functor.map_sum, hr, J.map_id]
  exact (congrArg (U.hom ≫ ·) (Category.id_comp _)).trans U.hom_inv_id

/-- The base changes along super fibre functors that see all of `E` see all 2-morphisms. -/
theorem eq_zero_of_map_eq_zero {n : ℕ} {t : Fin n → SuperFiberFunctor k E} {A : Fin n → E}
    {e : ∀ i, (t i).functor.obj (A i) ⟶ 𝟙_ (SuperVec k).1} {c : ∀ i, 𝟙_ E ⟶ A i}
    {r : ∀ i, A i ⟶ 𝟙_ E} (he : ∀ i, IsUniversalArrow (t i).functor (e i))
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E)) {Y : Fin n → CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
    {Φ : ∀ i, X ⟶ restricted (t i).functor (Y i)}
    (hΦ : ∀ i, IsBaseChange (t := (t i).functor) (Y := Y i) (Φ i))
    {x y : X.toGrayCat.hom 0 0} {f g : x ⟶ y} {θ : f ⟶ g}
    (h : ∀ i, (((Φ i).functor.fn 0 0).map x y).map θ = 0) : θ = 0 := by
  refine eq_zero_of_comp_whiskerLeft (sum_centralAct_comp X y hr) fun i => ?_
  refine ((hΦ i).bijective f g (e i) (he i)).injective
    (Eq.trans ?_ (coefficientMap_zero _ _ _ _).symm)
  exact (congrArg (· ≫ _) (((((Φ i).functor.fn 0 0).map x y).map_comp _ _).trans
    ((congrArg (· ≫ _) (h i)).trans zero_comp))).trans zero_comp

/-- A linear Gray monoid with base changes to multifusion 2-categories is locally finite semisimple
if finitely many super fibre functors see all of `E`. -/
theorem HasBaseChanges.isFiniteSemisimple_of_cover [IsAlgClosed k] [IsMultifusion k E]
    (h : HasBaseChanges X) (x y : X.toGrayCat.hom 0 0) {n : ℕ} {t : Fin n → SuperFiberFunctor k E}
    {A : Fin n → E}
    {e : ∀ i, (t i).functor.obj (A i) ⟶ 𝟙_ (SuperVec k).1} {c : ∀ i, 𝟙_ E ⟶ A i}
    {r : ∀ i, A i ⟶ 𝟙_ E} (he : ∀ i, IsUniversalArrow (t i).functor (e i))
    (hc : ∀ i, (t i).functor.map (c i) ≫ e i = η (t i).functor)
    (hr : ∑ i, c i ≫ r i = 𝟙 (𝟙_ E))
    (h₁ : HasFiniteBiproducts (x ⟶ y)) (h₂ : IsIdempotentComplete (x ⟶ y)) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have : ∀ a b : (SuperVec k).1, Module.Finite k (a ⟶ b) := IsLocallyFinite.finite_hom (k := k)
  choose Y Φ hΦ using fun i => h (t i)
  refine isFiniteSemisimple_of_counits (fun i => (Φ i).functor.fn 0 0)
    (fun i => (Y i).isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _)
    (κ := fun i => (centralActUnit X y).hom ≫ (centralAct X y).map (c i))
    (κ' := fun i => (centralAct X y).map (r i) ≫ (centralActUnit X y).inv)
    (sum_centralAct_comp X y hr)
    (fun i => map_comp_valueCounit (Φ i) y (hc i)) ?_ ?_
  · intro i f g
    let U := centralActUnit (Y i).toCentralCat ((Φ i).functor.obj 0 0 y)
    let V := Bicategory.whiskerLeftIso ((((Φ i).functor.fn 0 0).map x y).obj g) U.symm
    exact (funext (coefficientMap_comp_inv (Φ i) (e i)) : _ = _) ▸
      V.homToEquiv.bijective.comp ((hΦ i).bijective f g (e i) (he i))
  · intro i b
    obtain ⟨f, s, ⟨ρ⟩⟩ := (hΦ i).exists_retract b
    obtain ⟨a, ε, hε⟩ := exists_isUniversalArrow (k := k) (t i).functor s
    refine ⟨f ≫ (centralAct X y).obj a, fun g θ hθ => ?_⟩
    obtain ⟨η, hη⟩ := ((hΦ i).bijective g f ε hε).surjective (θ ≫ ρ.i)
    refine ⟨η, fun h₀ => hθ ?_⟩
    rw [h₀, coefficientMap_zero] at hη
    rw [← Category.comp_id θ, ← ρ.retract, ← reassoc_of% hη, zero_comp]

end FurtherProofs.MultifusionClassification
