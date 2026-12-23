/-
Complexes that are compared on the morphisms from a family of objects.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Complexes compared on the morphisms from a family of objects

Let `P k` be objects of a preadditive category with no morphisms between different ones, and with
the multiples of the identity as endomorphisms, such that every identity is a sum of morphisms that
factor through them. Then morphisms `X ⟶ Y` are the families of maps of groups from `P k ⟶ X` to
`P k ⟶ Y`, and complexes are homotopy equivalent as soon as the complexes of these groups are.

* `FurtherTheory.DetectingObjects.homsFrom`: the groups of morphisms from the objects `P k`.
* `FurtherTheory.DetectingObjects.nonempty_homotopyEquiv`: homotopy equivalent complexes.
-/

open CategoryTheory Opposite

noncomputable section

namespace FurtherTheory.DetectingObjects

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {κ : Type w} (P : κ → C)

/-- The groups of morphisms from the objects `P k`. -/
def homsFrom : C ⥤ Discrete κ ⥤ AddCommGrpCat.{v} :=
  (Discrete.functor fun k => preadditiveCoyoneda.obj (op (P k))).flip

instance : (homsFrom P).Additive where
  map_add {X Y f g} := by
    ext ⟨k⟩ h
    exact Preadditive.comp_add _ _ _ h f g

variable {P}

/-- Every identity is a sum of morphisms that factor through the objects `P k`. -/
def Resolves (P : κ → C) : Prop :=
  ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (k : ι → κ) (a : ∀ i, X ⟶ P (k i)) (b : ∀ i, P (k i) ⟶ X),
    ∑ i, a i ≫ b i = 𝟙 X

/-- Morphisms are determined by the maps of groups. -/
theorem faithful_homsFrom (hP : Resolves P) : (homsFrom P).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨ι, _, k, a, b, hab⟩ := hP X
    have hb : ∀ i, b i ≫ f = b i ≫ g := fun i =>
      ConcreteCategory.congr_hom (NatTrans.congr_app h ⟨k i⟩) (b i)
    rw [← Category.id_comp f, ← Category.id_comp g, ← hab, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, hb]

/-- Every family of maps of groups comes from a morphism. -/
theorem full_homsFrom (hP : Resolves P) (h₀ : ∀ i j, i ≠ j → ∀ f : P i ⟶ P j, f = 0)
    (h₁ : ∀ i (f : P i ⟶ P i), ∃ n : ℤ, f = n • 𝟙 _) : (homsFrom P).Full where
  map_surjective {X Y} φ := by
    obtain ⟨ι, _, k, a, b, hab⟩ := hP X
    let ψ (j : κ) : (P j ⟶ X) →+ (P j ⟶ Y) := (φ.app ⟨j⟩).hom
    have hψ : ∀ i j (g : P j ⟶ P i) (x : P i ⟶ X), g ≫ ψ i x = ψ j (g ≫ x) := fun i j g x => by
      by_cases hij : j = i
      · subst hij
        obtain ⟨n, rfl⟩ := h₁ _ g
        simp
      · simp [h₀ _ _ hij g]
    have key : ∀ j (g : P j ⟶ X), g ≫ ∑ i, a i ≫ ψ _ (b i) = ψ j g := fun j g => by
      rw [Preadditive.comp_sum]
      conv_rhs => rw [← Category.comp_id g, ← hab, Preadditive.comp_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, hψ, Category.assoc]
    refine ⟨∑ i, a i ≫ ψ _ (b i), ?_⟩
    ext ⟨j⟩ g
    exact key j g

variable {ι : Type*} {c : ComplexShape ι}

section Pointwise

variable {D : Type*} [Category D] [Preadditive D] {K L : HomologicalComplex (Discrete κ ⥤ D) c}

/-- The complex of values at an index. -/
abbrev valuesAt (K : HomologicalComplex (Discrete κ ⥤ D) c) (k : κ) : HomologicalComplex D c :=
  (((evaluation (Discrete κ) D).obj ⟨k⟩).mapHomologicalComplex c).obj K

/-- A map of complexes from maps of the complexes of values. -/
def ofValues (f : ∀ k, valuesAt K k ⟶ valuesAt L k) : K ⟶ L where
  f i := Discrete.natTrans fun k => (f k.as).f i
  comm' i j _ := by
    ext ⟨k⟩
    exact (f k).comm i j

/-- Maps of complexes are homotopic if they are so on the complexes of values. -/
def homotopyOfValues {f g : K ⟶ L} (h : ∀ k, Homotopy
    ((((evaluation (Discrete κ) D).obj ⟨k⟩).mapHomologicalComplex c).map f)
    ((((evaluation (Discrete κ) D).obj ⟨k⟩).mapHomologicalComplex c).map g)) : Homotopy f g where
  hom i j := Discrete.natTrans fun k => (h k.as).hom i j
  zero i j hij := by
    ext ⟨k⟩
    exact (h k).zero i j hij
  comm i := by
    ext ⟨k⟩
    exact (h k).comm i

/-- Complexes are homotopy equivalent if their complexes of values are. -/
def equivOfValues (e : ∀ k, HomotopyEquiv (valuesAt K k) (valuesAt L k)) : HomotopyEquiv K L where
  hom := ofValues fun k => (e k).hom
  inv := ofValues fun k => (e k).inv
  homotopyHomInvId := homotopyOfValues fun k => (e k).homotopyHomInvId
  homotopyInvHomId := homotopyOfValues fun k => (e k).homotopyInvHomId

end Pointwise

/-- **Complexes are homotopy equivalent** as soon as the complexes of groups of morphisms from the
objects `P k` are. -/
theorem nonempty_homotopyEquiv (hP : Resolves P) (h₀ : ∀ i j, i ≠ j → ∀ f : P i ⟶ P j, f = 0)
    (h₁ : ∀ i (f : P i ⟶ P i), ∃ n : ℤ, f = n • 𝟙 _) {K L : HomologicalComplex C c}
    (e : ∀ k, Nonempty (HomotopyEquiv
      (((preadditiveCoyoneda.obj (op (P k))).mapHomologicalComplex c).obj K)
      (((preadditiveCoyoneda.obj (op (P k))).mapHomologicalComplex c).obj L))) :
    Nonempty (HomotopyEquiv K L) := by
  have := faithful_homsFrom hP
  have := full_homsFrom hP h₀ h₁
  let e : HomotopyEquiv (((homsFrom P).mapHomologicalComplex c).obj K)
      (((homsFrom P).mapHomologicalComplex c).obj L) := equivOfValues fun k => (e k).some
  exact ⟨{
    hom := ((homsFrom P).mapHomologicalComplex c).preimage e.hom
    inv := ((homsFrom P).mapHomologicalComplex c).preimage e.inv
    homotopyHomInvId := (homsFrom P).preimageHomotopy
      ((Homotopy.ofEq (by simp)).trans (e.homotopyHomInvId.trans (.ofEq (by simp))))
    homotopyInvHomId := (homsFrom P).preimageHomotopy
      ((Homotopy.ofEq (by simp)).trans (e.homotopyInvHomId.trans (.ofEq (by simp)))) }⟩

end FurtherTheory.DetectingObjects

end
