import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Module categories over all complex vector spaces

A vector space isomorphic to two copies of itself acts by zero on a category with
finite-dimensional spaces of morphisms, so every finite semisimple module category over the
category of all complex vector spaces consists of zero objects. Their 2-category is contractible,
and a contractible bicategory is monoidal in such a way that every pseudofunctor into it is a
monoidal homomorphism.

## Main results

* `HigherFusion.InfiniteVectors.isZero_carrier`: such module categories consist of zero objects.
* `HigherFusion.Contractible.monoidal`, `HigherFusion.Contractible.monoidalHomomorphism`: the
  trivial structures on a contractible bicategory.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod MonoidalRightAction

namespace HigherFusion.Contractible

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [hC : ∀ (X Y : C) (f g : X ⟶ Y), Subsingleton (f ⟶ g)] (hom : ∀ X Y : C, X ⟶ Y)
  (iso : ∀ {X Y : C} (f g : X ⟶ Y), f ≅ g)

/-- The pseudofunctor into a contractible bicategory with given values on objects. -/
def pseudofunctor (o : A → C) : Pseudofunctor A C where
  obj := o
  map {a b} _ := hom (o a) (o b)
  map₂ _ := 𝟙 _
  mapId _ := iso _ _
  mapComp _ _ := iso _ _
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- Between two pseudofunctors into a contractible bicategory there is a transformation. -/
def transformation (F G : A ⥤ᵖ C) : F ⟶ G where
  app _ := hom _ _
  naturality _ := iso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Any two pseudofunctors into a contractible bicategory are equivalent. -/
noncomputable def equivalence (F G : A ⥤ᵖ C) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := transformation hom iso F G)
    (g := transformation hom iso G F)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => Subsingleton.elim _ _)

/-- The monoidal structure of a contractible bicategory with a chosen object. -/
noncomputable def monoidal (o : C) : MonoidalBicategory C where
  tensor := pseudofunctor hom iso fun _ => o
  associator := equivalence hom iso _ _
  pentagonator := ⟨fun _ _ _ _ => iso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := ⟨o, equivalence hom iso _ _, equivalence hom iso _ _⟩
  twoUnitors := ⟨fun _ _ => iso _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => iso _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => iso _ _, fun _ _ => Subsingleton.elim _ _⟩
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

/-- A pseudofunctor into a contractible bicategory is monoidal. -/
noncomputable def monoidalHomomorphism (MA : MonoidalBicategory A) (o : C) (F : A ⥤ᵖ C) :
    MonoidalHomomorphism MA (monoidal hom iso o) where
  toPseudofunctor := F
  χ := equivalence hom iso _ _
  ι := Bicategory.Equivalence.mkOfAdjointifyCounit (f := hom _ _) (g := hom _ _) (iso _ _)
    (iso _ _)
  ω _ _ _ := iso _ _
  ω_naturality := by
    repeat' intro
    exact (hC _ _ _ _).elim _ _
  γ _ := iso _ _
  γ_naturality := by
    repeat' intro
    exact (hC _ _ _ _).elim _ _
  δ _ := iso _ _
  δ_naturality := by
    repeat' intro
    exact (hC _ _ _ _).elim _ _
  hta1 _ _ _ _ := Subsingleton.elim _ _
  hta2 _ _ := Subsingleton.elim _ _

end HigherFusion.Contractible

namespace HigherFusion.InfiniteVectors

/-- The additive structure of the monoidal opposite. -/
local instance : Preadditive (ModuleCat.{0} ℂ)ᴹᵒᵖ := Preadditive.monoidalOpposite

/-- The linear structure of the monoidal opposite. -/
local instance : Linear ℂ (ModuleCat.{0} ℂ)ᴹᵒᵖ := Linear.monoidalOpposite ℂ

/-- The tensor product of the monoidal opposite is additive. -/
local instance : MonoidalPreadditive (ModuleCat.{0} ℂ)ᴹᵒᵖ :=
  MonoidalPreadditive.monoidalOpposite

/-- The tensor product of the monoidal opposite is linear. -/
local instance : MonoidalLinear ℂ (ModuleCat.{0} ℂ)ᴹᵒᵖ := MonoidalLinear.monoidalOpposite ℂ

/-- The space of sequences. -/
abbrev seqSpace : (ModuleCat.{0} ℂ)ᴹᵒᵖ := mop (ModuleCat.of ℂ (ℕ → ℂ))

/-- In a finite-dimensional space of endomorphisms a left inverse is a right inverse. -/
theorem comp_eq_id_symm {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] {X : D}
    [Module.Finite ℂ (X ⟶ X)] {s t : X ⟶ X} (h : s ≫ t = 𝟙 X) : t ≫ s = 𝟙 X := by
  let L : (X ⟶ X) →ₗ[ℂ] (X ⟶ X) := Linear.rightComp ℂ X s
  have hL : Function.Injective L := fun a b hab => by
    have := congrArg (· ≫ t) hab
    simpa [L, h] using this
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective.1 hL) (𝟙 X)
  have : r = t := by
    have := congrArg (· ≫ t) hr
    simpa [L, h] using this
  simpa [L, this] using hr

/-- Every object of a finite semisimple module category over all complex vector spaces is zero. -/
theorem isZero_carrier (X : SemisimpleModuleCat.{0, 1} ℂ (ModuleCat.{0} ℂ)ᴹᵒᵖ) (x : X.carrier) :
    IsZero x := by
  have := X.isFiniteAbelian.finite_hom
  let y : X.carrier := x ⊙ᵣ seqSpace
  let even : (seqSpace ⟶ seqSpace) := (mopEquiv (ModuleCat.{0} ℂ)).functor.map
    (ModuleCat.ofHom (LinearMap.funLeft ℂ ℂ fun n => 2 * n))
  let odd : (seqSpace ⟶ seqSpace) := (mopEquiv (ModuleCat.{0} ℂ)).functor.map
    (ModuleCat.ofHom (LinearMap.funLeft ℂ ℂ fun n => 2 * n + 1))
  let inc : Fin 2 → ((ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)) := fun i =>
    { toFun := fun f n => if n % 2 = i then f (n / 2) else 0
      map_add' := fun f g => by funext n; by_cases h : n % 2 = (i : ℕ) <;> simp [h]
      map_smul' := fun c f => by funext n; by_cases h : n % 2 = (i : ℕ) <;> simp [h] }
  let s₀ : (seqSpace ⟶ seqSpace) :=
    (mopEquiv (ModuleCat.{0} ℂ)).functor.map (ModuleCat.ofHom (inc 0))
  let s₁ : (seqSpace ⟶ seqSpace) :=
    (mopEquiv (ModuleCat.{0} ℂ)).functor.map (ModuleCat.ofHom (inc 1))
  have act : ∀ {f g h : seqSpace ⟶ seqSpace}, f ≫ g = h →
      (x ⊴ᵣ f) ≫ (x ⊴ᵣ g) = x ⊴ᵣ h := fun e => by
    rw [← MonoidalRightAction.actionHomRight_comp, e]
  let F := (mopEquiv (ModuleCat.{0} ℂ)).functor
  have h₀ : s₀ ≫ even = 𝟙 _ := by
    refine (F.map_comp _ _).symm.trans ((congrArg F.map ?_).trans (F.map_id _))
    ext f n
    simp [inc]
  have h₁ : s₁ ≫ odd = 𝟙 _ := by
    refine (F.map_comp _ _).symm.trans ((congrArg F.map ?_).trans (F.map_id _))
    ext f n
    have : (2 * n + 1) / 2 = n := by omega
    simp [inc, Nat.add_mod, this]
  have h₁₀ : s₁ ≫ even = 0 := by
    refine (F.map_comp _ _).symm.trans ((congrArg F.map ?_).trans (F.map_zero _ _))
    ext f n
    simp [inc]
    rfl
  have hy : (x ⊴ᵣ even) ≫ (x ⊴ᵣ s₀) = 𝟙 y :=
    comp_eq_id_symm ((act h₀).trans (MonoidalRightAction.actionHomRight_id _ _))
  have z : x ⊴ᵣ s₁ = 0 := by
    rw [← Category.comp_id (x ⊴ᵣ s₁), ← hy, ← Category.assoc, act h₁₀,
      show x ⊴ᵣ (0 : seqSpace ⟶ seqSpace) = 0 by
        simpa using IsLinearRightAction.actionHomRight_smul (A := (ModuleCat.{0} ℂ)ᴹᵒᵖ)
          (0 : ℂ) x (0 : seqSpace ⟶ seqSpace),
      zero_comp]
  have hy0 : IsZero y := by
    rw [IsZero.iff_id_eq_zero]
    refine ((MonoidalRightAction.actionHomRight_id seqSpace x).symm.trans ?_)
    rw [← act h₁, z, zero_comp]
  let i : 𝟙_ (ModuleCat.{0} ℂ)ᴹᵒᵖ ⟶ seqSpace := (mopEquiv (ModuleCat.{0} ℂ)).functor.map
    (ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id))
  let p : seqSpace ⟶ 𝟙_ (ModuleCat.{0} ℂ)ᴹᵒᵖ := (mopEquiv (ModuleCat.{0} ℂ)).functor.map
    (ModuleCat.ofHom (LinearMap.proj 0))
  have hip : i ≫ p = 𝟙 _ := by
    refine (F.map_comp _ _).symm.trans ((congrArg F.map ?_).trans (F.map_id _))
    ext
    simp
  refine IsZero.of_iso ?_ (MonoidalRightAction.actionUnitIso (C := (ModuleCat.{0} ℂ)ᴹᵒᵖ) x).symm
  rw [IsZero.iff_id_eq_zero, ← MonoidalRightAction.actionHomRight_id, ← hip,
    MonoidalRightAction.actionHomRight_comp, hy0.eq_of_tgt (x ⊴ᵣ i) 0, zero_comp]

variable (X Y : SemisimpleModuleCat.{0, 1} ℂ (ModuleCat.{0} ℂ)ᴹᵒᵖ)

/-- The module transformations between such module categories are unique. -/
instance (F G : X ⟶ Y) : Subsingleton (F ⟶ G) :=
  ⟨fun _ _ => Subtype.ext (NatTrans.ext (funext fun x =>
    (isZero_carrier Y (F.functor.obj x)).eq_of_src _ _))⟩

/-- A constant module functor. -/
noncomputable def constFunctor (y : Y.carrier) : X ⟶ Y :=
  letI : ((Functor.const X.carrier).obj y).RightLinear (ModuleCat.{0} ℂ)ᴹᵒᵖ :=
    { μᵣ := fun _ c => ((isZero_carrier Y (y ⊙ᵣ c)).iso (isZero_carrier Y y)).hom
      μᵣ_naturality_right := fun _ {_ _} _ => (isZero_carrier Y _).eq_of_tgt _ _
      μᵣ_naturality_left := fun {_ _} _ _ => (isZero_carrier Y _).eq_of_tgt _ _
      μᵣ_associativity := fun _ _ _ => (isZero_carrier Y _).eq_of_tgt _ _
      μᵣ_unitality := fun _ => (isZero_carrier Y _).eq_of_tgt _ _
      δᵣ := fun _ c => ((isZero_carrier Y (y ⊙ᵣ c)).iso (isZero_carrier Y y)).inv
      δᵣ_naturality_right := fun _ {_ _} _ => (isZero_carrier Y _).eq_of_tgt _ _
      δᵣ_naturality_left := fun {_ _} _ _ => (isZero_carrier Y _).eq_of_tgt _ _
      δᵣ_associativity := fun _ _ _ => (isZero_carrier Y _).eq_of_tgt _ _
      δᵣ_unitality_inv := fun _ => (isZero_carrier Y _).eq_of_tgt _ _
      μᵣ_comp_δᵣ := fun _ _ => (isZero_carrier Y _).eq_of_tgt _ _
      δᵣ_comp_μᵣ := fun _ _ => (isZero_carrier Y _).eq_of_tgt _ _ }
  { functor := (Functor.const X.carrier).obj y
    isRightExactLinear :=
      ⟨⟨fun {_ _ _ _} => (isZero_carrier Y _).eq_of_tgt _ _⟩,
        ⟨fun _ _ => (isZero_carrier Y _).eq_of_tgt _ _⟩,
        ⟨fun _ => ⟨fun {_} => ⟨fun _ => ⟨{
          desc := fun s => ((isZero_carrier Y y).iso (isZero_carrier Y s.pt)).hom
          fac := fun _ _ => (isZero_carrier Y _).eq_of_tgt _ _
          uniq := fun _ _ _ => (isZero_carrier Y _).eq_of_tgt _ _ }⟩⟩⟩⟩⟩ }

variable {X Y}

/-- Any two module functors between such module categories are isomorphic. -/
noncomputable def functorIso (F G : X ⟶ Y) : F ≅ G :=
  RightModuleFunctor.isoMk
    (NatIso.ofComponents (fun x => (isZero_carrier Y (F.functor.obj x)).iso
      (isZero_carrier Y (G.functor.obj x))) fun _ => (isZero_carrier Y _).eq_of_tgt _ _)
    fun _ _ => (isZero_carrier Y _).eq_of_tgt _ _

end HigherFusion.InfiniteVectors
