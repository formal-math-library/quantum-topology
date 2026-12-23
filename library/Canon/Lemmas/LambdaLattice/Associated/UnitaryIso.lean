import Canon.LambdaLattice.Associated
import Canon.TensorCat.UnitaryModule
import Canon.Lemmas.LambdaLattice.Associated.Basic
import Canon.Lemmas.LambdaLattice.Associated.RowZero
import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The λ-lattice associated with `(C, M, X)` does not depend on the dual

In a unitary fusion category `C` acting on a unitary module category `M`, the dual of an object
`X` of `M` and the standard solution of the conjugate equations are unique up to a unitary. This
file shows that the notion `LambdaLattice.IsAssociated` does not see that choice: if `L` is
associated with `X`, the dual `conj` and the solution `rbar`, `r`, and `u : conj ≅ conj'` is a
unitary isomorphism of module functors, then `L` is associated with `X`, the dual `conj'` and the
solution `(1 ⊗ u) ∘ R̄`, `(u ⊗ 1) ∘ R` (`LambdaLattice.IsAssociated.of_unitary_iso`).

The isomorphism `u` gives isomorphisms `TensorCat.altFactorIso X u n` of the factors of the
alternating products (the identity for the factor `X`, `u` for the factor `X̄`), hence
isomorphisms `TensorCat.altObjIso X u j` of the alternating products `X^(j)` and
`TensorCat.altTailNatIso X u i n` of the tail functors. The maps `φ j` of the lattice are
carried along the conjugation by `altObjIso X u j` (`TensorCat.altObjConj`), and each clause of
the notion is transported.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) {conj conj' : M ⥤ C} (u : conj ≅ conj')

/-- The isomorphism between the factors in position `n + 1` of the alternating products formed
with two isomorphic duals: the identity of the factor `X` for even `n`, and the isomorphism `u`
of the duals for odd `n`. -/
def altFactorIso : (n : ℕ) → (altFactor C X conj n ≅ altFactor C X conj' n)
  | 0 => Iso.refl _
  | 1 => u
  | n + 2 => altFactorIso n

/-- The isomorphism between the alternating products `X^(j)` formed with two isomorphic
duals. -/
noncomputable def altObjIso (j : ℕ) : altObj C X conj j ≅ altObj C X conj' j :=
  Nat.rec (motive := fun j => (altObj C X conj j ≅ altObj C X conj' j)) (Iso.refl _)
    (fun j e => (altFactor C X conj j).mapIso e ≪≫
      (altFactorIso X u j).app (altObj C X conj' j)) j

/-- The factor in position `j + 1`, formed with the second dual, is carried by the isomorphisms
of the alternating products to the factor formed with the first dual. -/
theorem altObjIso_conj_map_altFactor (j : ℕ) (f : altObj C X conj' j ⟶ altObj C X conj' j) :
    (altObjIso X u (j + 1)).hom ≫ (altFactor C X conj' j).map f ≫ (altObjIso X u (j + 1)).inv =
      (altFactor C X conj j).map ((altObjIso X u j).hom ≫ f ≫ (altObjIso X u j).inv) := by
  change ((altFactor C X conj j).map (altObjIso X u j).hom ≫
      (altFactorIso X u j).hom.app (altObj C X conj' j)) ≫ (altFactor C X conj' j).map f ≫
        (altFactorIso X u j).inv.app (altObj C X conj' j) ≫
          (altFactor C X conj j).map (altObjIso X u j).inv = _
  rw [Category.assoc, ← (altFactorIso X u j).hom.naturality_assoc f, Iso.hom_inv_id_app_assoc,
    Functor.map_comp, Functor.map_comp]

/-- The solution of the conjugate equations carried along the isomorphism `u` of the duals is
the solution followed by the isomorphisms of the two factors that it creates. -/
theorem altCup_comp_app (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj)
    (r : 𝟭 M ⟶ conj ⋙ actionRight C X) : ∀ (n : ℕ) (y : Side C M (altSide n)),
    (altCup (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
        (r ≫ Functor.whiskerRight u.hom (actionRight C X)) n).app y =
      (altCup rbar r n).app y ≫
        (altFactor C X conj (n + 1)).map ((altFactorIso X u n).hom.app y) ≫
          (altFactorIso X u (n + 1)).hom.app ((altFactor C X conj' n).obj y)
  | 0, y => by
    change rbar.app y ≫ u.hom.app (y ⊙ₗ X) = rbar.app y ≫ conj.map (𝟙 _) ≫ u.hom.app (y ⊙ₗ X)
    erw [conj.map_id, Category.id_comp]
  | 1, y => by
    change r.app y ≫ u.hom.app y ⊵ₗ X = r.app y ≫ u.hom.app y ⊵ₗ X ≫ 𝟙 _
    erw [Category.comp_id]
  | n + 2, y => altCup_comp_app rbar r n y

/-- The isomorphisms of the alternating products intertwine the two solutions of the conjugate
equations: the solution formed with `conj'`, at `X^(j)`, is the one formed with `conj`. -/
theorem altObjIso_hom_comp_altCup (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj)
    (r : 𝟭 M ⟶ conj ⋙ actionRight C X) (j : ℕ) :
    (altObjIso X u j).hom ≫ (altCup (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
        (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j).app (altObj C X conj' j) =
      (altCup rbar r j).app (altObj C X conj j) ≫ (altObjIso X u (j + 2)).hom := by
  rw [altCup_comp_app]
  change _ = (altCup rbar r j).app (altObj C X conj j) ≫
    (altFactor C X conj (j + 1)).map ((altFactor C X conj j).map (altObjIso X u j).hom ≫
      (altFactorIso X u j).hom.app (altObj C X conj' j)) ≫
        (altFactorIso X u (j + 1)).hom.app ((altFactor C X conj' j).obj (altObj C X conj' j))
  rw [Functor.map_comp, Category.assoc]
  exact (altCup rbar r j).naturality_assoc (altObjIso X u j).hom _

/-- The isomorphism between the alternating products of the factors in positions
`i + 1, …, i + n`, as functors, formed with two isomorphic duals. -/
noncomputable def altTailNatIso (i n : ℕ) : altTail C X conj i n ≅ altTail C X conj' i n :=
  Nat.rec (motive := fun n => (altTail C X conj i n ≅ altTail C X conj' i n)) (Iso.refl _)
    (fun n e => Functor.isoWhiskerRight e (altFactor C X conj (i + n)) ≪≫
      Functor.isoWhiskerLeft (altTail C X conj' i n) (altFactorIso X u (i + n))) n

/-- The isomorphisms of the tail functors and of the alternating products agree through the
decompositions `X^(i + n) = X^(i) ⊗ (the last n factors)`. -/
theorem altTailIso_hom_comp_altObjIso_hom (i : ℕ) : ∀ n : ℕ,
    (altTailIso C X conj i n).hom ≫ (altObjIso X u (i + n)).hom =
      (altTail C X conj i n).map (altObjIso X u i).hom ≫
        (altTailNatIso X u i n).hom.app (altObj C X conj' i) ≫ (altTailIso C X conj' i n).hom
  | 0 => by
    change 𝟙 _ ≫ (altObjIso X u i).hom = (altObjIso X u i).hom ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Category.comp_id]
  | n + 1 => by
    change (altFactor C X conj (i + n)).map (altTailIso C X conj i n).hom ≫
        (altFactor C X conj (i + n)).map (altObjIso X u (i + n)).hom ≫
          (altFactorIso X u (i + n)).hom.app (altObj C X conj' (i + n)) =
      (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (altObjIso X u i).hom) ≫
        ((altFactor C X conj (i + n)).map
            ((altTailNatIso X u i n).hom.app (altObj C X conj' i)) ≫
          (altFactorIso X u (i + n)).hom.app ((altTail C X conj' i n).obj (altObj C X conj' i))) ≫
        (altFactor C X conj' (i + n)).map (altTailIso C X conj' i n).hom
    rw [← Functor.map_comp_assoc, altTailIso_hom_comp_altObjIso_hom i n, Category.assoc,
      ← (altFactorIso X u (i + n)).hom.naturality, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]

/-- An endomorphism `1 ⊗ f` of `X^(i + n)` formed with the dual `conj'`, given by an endomorphism
`η` of the tail functor, is carried by the isomorphisms of the alternating products to the
endomorphism `1 ⊗ f` formed with `conj`, given by the conjugate of `η`. -/
theorem altObjIso_conj_altTailIso (i n : ℕ) (η : altTail C X conj' i n ⟶ altTail C X conj' i n) :
    (altObjIso X u (i + n)).hom ≫ ((altTailIso C X conj' i n).inv ≫
        η.app (altObj C X conj' i) ≫ (altTailIso C X conj' i n).hom) ≫
          (altObjIso X u (i + n)).inv =
      (altTailIso C X conj i n).inv ≫
        ((altTailNatIso X u i n).hom ≫ η ≫ (altTailNatIso X u i n).inv).app (altObj C X conj i) ≫
          (altTailIso C X conj i n).hom := by
  have E := altTailIso_hom_comp_altObjIso_hom X u i n
  rw [← cancel_epi (altTailIso C X conj i n).hom, ← cancel_mono (altObjIso X u (i + n)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc,
    NatTrans.comp_app]
  rw [reassoc_of% E, E, Iso.hom_inv_id_assoc, ← (altTailNatIso X u i n).inv.naturality_assoc,
    Iso.inv_hom_id_app_assoc, ← η.naturality_assoc,
    (altTailNatIso X u i n).hom.naturality_assoc]

/-- The inverse of an isomorphism of functors that commutes with two module structures commutes
with them. -/
theorem comp_actionHomRight_inv_app {A B : Type u} [Category.{v} A] [Category.{v} B]
    [MonoidalLeftAction C A] [MonoidalLeftAction C B] {T T' : A ⥤ B} (τ : T ≅ T')
    (Δ : ∀ (c : C) (y : A), T.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T.obj y)
    (Δ' : ∀ (c : C) (y : A), T'.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T'.obj y)
    (hτ : ∀ c y, Δ c y ≫ c ⊴ₗ τ.hom.app y = τ.hom.app (c ⊙ₗ y) ≫ Δ' c y) (c : C) (y : A) :
    Δ' c y ≫ c ⊴ₗ τ.inv.app y = τ.inv.app (c ⊙ₗ y) ≫ Δ c y := by
  rw [← cancel_epi (τ.hom.app (c ⊙ₗ y)), ← reassoc_of% (hτ c y), ← actionHomRight_comp,
    Iso.hom_inv_id_app, actionHomRight_id, Category.comp_id, Iso.hom_inv_id_app_assoc]

/-- The conjugate of a module endomorphism of a functor by an isomorphism of functors that
commutes with the module structures is a module endomorphism. -/
theorem comp_actionHomRight_conj_app {A B : Type u} [Category.{v} A] [Category.{v} B]
    [MonoidalLeftAction C A] [MonoidalLeftAction C B] {T T' : A ⥤ B} (τ : T ≅ T')
    (Δ : ∀ (c : C) (y : A), T.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T.obj y)
    (Δ' : ∀ (c : C) (y : A), T'.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T'.obj y)
    (hτ : ∀ c y, Δ c y ≫ c ⊴ₗ τ.hom.app y = τ.hom.app (c ⊙ₗ y) ≫ Δ' c y) (η : T ⟶ T)
    (hη : ∀ c y, Δ c y ≫ c ⊴ₗ η.app y = η.app (c ⊙ₗ y) ≫ Δ c y) (c : C) (y : A) :
    Δ' c y ≫ c ⊴ₗ (τ.inv ≫ η ≫ τ.hom).app y = (τ.inv ≫ η ≫ τ.hom).app (c ⊙ₗ y) ≫ Δ' c y := by
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    actionHomRight_comp, actionHomRight_comp,
    reassoc_of% (comp_actionHomRight_inv_app τ Δ Δ' hτ c y), reassoc_of% (hη c y), hτ c y,
    Category.assoc, Category.assoc]

variable [conj.LeftLinear C] [conj'.LeftLinear C]

/-- The isomorphisms of the factors are morphisms of module functors when `u` is. -/
theorem altFactorDelta_comp_iso
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m) :
    ∀ (n : ℕ) (c : C) (y : Side C M (altSide n)),
      altFactorDelta C X conj n c y ≫ c ⊴ₗ (altFactorIso X u n).hom.app y =
        (altFactorIso X u n).hom.app (c ⊙ₗ y) ≫ altFactorDelta C X conj' n c y
  | 0, c, y => by
    change (αₗ c y X).hom ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ (αₗ c y X).hom
    rw [actionHomRight_id, Category.comp_id, Category.id_comp]
  | 1, c, y => by
    change δₗ conj c y ≫ c ◁ u.hom.app y = u.hom.app (c ⊙ₗ y) ≫ δₗ conj' c y
    rw [← cancel_epi (μₗ conj c y), Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      ← Category.assoc (μₗ conj c y), hμ, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ]
    exact (Category.comp_id _).symm
  | n + 2, c, y => altFactorDelta_comp_iso hμ n c y

/-- The isomorphisms of the tail functors are morphisms of module functors when `u` is. -/
theorem altTailDelta_comp_iso
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m)
    (i : ℕ) : ∀ (n : ℕ) (c : C) (y : Side C M (altSide i)),
      altTailDelta C X conj i n c y ≫ c ⊴ₗ (altTailNatIso X u i n).hom.app y =
        (altTailNatIso X u i n).hom.app (c ⊙ₗ y) ≫ altTailDelta C X conj' i n c y
  | 0, c, y => by
    change 𝟙 _ ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [actionHomRight_id]
  | n + 1, c, y => by
    change ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y) ≫
          altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y)) ≫
        c ⊴ₗ ((altFactor C X conj (i + n)).map ((altTailNatIso X u i n).hom.app y) ≫
          (altFactorIso X u (i + n)).hom.app ((altTail C X conj' i n).obj y)) =
      ((altFactor C X conj (i + n)).map ((altTailNatIso X u i n).hom.app (c ⊙ₗ y)) ≫
          (altFactorIso X u (i + n)).hom.app ((altTail C X conj' i n).obj (c ⊙ₗ y))) ≫
        (altFactor C X conj' (i + n)).map (altTailDelta C X conj' i n c y) ≫
          altFactorDelta C X conj' (i + n) c ((altTail C X conj' i n).obj y)
    rw [actionHomRight_comp, Category.assoc,
      ← reassoc_of% (altFactorDelta_naturality_right C X conj (i + n) c
        ((altTailNatIso X u i n).hom.app y)),
      altFactorDelta_comp_iso X u hμ (i + n) c ((altTail C X conj' i n).obj y),
      ← Functor.map_comp_assoc, altTailDelta_comp_iso hμ i n c y, Functor.map_comp_assoc,
      (altFactorIso X u (i + n)).hom.naturality_assoc, Category.assoc]

/-- The isomorphisms of the alternating products carry the endomorphisms `1 ⊗ f` of `X^(i + n)`
formed with the dual `conj'` to those formed with `conj`. -/
theorem altObjIso_conj_mem_altTailEnd
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m)
    (i n : ℕ) {g : End (altObj C X conj' (i + n))} (hg : g ∈ altTailEnd C X conj' i n) :
    (altObjIso X u (i + n)).hom ≫ g ≫ (altObjIso X u (i + n)).inv ∈ altTailEnd C X conj i n := by
  obtain ⟨η, hη, rfl⟩ := hg
  exact ⟨(altTailNatIso X u i n).hom ≫ η ≫ (altTailNatIso X u i n).inv,
    comp_actionHomRight_conj_app (altTailNatIso X u i n).symm _ _
      (comp_actionHomRight_inv_app (altTailNatIso X u i n) _ _
        (altTailDelta_comp_iso X u hμ i n)) η hη,
    altObjIso_conj_altTailIso X u i n η⟩

/-- Every endomorphism `1 ⊗ f` of `X^(i + n)` formed with the dual `conj` comes, along the
isomorphisms of the alternating products, from one formed with `conj'`. -/
theorem exists_mem_altTailEnd_altObjIso_conj_eq
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m)
    (i n : ℕ) {g : End (altObj C X conj (i + n))} (hg : g ∈ altTailEnd C X conj i n) :
    ∃ g' ∈ altTailEnd C X conj' i n,
      (altObjIso X u (i + n)).hom ≫ g' ≫ (altObjIso X u (i + n)).inv = g := by
  obtain ⟨η, hη, rfl⟩ := hg
  refine ⟨(altTailIso C X conj' i n).inv ≫
    ((altTailNatIso X u i n).inv ≫ η ≫ (altTailNatIso X u i n).hom).app (altObj C X conj' i) ≫
      (altTailIso C X conj' i n).hom,
    ⟨_, comp_actionHomRight_conj_app (altTailNatIso X u i n) _ _
      (altTailDelta_comp_iso X u hμ i n) η hη, rfl⟩, ?_⟩
  rw [altObjIso_conj_altTailIso, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

end Tower

section Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] (X : M)
  {conj conj' : M ⥤ C} (u : conj ≅ conj')

/-- The conjugation by the isomorphism of the alternating products `X^(j)` formed with two
isomorphic duals, as a homomorphism of algebras from the endomorphisms of the second to those of
the first. -/
noncomputable def altObjConj (j : ℕ) :
    End (altObj C X conj' j) →ₐ[ℂ] End (altObj C X conj j) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (altObjIso X u j).hom ≫ f ≫ (altObjIso X u j).inv
      map_add' := fun f g => by
        rw [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun a f => by
        rw [Linear.smul_comp, Linear.comp_smul]
        rfl }
    (by
      change (altObjIso X u j).hom ≫ 𝟙 _ ≫ (altObjIso X u j).inv = 𝟙 _
      rw [Category.id_comp, Iso.hom_inv_id])
    (fun f g => by
      change (altObjIso X u j).hom ≫ (g ≫ f) ≫ (altObjIso X u j).inv =
        ((altObjIso X u j).hom ≫ g ≫ (altObjIso X u j).inv) ≫
          (altObjIso X u j).hom ≫ f ≫ (altObjIso X u j).inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- The conjugation `altObjConj X u j` sends `f` to `V ∘ f ∘ V⁻¹`, for the isomorphism `V` of the
alternating products (in diagrammatic order, `V.hom ≫ f ≫ V.inv`). -/
theorem altObjConj_apply (j : ℕ) (f : End (altObj C X conj' j)) :
    altObjConj X u j f = (altObjIso X u j).hom ≫ f ≫ (altObjIso X u j).inv :=
  rfl

/-- The conjugation by the isomorphism of the alternating products is injective. -/
theorem altObjConj_injective (j : ℕ) : Function.Injective (altObjConj X u j) := by
  intro f g h
  rw [altObjConj_apply, altObjConj_apply, cancel_epi, cancel_mono] at h
  exact h

/-- The conjugation by the isomorphisms of the alternating products commutes with the
inclusions `f ↦ f ⊗ 1` of the endomorphisms of `X^(j)` into those of `X^(j + 1)`. -/
theorem altObjConj_map_altFactor (j : ℕ) (f : End (altObj C X conj' j)) :
    altObjConj X u (j + 1) ((altFactor C X conj' j).map f) =
      (altFactor C X conj j).map (altObjConj X u j f) :=
  altObjIso_conj_map_altFactor X u j f

variable [conj.LeftLinear C] [conj'.LeftLinear C]

/-- The conjugation by the isomorphisms of the alternating products matches the endomorphisms
`1 ⊗ f` of `X^(i + n)` formed with the two duals, when `u` is an isomorphism of module
functors. -/
theorem altObjConj_image_altTailEnd
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m)
    (i n : ℕ) :
    altObjConj X u (i + n) '' altTailEnd C X conj' i n = altTailEnd C X conj i n := by
  ext g
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact altObjIso_conj_mem_altTailEnd X u hμ i n hg'
  · intro hg
    obtain ⟨g', hg', h⟩ := exists_mem_altTailEnd_altObjIso_conj_eq X u hμ i n hg
    exact ⟨g', hg', h⟩

end Linear

section Unitary

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  {a a' b b' : D} (V : a ≅ a') (W : b ≅ b') {p : a ⟶ b} {p' : a' ⟶ b'}

/-- The adjoint of a relation `V ∘ p = p' ∘ W` between two morphisms and two unitary
isomorphisms. -/
theorem dagger_comp_inv_of_hom_comp (hV : dagger V.hom = V.inv) (hW : dagger W.hom = W.inv)
    (h : V.hom ≫ p' = p ≫ W.hom) : dagger p' ≫ V.inv = W.inv ≫ dagger p := by
  have K := congrArg dagger h
  rw [dagger_comp, dagger_comp, hV, hW] at K
  exact K

/-- If two unitary isomorphisms intertwine `p` and `p'`, the maps `x ↦ p ∘ x ∘ p†` and
`x ↦ p' ∘ x ∘ p'†` agree under the conjugations by them. -/
theorem conj_comp_comp_dagger (hV : dagger V.hom = V.inv) (hW : dagger W.hom = W.inv)
    (h : V.hom ≫ p' = p ≫ W.hom) (x : b' ⟶ b') :
    V.hom ≫ (p' ≫ x ≫ dagger p') ≫ V.inv = p ≫ (W.hom ≫ x ≫ W.inv) ≫ dagger p := by
  simp only [Category.assoc]
  rw [reassoc_of% h, dagger_comp_inv_of_hom_comp V W hV hW h]

/-- If two unitary isomorphisms intertwine `p` and `p'`, the second one carries `p'† ∘ p'` to
`p† ∘ p`. -/
theorem conj_dagger_comp (hV : dagger V.hom = V.inv) (hW : dagger W.hom = W.inv)
    (h : V.hom ≫ p' = p ≫ W.hom) : W.hom ≫ (dagger p' ≫ p') ≫ W.inv = dagger p ≫ p := by
  have h2 : p' ≫ W.inv = V.inv ≫ p := by
    rw [← cancel_epi V.hom, reassoc_of% h, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  rw [Category.assoc, h2, reassoc_of% (dagger_comp_inv_of_hom_comp V W hV hW h),
    Iso.hom_inv_id_assoc]

end Unitary

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsUnitaryModuleCategory C M] (X : M) {conj conj' : M ⥤ C} (u : conj ≅ conj')

/-- In a unitary module category the factors of the alternating product commute with the
daggers when the dual does. -/
theorem altFactor_map_dagger
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f)) :
    ∀ (n : ℕ) {y y' : Side C M (altSide n)} (f : y ⟶ y'),
      (altFactor C X conj n).map (dagger f) = dagger ((altFactor C X conj n).map f)
  | 0, _, _, f => (IsUnitaryModuleCategory.dagger_actionHomLeft f X).symm
  | 1, _, _, f => hconj _ _ f
  | n + 2, _, _, f => altFactor_map_dagger hconj n f

omit [IsFusion ℂ C] [IsUnitaryFusion C] [IsUnitaryModuleCategory C M] in
/-- The isomorphisms of the factors are unitary when `u` is. -/
theorem dagger_altFactorIso_hom_app (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) :
    ∀ (n : ℕ) (y : Side C M (altSide n)),
      dagger ((altFactorIso X u n).hom.app y) = (altFactorIso X u n).inv.app y
  | 0, y => dagger_id (y ⊙ₗ X)
  | 1, y => hu y
  | n + 2, y => dagger_altFactorIso_hom_app hu n y

/-- The isomorphisms of the alternating products are unitary when `u` is and the first dual
commutes with the daggers. -/
theorem dagger_altObjIso_hom
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) :
    ∀ j : ℕ, dagger (altObjIso X u j).hom = (altObjIso X u j).inv
  | 0 => dagger_id (𝟙_ C)
  | j + 1 => by
    change dagger ((altFactor C X conj j).map (altObjIso X u j).hom ≫
        (altFactorIso X u j).hom.app (altObj C X conj' j)) =
      (altFactorIso X u j).inv.app (altObj C X conj' j) ≫
        (altFactor C X conj j).map (altObjIso X u j).inv
    rw [dagger_comp, dagger_altFactorIso_hom_app X u hu, ← altFactor_map_dagger X hconj,
      dagger_altObjIso_hom hconj hu j]

/-- The inverses of the isomorphisms of the alternating products are unitary too. -/
theorem dagger_altObjIso_inv
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) (j : ℕ) :
    dagger (altObjIso X u j).inv = (altObjIso X u j).hom := by
  rw [← dagger_altObjIso_hom X u hconj hu j, dagger_dagger]

/-- The conjugation by the isomorphisms of the alternating products commutes with the
daggers. -/
theorem altObjConj_dagger
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) (j : ℕ)
    (f : altObj C X conj' j ⟶ altObj C X conj' j) :
    altObjConj X u j (dagger f) = dagger (altObjConj X u j f) := by
  rw [altObjConj_apply, altObjConj_apply, dagger_comp, dagger_comp,
    dagger_altObjIso_hom X u hconj hu, dagger_altObjIso_inv X u hconj hu, Category.assoc]

variable (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

/-- The partial traces formed with the two duals agree under the conjugations by the
isomorphisms of the alternating products. -/
theorem altObjConj_altPartialTrace
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) (j : ℕ)
    (f : End (altObj C X conj' (j + 1))) :
    altObjConj X u j (altPartialTrace (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
        (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j f) =
      altPartialTrace rbar r j (altObjConj X u (j + 1) f) := by
  refine (conj_comp_comp_dagger (altObjIso X u j) (altObjIso X u (j + 2))
    (dagger_altObjIso_hom X u hconj hu j) (dagger_altObjIso_hom X u hconj hu (j + 2))
    (altObjIso_hom_comp_altCup X u rbar r j) ((altFactor C X conj' (j + 1)).map f)).trans ?_
  exact congrArg (fun z => (altCup rbar r j).app (altObj C X conj j) ≫ z ≫
    dagger ((altCup rbar r j).app (altObj C X conj j)))
    (altObjIso_conj_map_altFactor X u (j + 1) f)

/-- The categorical traces formed with the two duals agree under the conjugations by the
isomorphisms of the alternating products. -/
theorem altTrace_eq_altTrace_altObjConj
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) :
    ∀ (j : ℕ) (f : End (altObj C X conj' j)),
      altTrace (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
          (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j f =
        altTrace rbar r j (altObjConj X u j f)
  | 0, f => by
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  | j + 1, f => by
    change altTrace (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
        (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j
        (altPartialTrace (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
          (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j f) =
      altTrace rbar r j (altPartialTrace rbar r j (altObjConj X u (j + 1) f))
    rw [altTrace_eq_altTrace_altObjConj hconj hu j, altObjConj_altPartialTrace X u rbar r hconj hu]

/-- The endomorphisms `R† ∘ R` of `X^(j + 2)` that give the Jones projections, formed with the
two duals, agree under the conjugation by the isomorphism of the alternating products. -/
theorem altObjConj_dagger_altCup_comp
    (hconj : ∀ (m m' : M) (f : m ⟶ m'), conj.map (dagger f) = dagger (conj.map f))
    (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m) (j : ℕ) :
    altObjConj X u (j + 2)
        (dagger ((altCup (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
            (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j).app (altObj C X conj' j)) ≫
          (altCup (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
            (r ≫ Functor.whiskerRight u.hom (actionRight C X)) j).app (altObj C X conj' j)) =
      dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
        (altCup rbar r j).app (altObj C X conj j) :=
  conj_dagger_comp (altObjIso X u j) (altObjIso X u (j + 2))
    (dagger_altObjIso_hom X u hconj hu j) (dagger_altObjIso_hom X u hconj hu (j + 2))
    (altObjIso_hom_comp_altCup X u rbar r j)

variable {X} {rbar r} [conj.LeftLinear C] [conj'.LeftLinear C]

/-- A dual of `X` with a standard solution of the conjugate equations stays one when the dual is
replaced by a unitarily isomorphic module functor `conj'` and the solution `R̄`, `R` by
`(1 ⊗ u) ∘ R̄`, `(u ⊗ 1) ∘ R`; the dimension is the same. -/
theorem IsStandardSolution.of_unitary_iso {d : ℝ} (h : IsStandardSolution C X conj rbar r d)
    (u : conj ≅ conj') (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m)
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m) :
    IsStandardSolution C X conj' (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
      (r ≫ Functor.whiskerRight u.hom (actionRight C X)) d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hu' : ∀ m : M, dagger (u.inv.app m) = u.hom.app m := fun m => by
    rw [← hu m, dagger_dagger]
  have hmap : ∀ {m m' : M} (f : m ⟶ m'),
      conj'.map f = u.inv.app m ≫ conj.map f ≫ u.hom.app m' := fun f => by
    rw [u.hom.naturality, Iso.inv_hom_id_app_assoc]
  refine ⟨fun m m' f => ?_, fun c m => ?_, fun c c' => ?_, fun c m => ?_, fun c => ?_,
    fun m => ?_, fun c => ?_, fun f => ?_⟩
  · rw [hmap, hmap, dagger_comp, dagger_comp, hu, hu', h1, Category.assoc]
  · have hμ' : μₗ conj' c m = c ◁ u.inv.app m ≫ μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) := by
      rw [hμ, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have hδ : δₗ conj c m ≫ c ◁ u.hom.app m = u.hom.app (c ⊙ₗ m) ≫ δₗ conj' c m :=
      altFactorDelta_comp_iso X u hμ 1 c m
    rw [hμ', dagger_comp, dagger_comp, hu, h2, IsUnitaryFusion.dagger_whiskerLeft, hu',
      Category.assoc, hδ, Iso.inv_hom_id_app_assoc]
  · change rbar.app (c ⊗ c') ≫ u.hom.app ((c ⊗ c') ⊙ₗ X) =
      c ◁ (rbar.app c' ≫ u.hom.app (c' ⊙ₗ X)) ≫ μₗ conj' c (c' ⊙ₗ X) ≫
        conj'.map (αₗ c c' X).inv
    erw [h3, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
      u.hom.naturality, reassoc_of% (hμ c (c' ⊙ₗ X))]
    rfl
  · change r.app (c ⊙ₗ m) ≫ u.hom.app (c ⊙ₗ m) ⊵ₗ X =
      c ⊴ₗ (r.app m ≫ u.hom.app m ⊵ₗ X) ≫ (αₗ c (conj'.obj m) X).inv ≫ μₗ conj' c m ⊵ₗ X
    erw [h4, Category.assoc, Category.assoc, ← comp_actionHomLeft, hμ, comp_actionHomLeft,
      whiskerLeft_actionHomLeft, actionHomRight_comp, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  · change (r.app (c ⊙ₗ X) ≫ u.hom.app (c ⊙ₗ X) ⊵ₗ X) ≫
      dagger (rbar.app c ≫ u.hom.app (c ⊙ₗ X)) ⊵ₗ X = 𝟙 _
    erw [dagger_comp, hu, Category.assoc, ← comp_actionHomLeft, Iso.hom_inv_id_app_assoc, h5]
    rfl
  · have hn : rbar.app (conj'.obj m) ≫ conj.map (u.inv.app m ⊵ₗ X) =
        u.inv.app m ≫ rbar.app (conj.obj m) := (rbar.naturality (u.inv.app m)).symm
    change (rbar.app (conj'.obj m) ≫ u.hom.app (conj'.obj m ⊙ₗ X)) ≫
      conj'.map (dagger (r.app m ≫ u.hom.app m ⊵ₗ X)) = 𝟙 _
    erw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hu, Functor.map_comp,
      Category.assoc, ← u.hom.naturality_assoc, ← u.hom.naturality, reassoc_of% hn,
      Category.assoc, reassoc_of% (h6 m), Iso.inv_hom_id_app]
    rfl
  · change (rbar.app c ≫ u.hom.app (c ⊙ₗ X)) ≫ dagger (rbar.app c ≫ u.hom.app (c ⊙ₗ X)) = _
    erw [dagger_comp, hu, Category.assoc, Iso.hom_inv_id_app_assoc, h7]
  · obtain ⟨t, ht, ht'⟩ := h8 f
    refine ⟨t, fun c => ?_, fun m => ?_⟩
    · change (rbar.app c ≫ u.hom.app (c ⊙ₗ X)) ≫ conj'.map (c ⊴ₗ f) ≫
        dagger (rbar.app c ≫ u.hom.app (c ⊙ₗ X)) = _
      erw [dagger_comp, hu, Category.assoc, ← u.hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
        ht]
    · change (r.app m ≫ u.hom.app m ⊵ₗ X) ≫ conj'.obj m ⊴ₗ f ≫
        dagger (r.app m ≫ u.hom.app m ⊵ₗ X) = _
      erw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, hu, Category.assoc,
        ← action_exchange_assoc, ← comp_actionHomLeft_assoc, Iso.hom_inv_id_app,
        id_actionHomLeft, Category.id_comp, ht']

end Dagger

end TensorCat

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {M : Type u}
  [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsUnitaryModuleCategory C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]
  {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj} {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- The λ-lattice associated with `(C, M, X)` does not depend on the choice of the dual and of
the standard solution, which are unique up to a unitary: for a unitary fusion category `C` and
a unitary module category `M`, if `L` is associated with `X`, the dual `conj` and the solution
`rbar`, `r`, and `u : conj ≅ conj'` is a unitary isomorphism of module functors, then `L` is
associated with `X`, the dual `conj'` and the solution `(1 ⊗ u) ∘ R̄`, `(u ⊗ 1) ∘ R`. -/
theorem IsAssociated.of_unitary_iso (h : L.IsAssociated X conj rbar r) {conj' : M ⥤ C}
    [conj'.LeftLinear C] (u : conj ≅ conj') (hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m)
    (hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj' c m) :
    L.IsAssociated X conj' (rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom)
      (r ≫ Functor.whiskerRight u.hom (actionRight C X)) := by
  obtain ⟨hs, φ, hinj, hdag, hinc, halg, htr, he⟩ := h
  have hconj := hs.1
  refine ⟨hs.of_unitary_iso u hu hμ, fun j => (φ j).comp (altObjConj X u j), fun j => ?_,
    fun j f => ?_, fun j f => ?_, fun i n => ?_, fun j f => ?_, fun j => ?_⟩
  · exact (hinj j).comp (altObjConj_injective X u j)
  · change φ j (altObjConj X u j (dagger f)) = star (φ j (altObjConj X u j f))
    rw [altObjConj_dagger X u hconj hu, hdag]
  · change φ (j + 1) (altObjConj X u (j + 1) ((altFactor C X conj' j).map f)) =
      φ j (altObjConj X u j f)
    exact (congrArg (φ (j + 1)) (altObjConj_map_altFactor X u j f)).trans (hinc j _)
  · rw [halg i n, ← altObjConj_image_altTailEnd X u hμ i n, Set.image_image]
    rfl
  · change _ = ((L.modulus : ℂ) ^ j * L.tr (φ j (altObjConj X u j f))) • 𝟙 (𝟙_ C)
    rw [altTrace_eq_altTrace_altObjConj X u rbar r hconj hu j f, htr]
  · refine (he j).trans (congrArg (φ (j + 2)) ?_)
    exact ((map_smul (altObjConj X u (j + 2)) _ _).trans
      (congrArg (fun z : End (altObj C X conj (j + 2)) => (L.modulus : ℂ)⁻¹ • z)
        (altObjConj_dagger_altCup_comp X u rbar r hconj hu j))).symm

/-- The solution of the conjugate equations of an associated λ-lattice may be multiplied by a
phase: for a unitary fusion category `C` and a unitary module category `M`, if `L` is associated
with `X`, the dual `conj` and the solution `R̄`, `R`, then it is associated with `X`, `conj` and
the solution `ζ R̄`, `ζ R`, for every complex number `ζ` of absolute value `1`, that is, with
`ζ̄ ζ = 1`. The functor `conj` is carried to itself by the unitary isomorphism `ζ`. -/
theorem IsAssociated.smul_of_conj_mul_self (h : L.IsAssociated X conj rbar r) {ζ : ℂ}
    (hζ : starRingEnd ℂ ζ * ζ = 1) : L.IsAssociated X conj (ζ • rbar) (ζ • r) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hζ
    exact zero_ne_one hζ
  have hstar : starRingEnd ℂ ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left hζ
  let u : conj ≅ conj :=
    { hom := ζ • 𝟙 conj
      inv := ζ⁻¹ • 𝟙 conj
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
          mul_inv_cancel₀ hζ0, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
          inv_mul_cancel₀ hζ0, one_smul] }
  have hu : ∀ m : M, dagger (u.hom.app m) = u.inv.app m := fun m => by
    change dagger ((ζ • 𝟙 conj).app m) = (ζ⁻¹ • 𝟙 conj).app m
    rw [NatTrans.app_smul, NatTrans.app_smul, dagger_smul, NatTrans.id_app, dagger_id, hstar]
  have hμ : ∀ (c : C) (m : M),
      μₗ conj c m ≫ u.hom.app (c ⊙ₗ m) = c ◁ u.hom.app m ≫ μₗ conj c m := fun c m => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    change μₗ conj c m ≫ (ζ • 𝟙 conj).app (c ⊙ₗ m) = c ◁ (ζ • 𝟙 conj).app m ≫ μₗ conj c m
    rw [NatTrans.app_smul, NatTrans.app_smul, NatTrans.id_app, NatTrans.id_app,
      Linear.comp_smul, Category.comp_id, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.smul_comp]
    exact congrArg (ζ • ·) (Category.id_comp _).symm
  have e1 : rbar ≫ Functor.whiskerLeft (actionRight C X) u.hom = ζ • rbar := by
    ext c
    change rbar.app c ≫ (ζ • 𝟙 conj).app (c ⊙ₗ X) = (ζ • rbar).app c
    rw [NatTrans.app_smul, NatTrans.app_smul, NatTrans.id_app]
    exact (Linear.comp_smul _ _ _ _ ζ _).trans (congrArg (ζ • ·) (Category.comp_id _))
  have e2 : r ≫ Functor.whiskerRight u.hom (actionRight C X) = ζ • r := by
    ext m
    change r.app m ≫ (ζ • 𝟙 conj).app m ⊵ₗ X = (ζ • r).app m
    rw [NatTrans.app_smul, NatTrans.app_smul, NatTrans.id_app,
      ActionLinear.smul_actionHomLeft, id_actionHomLeft]
    exact (Linear.comp_smul _ _ _ _ ζ _).trans (congrArg (ζ • ·) (Category.comp_id _))
  have h' := h.of_unitary_iso u hu hμ
  rw [e1, e2] at h'
  exact h'

end LambdaLattice
