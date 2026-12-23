import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Splittings of matrices of morphisms

A splitting of an idempotent matrix of morphisms of a preadditive category is an object which is a
retract of the direct sum with the matrix as idempotent.  Biproducts are the splittings of identity
matrices.

## Main definitions

* `MatrixSplitting m`: splittings of a matrix of morphisms;
* `MatrixSplitting.iso`: splittings of isomorphic matrices are isomorphic.
-/

open CategoryTheory Limits

namespace FurtherProofs

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} [Fintype I]

/-- A splitting of a matrix of morphisms. -/
structure MatrixSplitting {a : I → C} (m : ∀ s t, a s ⟶ a t) where
  /-- The object. -/
  obj : C
  /-- The morphisms to it. -/
  ι (s : I) : a s ⟶ obj
  /-- The morphisms from it. -/
  π (s : I) : obj ⟶ a s
  /-- They compose to the matrix. -/
  ι_π (s t : I) : ι s ≫ π t = m s t
  /-- They split it. -/
  total : ∑ s, π s ≫ ι s = 𝟙 obj

namespace MatrixSplitting

section Iso

variable {C' E : Type*} [Category* C'] [Category* E] [Preadditive C'] [Preadditive E] {I' : Type*}
  [Fintype I'] {a : I → C} {a' : I' → C'} {m : ∀ s t, a s ⟶ a t} {m' : ∀ s t, a' s ⟶ a' t}
  (S : MatrixSplitting m) (S' : MatrixSplitting m') (F : C ⥤ E) (G : C' ⥤ E) (σ : I ≃ I')
  (n : ∀ s, F.obj (a s) ≅ G.obj (a' (σ s)))

/-- The morphism between splittings of a family of morphisms. -/
def hom : F.obj S.obj ⟶ G.obj S'.obj :=
  ∑ s, F.map (S.π s) ≫ (n s).hom ≫ G.map (S'.ι (σ s))

/-- The morphism between splittings of the inverses of a family of isomorphisms. -/
def inv : G.obj S'.obj ⟶ F.obj S.obj :=
  ∑ s, G.map (S'.π (σ s)) ≫ (n s).inv ≫ F.map (S.ι s)

variable {n} (h : ∀ s t, F.map (m s t) ≫ (n t).hom = (n s).hom ≫ G.map (m' (σ s) (σ t)))

include h

theorem map_ι_hom [G.Additive] (s : I) :
    F.map (S.ι s) ≫ S.hom S' F G σ n = (n s).hom ≫ G.map (S'.ι (σ s)) := by
  have e (t : I) : F.map (S.ι s) ≫ F.map (S.π t) ≫ (n t).hom ≫ G.map (S'.ι (σ t)) =
      (n s).hom ≫ G.map (S'.ι (σ s)) ≫ G.map (S'.π (σ t) ≫ S'.ι (σ t)) := by
    rw [← F.map_comp_assoc, S.ι_π, ← Category.assoc, h, ← S'.ι_π, G.map_comp, G.map_comp]
    simp only [Category.assoc]
  rw [hom, Preadditive.comp_sum, Finset.sum_congr rfl fun t _ => e t, ← Preadditive.comp_sum,
    ← Preadditive.comp_sum, ← G.map_sum, Equiv.sum_comp σ fun t => S'.π t ≫ S'.ι t, S'.total,
    G.map_id, Category.comp_id]

theorem hom_map_π [F.Additive] (s : I) :
    S.hom S' F G σ n ≫ G.map (S'.π (σ s)) = F.map (S.π s) ≫ (n s).hom := by
  have e (t : I) : (F.map (S.π t) ≫ (n t).hom ≫ G.map (S'.ι (σ t))) ≫ G.map (S'.π (σ s)) =
      F.map (S.π t ≫ S.ι t) ≫ F.map (S.π s) ≫ (n s).hom := by
    rw [Category.assoc, Category.assoc, ← G.map_comp, S'.ι_π, ← h, ← S.ι_π, F.map_comp, F.map_comp]
    simp only [Category.assoc]
  rw [hom, Preadditive.sum_comp, Finset.sum_congr rfl fun t _ => e t, ← Preadditive.sum_comp,
    ← F.map_sum, S.total, F.map_id, Category.id_comp]

/-- Splittings of isomorphic matrices are isomorphic. -/
def iso [F.Additive] [G.Additive] : F.obj S.obj ≅ G.obj S'.obj where
  hom := S.hom S' F G σ n
  inv := S.inv S' F G σ n
  hom_inv_id := by
    have e (s : I) : S.hom S' F G σ n ≫ G.map (S'.π (σ s)) ≫ (n s).inv ≫ F.map (S.ι s) =
        F.map (S.π s ≫ S.ι s) := by
      rw [← Category.assoc, S.hom_map_π S' F G σ h, Category.assoc, Iso.hom_inv_id_assoc,
        F.map_comp]
    rw [inv, Preadditive.comp_sum, Finset.sum_congr rfl fun s _ => e s, ← F.map_sum, S.total,
      F.map_id]
  inv_hom_id := by
    have e (s : I) : (G.map (S'.π (σ s)) ≫ (n s).inv ≫ F.map (S.ι s)) ≫ S.hom S' F G σ n =
        G.map (S'.π (σ s) ≫ S'.ι (σ s)) := by
      rw [Category.assoc, Category.assoc, S.map_ι_hom S' F G σ h, Iso.inv_hom_id_assoc, G.map_comp]
    rw [inv, Preadditive.sum_comp, Finset.sum_congr rfl fun s _ => e s, ← G.map_sum,
      Equiv.sum_comp σ fun t => S'.π t ≫ S'.ι t, S'.total, G.map_id]

end Iso

/-- Morphisms from a splitting are determined by their composites with the morphisms to it. -/
theorem map_ι_ext {E : Type*} [Category* E] [Preadditive E] {a : I → C} {m : ∀ s t, a s ⟶ a t}
    (S : MatrixSplitting m) (F : C ⥤ E) [F.Additive] {X : E} {f g : F.obj S.obj ⟶ X}
    (h : ∀ s, F.map (S.ι s) ≫ f = F.map (S.ι s) ≫ g) : f = g := by
  have e (f : F.obj S.obj ⟶ X) : f = ∑ s, F.map (S.π s) ≫ F.map (S.ι s) ≫ f := by
    simp only [← F.map_comp_assoc, ← Preadditive.sum_comp, ← F.map_sum, S.total, F.map_id,
      Category.id_comp]
  rw [e f, e g]
  exact Finset.sum_congr rfl fun s _ => by rw [h]

end MatrixSplitting

open scoped Classical in
/-- Biproducts are the splittings of identity matrices. -/
theorem hasBiproduct_iff_nonempty_matrixSplitting (a : I → C) : HasBiproduct a ↔
    Nonempty (MatrixSplitting fun s t : I =>
      if h : s = t then eqToHom (congrArg a h) else 0) := by
  constructor
  · intro h
    exact ⟨⟨⨁ a, biproduct.ι a, biproduct.π a, fun s t => biproduct.ι_π a s t,
      IsBilimit.total (biproduct.isBilimit a)⟩⟩
  · rintro ⟨S⟩
    exact hasBiproduct_of_total ⟨S.obj, S.π, S.ι, fun s t => S.ι_π s t⟩ S.total

/-- Splittings of idempotents are the splittings of matrices with one entry. -/
theorem exists_split_iff_nonempty_matrixSplitting {X : C} (p : X ⟶ X) :
    (∃ (Y : C) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = p) ↔
      Nonempty (MatrixSplitting fun _ _ : Unit => p) := by
  constructor
  · rintro ⟨Y, i, e, h, h'⟩
    exact ⟨⟨Y, fun _ => e, fun _ => i, fun _ _ => h', by simpa using h⟩⟩
  · rintro ⟨S⟩
    exact ⟨S.obj, S.π (), S.ι (), by simpa using S.total, S.ι_π () ()⟩

end FurtherProofs
