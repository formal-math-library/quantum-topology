/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFamilies

/-!
# Triangles of families of objects

Arrows between families of objects form a triangle if their classes do in the homotopy category of
the pointwise structure.

## Main results

* `InfinityCat.Operators.nonempty_compStruct_of_familyClass`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
  {a b c : ((ihom K).obj (underlying C.proj : SSet.{u})) _⦋0⦌}

/-- The class of an arrow between families of objects. -/
abbrev familyClass (f : Edge a b) := edgeClass (pointwise C K) (f.map (underlyingFamilies C K))

/-- The class determines the arrow up to homotopy. -/
theorem homMk_eq_of_familyClass {f g : Edge a b} (h : familyClass f = familyClass g) :
    HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk g.toTruncated := by
  let D := pointwise C K
  let F : SSet.{u} := fibre D.proj (NFin.pt 1)
  let i : (ihom K).obj (underlying C.proj : SSet.{u}) ⟶ F :=
    Subcomplex.lift (underlyingFamilies C K)
      (range_le_fibre _ _ _ (underlyingFamilies_comp_proj C K))
  have hi : i ≫ (fibre D.proj (NFin.pt 1)).ι = underlyingFamilies C K := Subcomplex.lift_ι _ _
  obtain ⟨j, hj⟩ := exists_comp_underlyingFamilies C K (fibre D.proj (NFin.pt 1)).ι
    (fibre_ι_comp _ _)
  have hij : i ≫ j = 𝟙 _ := by
    rw [← cancel_mono (underlyingFamilies C K), Category.assoc, hj, hi, Category.id_comp]
  have key : HomotopyCategory.homMk (f.map i).toTruncated =
      HomotopyCategory.homMk (g.map i).toTruncated := homMk_fibre_eq (C := D) h
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre_proj C _
  have : Quasicategory F := quasicategory_fibre_proj D _
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (f.map i) (Edge.id _) (g.map i)).2
    (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans key)
  have e (v : ((ihom K).obj (underlying C.proj : SSet.{u})) _⦋0⦌) : j.app _ (i.app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hij _) v
  have e₁ (v : ((ihom K).obj (underlying C.proj : SSet.{u})) _⦋1⦌) : j.app _ (i.app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hij _) v
  have t : Edge.CompStruct f (Edge.id b) g := Edge.CompStruct.mk (j.app _ s.simplex)
    ((δ_naturality_apply j 2 _).symm.trans ((congrArg _ s.d₂).trans (e₁ _)))
    ((δ_naturality_apply j 0 _).symm.trans ((congrArg _ s.d₀).trans
      ((σ_naturality_apply j 0 _).trans (congrArg _ (e b)))))
    ((δ_naturality_apply j 1 _).symm.trans ((congrArg _ s.d₁).trans (e₁ _)))
  exact (((congrArg (HomotopyCategory.homMk f.toTruncated ≫ ·) (HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm).trans
    ((TwoCells.nonempty_compStruct_iff f (Edge.id b) g).1 ⟨t⟩)

/-- **Classes that compose belong to a triangle.** -/
theorem nonempty_compStruct_of_familyClass {f : Edge a b} {g : Edge b c} {k : Edge a c}
    (h : familyClass f ≫ familyClass g = familyClass k) : Nonempty (Edge.CompStruct f g k) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre_proj C _
  refine (TwoCells.nonempty_compStruct_iff f g k).2 ?_
  obtain ⟨k', hk'⟩ := TwoCells.exists_homMk_eq (E := (ihom K).obj (underlying C.proj : SSet.{u}))
    (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff f g k').2 hk'.symm
  refine hk'.symm.trans (homMk_eq_of_familyClass ?_)
  exact (HomotopyCategory.homMk_comp_homMk (s.map (underlyingFamilies C K)).toTruncated).symm.trans
    h

end InfinityCat.Operators

end
