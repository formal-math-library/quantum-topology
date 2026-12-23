/-
The simplices of the nerve of a categorical group are pseudofunctors.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PullbackFunctoriality
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Boundary
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Simplices of the nerve as pseudofunctors

A categorical group `K` is a bicategory with one object.  A pseudofunctor to it from an ordered set
has an object of `K` on every edge, and its compositors are the triangles of a simplex of the nerve
of `K`.  Every simplex comes from exactly one pseudofunctor, because the isomorphisms that compare
the identities are fixed by their equations.

## Main results

* `FurtherNotions.CategoricalGroupNerve.bijective_ofPseudofunctor`: simplices are pseudofunctors.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory FurtherTheory.FourthInvariant

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

section Equations

variable {A B C AB BC ABC E : K}

theorem whiskerRight_inv_comp_inv {s : AB ≅ A ⊗ B} {t : BC ≅ B ⊗ C} {x : ABC ≅ AB ⊗ C}
    {y : ABC ≅ A ⊗ BC}
    (h : 𝟙 ABC = x.hom ≫ s.hom ▷ C ≫ (α_ A B C).hom ≫ A ◁ t.inv ≫ y.inv) :
    s.inv ▷ C ≫ x.inv = (α_ A B C).hom ≫ A ◁ t.inv ≫ y.inv := by
  rw [← cancel_epi (s.hom ▷ C), ← cancel_epi x.hom, ← h]
  simp

theorem inv_comp_hom_unit {m : E ≅ E ⊗ E} {ε : E ≅ 𝟙_ K}
    (h : 𝟙 E = m.hom ≫ ε.hom ▷ E ≫ (λ_ E).hom) :
    m.inv ≫ ε.hom = (ε.hom ⊗ₘ ε.hom) ≫ (λ_ (𝟙_ K)).hom := by
  rw [show m.inv = ε.hom ▷ E ≫ (λ_ E).hom by rw [← cancel_epi m.hom, ← h, m.hom_inv_id],
    MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]

theorem inv_comp_inv_whiskerRight {s : A ⊗ B ⟶ AB} [IsIso s] {t : B ⊗ C ⟶ BC} {x : AB ⊗ C ⟶ ABC}
    [IsIso x] {y : A ⊗ BC ⟶ ABC} (h : s ▷ C ≫ x = (α_ A B C).hom ≫ A ◁ t ≫ y) :
    inv x ≫ inv s ▷ C ≫ (α_ A B C).hom ≫ A ◁ t ≫ y = 𝟙 ABC := by
  simp [← h]

end Equations

variable [IsCategoricalGroup K]

/-- The isomorphism with the unit is fixed by its equation. -/
theorem eq_of_comp_whiskerRight_eq {E : K} {m : E ≅ E ⊗ E} {ε ε' : E ≅ 𝟙_ K}
    (h : m.hom ≫ ε.hom ▷ E ≫ (λ_ E).hom = m.hom ≫ ε'.hom ▷ E ≫ (λ_ E).hom) : ε = ε' := by
  rw [cancel_epi, cancel_mono] at h
  exact Iso.ext ((tensorRight E).map_injective h)

variable {ι : Type} [Preorder ι]

/-- The simplex of a pseudofunctor from an ordered set to the bicategory with one object that `K`
is: its edges are the values of the pseudofunctor, and its triangles are the compositors. -/
def ofPseudofunctor (F : Pseudofunctor (LocallyDiscrete ι) (MonoidalSingleObj K)) :
    Simplex K ι where
  edge i j h := F.map (homOfLE h).toLoc
  triangle p q := (F.mapComp (homOfLE p).toLoc (homOfLE q).toLoc).inv
  triangle_assoc p q r := by
    have h : F.map₂ (Bicategory.associator (homOfLE p).toLoc (homOfLE q).toLoc
        (homOfLE r).toLoc).hom = 𝟙 (F.map (homOfLE (p.trans (q.trans r))).toLoc) :=
      (congrArg F.map₂ (Subsingleton.elim _ (𝟙 _))).trans (F.map₂_id _)
    exact whiskerRight_inv_comp_inv (K := K) (x := F.mapComp (homOfLE (p.trans q)).toLoc _)
      (y := F.mapComp _ (homOfLE (q.trans r)).toLoc) (h.symm.trans (F.map₂_associator _ _ _))
  exists_unit i :=
    ⟨F.mapId ⟨i⟩, inv_comp_hom_unit (K := K) (m := F.mapComp _ _) (ε := F.mapId _)
      (((congrArg F.map₂ (Subsingleton.elim _ (𝟙 _))).trans (F.map₂_id _)).symm.trans
        (F.map₂_left_unitor (𝟙 (LocallyDiscrete.mk i))))⟩

theorem ofPseudofunctor_injective : Function.Injective (ofPseudofunctor (K := K) (ι := ι)) := by
  intro F G h
  have he : (ofPseudofunctor F).edge = (ofPseudofunctor G).edge := congrArg Simplex.edge h
  have ht {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
      HEq ((ofPseudofunctor F).triangle p q) ((ofPseudofunctor G).triangle p q) := by rw [h]
  obtain ⟨⟨⟨⟨o, m⟩, m₂⟩, h₁, _⟩, e, c, _, _, _, l, _⟩ := F
  obtain ⟨⟨⟨⟨o', m'⟩, m₂'⟩, h₁', _⟩, e', c', _, _, _, l', _⟩ := G
  obtain rfl : o = o' := funext fun _ => rfl
  obtain rfl : @m = @m' := by
    funext i j f
    exact congrFun (congrFun (congrFun he i.as) j.as) (leOfHom f.as)
  obtain rfl : @m₂ = @m₂' := by
    funext i j f g η
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 _)]
    exact (h₁ _).trans (h₁' _).symm
  obtain rfl : @c = @c' := by
    funext i j k f g
    exact Iso.ext_inv (eq_of_heq (ht (leOfHom f.as) (leOfHom g.as)))
  obtain rfl : e = e' := funext fun i =>
    eq_of_comp_whiskerRight_eq (K := K) (m := c (𝟙 i) (𝟙 i)) (ε := e i) (ε' := e' i)
      ((l (𝟙 i)).symm.trans (l' (𝟙 i)))
  rfl

/-- **The simplices of the nerve are the pseudofunctors** from the ordered set of the vertices to
the bicategory with one object that the categorical group `K` is. -/
theorem bijective_ofPseudofunctor : Function.Bijective (ofPseudofunctor :
    Pseudofunctor (LocallyDiscrete ι) (MonoidalSingleObj K) → Simplex K ι) := by
  refine ⟨ofPseudofunctor_injective, fun x => ?_⟩
  choose ε hε using exists_unitEdge x
  refine ⟨LocallyDiscrete.mkPseudofunctor (B₀ := ι) (fun _ => MonoidalSingleObj.star K)
    (fun f => x.edge _ _ (leOfHom f)) (fun i => ε i)
    (fun f g => (asIso (x.triangle (leOfHom f) (leOfHom g))).symm) (fun f g h => ?_) (fun f => ?_)
    fun f => ?_, Simplex.ext_triangle rfl fun _ _ => HEq.rfl⟩
  · exact (inv_comp_inv_whiskerRight (K := K)
      (x.triangle_assoc (leOfHom f) (leOfHom g) (leOfHom h))).trans (eqToHom_refl _ _).symm
  · exact ((congrArg (inv (x.triangle le_rfl (leOfHom f)) ≫ ·)
      (triangle_eq_unitEdgeLeft (hε _) (leOfHom f)).symm).trans
        (IsIso.inv_hom_id _)).trans (eqToHom_refl _ _).symm
  · exact ((congrArg (inv (x.triangle (leOfHom f) le_rfl) ≫ ·)
      (triangle_eq_unitEdgeRight (hε _) (leOfHom f)).symm).trans
        (IsIso.inv_hom_id _)).trans (eqToHom_refl _ _).symm

end FurtherNotions.CategoricalGroupNerve
