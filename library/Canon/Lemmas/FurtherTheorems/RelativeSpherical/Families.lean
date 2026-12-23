/-
Families of simple objects in the generic degrees of a graded category.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.GenericPair
import Canon.Lemmas.FurtherTheory.RelativeModular.SemisimpleClass
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Indicator

/-!
# Families of simple objects in the generic degrees of a graded category

Let the classes of degree outside a symmetric set `X` of a graded pivotal category be semisimple
with finitely many simple objects. One object of every isomorphism class of these simple objects
makes a family of which all objects of these degrees are direct sums, and which has basic data when
those isomorphic to their duals have the second indicator `1`.

## Main results

* `FurtherTheorems.RelativeSpherical.nonempty_basicData`: basic data of such a family.
* `FurtherTheorems.RelativeSpherical.exists_family`: the family.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheory (BasicData IsSemisimpleClass)
open ModifiedTrace (IsSimple)
open RelativeModular (IsGrading)
open scoped Pointwise

universe w₁ w v u

namespace FurtherTheorems.RelativeSpherical

/-- A class of objects has a family with exactly one object of every isomorphism class. -/
theorem exists_existsUnique_iso {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    ∃ (I : Type u) (V : I → C), (∀ i, P (V i)) ∧ ∀ W, P W → ∃! i, Nonempty (W ≅ V i) := by
  let s : Setoid {V : C // P V} := (isIsomorphicSetoid C).comap Subtype.val
  refine ⟨Quotient s, fun q => q.out, fun q => q.out.2, fun W hW => ?_⟩
  have h : IsIsomorphic ((Quotient.mk s ⟨W, hW⟩).out : C) W := Quotient.mk_out (s := s) ⟨W, hW⟩
  refine ⟨Quotient.mk s ⟨W, hW⟩, h.map Iso.symm, fun q hq => ?_⟩
  rw [← q.out_eq]
  exact Quotient.sound (s := s) (hq.map Iso.symm)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {A : ObjectProperty C} (h𝒞 : IsGrading 𝒞)
  (hA : ∀ V, A V ↔ IsSimple k V ∧ ∃ g, g ∉ X ∧ 𝒞 g V)
  (hss : ∀ g, g ∉ X → IsSemisimpleClass k (𝒞 g))

section Family

variable {I : Type*} {V : I → C} (hV : ∀ i, A (V i))
  (hu : ∀ W, A W → ∃! i, Nonempty (W ≅ V i))
include h𝒞 hA hss hV hu

/-- There are no non-zero morphisms between simple objects of different isomorphism classes whose
degrees are outside `X`. -/
theorem eq_zero_of_existsUnique_iso (i j : I) (hij : i ≠ j) (f : V i ⟶ V j) : f = 0 := by
  obtain ⟨hs, g, hg, hgV⟩ := (hA _).1 (hV i)
  obtain ⟨hs', g', -, hgV'⟩ := (hA _).1 (hV j)
  rcases eq_or_ne g g' with rfl | hne
  · exact (hss g hg).eq_zero_of_isEmpty_iso _ _ hgV hgV' hs hs'
      ⟨fun e => hij ((hu _ (hV i)).unique ⟨Iso.refl _⟩ ⟨e⟩)⟩ f
  · exact h𝒞.eq_zero_of_ne hgV hgV' hne f

/-- One object of every isomorphism class of simple objects of the degrees outside a symmetric set
`X` makes a family that has basic data when its members isomorphic to their duals have the second
indicator `1`. -/
theorem nonempty_basicData [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hX : -X = X)
    (hi : ∀ i, Nonempty (V i ≅ ((V i)ᘁ : C)) → FrobeniusSchur.indicator k 2 (V i) = 1) :
    Nonempty (BasicData k V) := by
  refine (FurtherTheory.nonempty_basicData_iff (fun i => ((hA _).1 (hV i)).1)
    (eq_zero_of_existsUnique_iso h𝒞 hA hss hV hu) fun i => ?_).2 fun i ⟨u⟩ =>
      ⟨u, (pairing_eq_iff_indicator ((hA _).1 (hV i)).1 u).2 (hi i ⟨u⟩)⟩
  obtain ⟨hs, g, hg, hgV⟩ := (hA _).1 (hV i)
  have hg' : -g ∉ X := fun h => hg (by rw [← hX]; simpa using h)
  have hs' : IsSimple k ((V i)ᘁ : C) :=
    ⟨smul_left_injective k (Pivotal.id_ne_zero_dual (V i) _ hs.id_ne_zero), fun f =>
      (Pivotal.scalarEnd_dual (V i) ((V i)ᘁ : C) (fun f => (hs.2 f).imp fun _ hc => hc.symm)
        f).imp fun _ hc => hc.symm⟩
  obtain ⟨j, ⟨e⟩, -⟩ := hu _ ((hA _).2 ⟨hs', -g, hg', h𝒞.rightDual_mem hgV⟩)
  obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso e.symm
  exact ⟨j, ⟨w⟩⟩

end Family

include h𝒞 hA hss in
/-- In a graded category whose classes of degree outside a set `X` are semisimple with finitely many
simple objects, there are simple objects `V i` of these degrees without non-zero morphisms between
different ones, such that every object of such a degree is a direct sum of finitely many of them. -/
theorem exists_family (hfin : ∀ g, g ∉ X → ∃ (n : ℕ) (S : Fin n → C),
      ∀ V : C, 𝒞 g V → IsSimple k V → ∃ i, Nonempty (V ≅ S i)) :
    ∃ (I : Type u) (V : I → C), (∀ i, A (V i)) ∧ (∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) ∧
      ∀ g, g ∉ X → {i | 𝒞 g (V i)}.Finite ∧ ∀ W : C, 𝒞 g W →
        ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
          b.pt = W ∧ Nonempty b.IsBilimit := by
  obtain ⟨I, V, hV, hu⟩ := exists_existsUnique_iso A
  refine ⟨I, V, hV, eq_zero_of_existsUnique_iso h𝒞 hA hss hV hu,
    fun g hg => ⟨?_, fun W hW => ?_⟩⟩
  · obtain ⟨n, S, hS⟩ := hfin g hg
    choose j hj using fun i : {i | 𝒞 g (V i)} => hS (V i) i.2 ((hA _).1 (hV i)).1
    refine Set.finite_coe_iff.1 (Finite.of_injective j fun i i' hii => Subtype.ext ?_)
    exact (hu _ (hV i)).unique ⟨Iso.refl _⟩ ⟨(hj i).some ≪≫ eqToIso (by rw [hii]) ≪≫
      (hj i').some.symm⟩
  · obtain ⟨n, S, b, hb, ⟨hl⟩, hS⟩ := (hss g hg).exists_bicone W hW
    choose j hj using fun q => (hu (S q) ((hA _).2 ⟨(hS q).2, g, hg, (hS q).1⟩)).exists
    have hjg (q) : 𝒞 g (V (j q)) := by
      obtain ⟨-, g', -, hg'⟩ := (hA _).1 (hV (j q))
      by_contra hne
      refine (hS q).2.id_ne_zero ?_
      rw [← (hj q).some.hom_inv_id, h𝒞.eq_zero_of_ne (hS q).1 hg' (fun h => hne (h ▸ hg'))
        (hj q).some.hom, zero_comp]
    refine ⟨n, fun q => ⟨j q, hjg q⟩,
      { pt := b.pt
        π := fun q => b.π q ≫ (hj q).some.hom
        ι := fun q => (hj q).some.inv ≫ b.ι q
        ι_π := fun q q' => ?_ }, hb, ⟨isBilimitOfTotal _ ?_⟩⟩
    · rcases eq_or_ne q q' with rfl | hne
      · simp
      · simp [hne]
    · simpa using IsBilimit.total hl

end FurtherTheorems.RelativeSpherical
