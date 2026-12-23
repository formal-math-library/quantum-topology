import Canon.Lemmas.BoxRule.SimpleBiproduct
import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Objects of a semisimple multitensor category and their classes

In a semisimple multitensor category over an algebraically closed field an object is determined
up to isomorphism by its class in the Grothendieck ring, and an isomorphism of Grothendieck rings
that maps classes of simple objects to classes of simple objects maps the class of every object
to the class of an object.

* `TensorCat.GrothendieckRing.mk_eq_sum_of_bicone`: the class of a finite direct sum.
* `TensorCat.GrothendieckRing.nonempty_iso_of_mk_eq`: objects with the same class are
  isomorphic.
* `TensorCat.GrothendieckRing.exists_mk_eq_of_image_simpleClasses`: the image of the class of an
  object under a ring homomorphism that preserves classes of simple objects is the class of an
  object.
-/

namespace TensorCat.GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u v' u'

section Bicone

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasFiniteBiproducts C]

/-- The class of the vertex of a biproduct bicone is the sum of the classes of the summands. -/
theorem mk_eq_sum_of_bicone {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) :
    (mk b.pt : GrothendieckRing C) = ∑ j, mk (S j) :=
  AdditiveOnShortExact.map_bicone (mk : C → GrothendieckRing C) (fun _ hS => mk_shortExact hS)
    b hb

end Bicone

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k in
/-- In a semisimple multitensor category over an algebraically closed field, two objects with
the same class in the Grothendieck ring are isomorphic. -/
theorem nonempty_iso_of_mk_eq {A B : C} (h : (mk A : GrothendieckRing C) = mk B) :
    Nonempty (A ≅ B) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  let X : SimpleClass C → C := fun a => a.out
  have hsurj : ∀ Z : C, Simple Z → ∃ a, Nonempty (Z ≅ X a) :=
    SimpleClass.exists_nonempty_iso_out
  obtain ⟨dA⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) X hsurj A
  obtain ⟨dB⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) X hsurj B
  refine dA.nonempty_iso_of_finrank_hom_eq dB SimpleClass.homOrthogonal_out
    (fun a f => FSymbol.exists_eq_smul_id_of_simple (k := k) (X a) f)
    (fun a => id_nonzero (X a)) fun a => ?_
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X a)
  have h1 := congrArg m h
  rw [hm, hm] at h1
  exact_mod_cast h1

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultitensor k D] [IsSemisimple D]

include k in
omit [IsAlgClosed k] [IsSemisimple C] in
/-- A ring homomorphism between the Grothendieck rings of two multitensor categories, the first
of them semisimple, that maps classes of simple objects to classes of simple objects maps the
class of every object to the class of an object. -/
theorem exists_mk_eq_of_image_simpleClasses (i : GrothendieckRing D →+* GrothendieckRing C)
    (hi : i '' simpleClasses D ⊆ simpleClasses C) (Y : D) :
    ∃ Z : C, (mk Z : GrothendieckRing C) = i (mk Y) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  have hex : ∀ j, ∃ Z : C, Simple Z ∧ (mk Z : GrothendieckRing C) = i (mk (S j)) := fun j => by
    obtain ⟨Z, hZ, h⟩ := hi (Set.mem_image_of_mem i ⟨S j, hS j, rfl⟩)
    exact ⟨Z, hZ, h.symm⟩
  choose Z _ hZmk using hex
  refine ⟨⨁ Z, ?_⟩
  rw [mk_eq_of_iso e, mk_eq_sum_of_bicone b hb, map_sum,
    mk_eq_sum_of_bicone (biproduct.bicone Z) (biproduct.isBilimit Z)]
  exact Finset.sum_congr rfl fun j _ => hZmk j

end TensorCat.GrothendieckRing
