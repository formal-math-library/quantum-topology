/-
Complexes of satellites: the inclusion of Bar-Natan's homotopy category and the functors applied
term by term.
-/
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Mathlib.Algebra.Homology.Single

/-!
# Complexes of satellites and Bar-Natan's homotopy category

A complex of satellites in any one degree is the same as an object of Bar-Natan's homotopy
category: that category is, up to equivalence, the full subcategory of such complexes, so an
isomorphism of such complexes of satellites is an isomorphism there. An additive functor on
Bar-Natan's homotopy category, such as Khovanov homology for links, applies term by term to
complexes of satellites and gives bounded complexes over its target, up to homotopy.

## Main results

* `KhovanovStudies.exists_fullyFaithful_inDegree`: complexes of satellites in one degree.
* `KhovanovStudies.exists_bounded_nonzero_terms`: nonzero terms in any finite set of degrees.
* `KhovanovStudies.exists_satelliteComplex_two_degrees`: terms in any two degrees at once.
* `KhovanovStudies.exists_termwise_of_additive`: additive functors applied term by term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat
open scoped ZeroObject

namespace KhovanovStudies

universe v u

/-- Placed in any one degree, objects and maps of Bar-Natan's homotopy category are those of
complexes of satellites: the inclusion is full and faithful, the term in that degree is the object
as a formal sum of one satellite, and the other terms are zero. In particular two objects are
isomorphic as complexes of satellites exactly when they are isomorphic in Bar-Natan's homotopy
category, and a nonzero object gives a nonzero complex in every degree, positive or negative. -/
theorem exists_fullyFaithful_inDegree (k : Type) [CommRing k] (n : ℕ) (d : ℤ) :
    ∃ I : TangleHomotopyCategory k n ⥤ SatelliteComplex k n, I.Full ∧ I.Faithful ∧
      (∀ M, Nonempty ((I.obj M).complex.X d ≅ (Mat_.embedding _).obj M) ∧
        ∀ p : ℤ, p ≠ d → IsZero ((I.obj M).complex.X p)) ∧
      (∀ M, IsZero (I.obj M) → IsZero M) ∧
      ∀ M N, Nonempty (I.obj M ≅ I.obj N) ↔ Nonempty (M ≅ N) := by
  let E := Mat_.embedding (TangleHomotopyCategory k n)
  let S := HomologicalComplex.single (Mat_ (TangleHomotopyCategory k n)) (ComplexShape.up ℤ) d
  let Q := HomotopyCategory.quotient (Mat_ (TangleHomotopyCategory k n)) (ComplexShape.up ℤ)
  let I : TangleHomotopyCategory k n ⥤ SatelliteComplex k n :=
    ObjectProperty.lift _ (E ⋙ S ⋙ Q) fun M => (Set.finite_singleton d).subset fun p hp =>
      not_not.1 fun h => hp (HomologicalComplex.isZero_single_obj_X _ d (E.obj M) p h)
  have : I.Full := by
    refine ⟨fun {M N} φ => ?_⟩
    obtain ⟨g, hg⟩ := Q.map_surjective φ.hom
    obtain ⟨a, ha⟩ := S.map_surjective g
    obtain ⟨f, hf⟩ := E.map_surjective a
    exact ⟨f, InducedCategory.hom_ext (by rw [← hg, ← ha, ← hf]; rfl)⟩
  have : I.Faithful := by
    refine ⟨fun {M N} f g h => E.map_injective ?_⟩
    have h' : Q.map (S.map (E.map f)) = Q.map (S.map (E.map g)) :=
      congrArg (fun m : I.obj M ⟶ I.obj N => m.hom) h
    have hH := (HomotopyCategory.homotopyOfEq _ _ h').comm d
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (d - 1) d from sub_add_cancel d 1)] at hH
    simp only [HomologicalComplex.single_obj_d, zero_comp, comp_zero, zero_add, S,
      HomologicalComplex.single_map_f_self] at hH
    simpa using hH
  refine ⟨I, ‹_›, ‹_›, fun M => ⟨⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) d _⟩,
    fun p hp => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) d _ p hp⟩,
    fun M hM => ?_, fun _ _ => ⟨fun ⟨e⟩ => ⟨I.preimageIso e⟩, fun ⟨e⟩ => ⟨I.mapIso e⟩⟩⟩
  rw [IsZero.iff_id_eq_zero]
  exact I.map_injective (hM.eq_of_src _ _)

/-- A nonzero object gives, for each finite set of degrees, a bounded complex whose nonzero terms
are exactly those in these degrees. With `V` the annular category this is a complex of colours,
with formal sums over Bar-Natan's homotopy category one of satellites. -/
theorem exists_bounded_nonzero_terms {V : Type u} [Category.{v} V] [Preadditive V]
    [HasZeroObject V] {M : V} (hM : ¬ IsZero M) (S : Finset ℤ) :
    ∃ X : BoundedHomotopyCategory V, ∀ p : ℤ, ¬ IsZero (X.obj.as.X p) ↔ p ∈ S := by
  classical
  let C : CochainComplex V ℤ :=
    { X := fun p => if p ∈ S then M else 0
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => zero_comp }
  have hC : ∀ p : ℤ, ¬ IsZero (C.X p) ↔ p ∈ S := fun p => by
    change ¬ IsZero (if p ∈ S then M else 0) ↔ _
    by_cases h : p ∈ S
    · simp [h, hM]
    · simp [h, isZero_zero V]
  exact ⟨⟨⟨C⟩, S.finite_toSet.subset fun p hp => (hC p).1 hp⟩, hC⟩

/-- A nonzero object of Bar-Natan's homotopy category gives a complex of satellites that has
nonzero terms in any two given degrees at once. -/
theorem exists_satelliteComplex_two_degrees (k : Type) [CommRing k] (n : ℕ) (a b : ℤ)
    {M : TangleHomotopyCategory k n} (hM : ¬ IsZero M) :
    ∃ X : SatelliteComplex k n, ¬ IsZero (X.complex.X a) ∧ ¬ IsZero (X.complex.X b) := by
  have hE : ¬ IsZero ((Mat_.embedding _).obj M) := fun h => hM (by
    rw [IsZero.iff_id_eq_zero]
    exact (Mat_.embedding _).map_injective (h.eq_of_src _ _))
  obtain ⟨X, hX⟩ := exists_bounded_nonzero_terms hE {a, b}
  exact ⟨X, (hX a).2 (Finset.mem_insert_self a {b}),
    (hX b).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- An additive functor out of Bar-Natan's homotopy category, such as Khovanov homology for
links, applied term by term, takes complexes of satellites to bounded complexes over its target,
up to homotopy: the term in each degree is the direct sum of the values at the satellites there. -/
theorem exists_termwise_of_additive {k : Type} [CommRing k] {n : ℕ} {V : Type 1}
    [Category.{0} V] [Preadditive V] [HasFiniteBiproducts V]
    (F : TangleHomotopyCategory k n ⥤ V) [F.Additive] :
    ∃ G : SatelliteComplex k n ⥤ BoundedHomotopyCategory V,
      ∀ (X : SatelliteComplex k n) (p : ℤ),
        Nonempty ((G.obj X).obj.as.X p ≅ ⨁ fun i => F.obj ((X.complex.X p).X i)) := by
  let G : SatelliteComplex k n ⥤ HomotopyCategory V (ComplexShape.up ℤ) :=
    ObjectProperty.ι (fun M : HomotopyCategory (Mat_ (TangleHomotopyCategory k n))
        (ComplexShape.up ℤ) => M.as.IsBounded) ⋙
      (Mat_.lift F).mapHomotopyCategory (ComplexShape.up ℤ)
  have hG : ∀ (X : SatelliteComplex k n) (p : ℤ),
      (G.obj X).as.X p = (Mat_.lift F).obj (X.complex.X p) := fun _ _ => rfl
  exact ⟨ObjectProperty.lift _ G fun X => Set.Finite.subset X.property
      fun p hp (h : IsZero (X.obj.as.X p)) => hp (by rw [hG]; exact (Mat_.lift F).map_isZero h),
    fun _ _ => ⟨Iso.refl _⟩⟩

end KhovanovStudies

end
