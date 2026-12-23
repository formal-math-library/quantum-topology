/-
Complexes of webs as complexes in the category of webs.
-/
import Canon.FoamCategories.FoamComplex

/-!
# Complexes of webs as complexes in the category of webs

## Main results

* `FoamCat.isWebComplex_iff_exists_iso`: a complex of sums of webs in the category with images of
  idempotents is a bounded complex in the category of sums of webs.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace FoamCat

/-- A complex whose terms come from a full subcategory comes from a complex there. -/
theorem exists_iso_mapHomologicalComplex {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex D c) (h : ∀ i, ∃ W : C, Nonempty (F.obj W ≅ K.X i)) :
    ∃ L : HomologicalComplex C c, Nonempty ((F.mapHomologicalComplex c).obj L ≅ K) := by
  choose W e using h
  let φ (i : ι) : F.obj (W i) ≅ K.X i := (e i).some
  refine ⟨⟨W, fun i j => F.preimage ((φ i).hom ≫ K.d i j ≫ (φ j).inv),
    fun i j hij => F.map_injective ?_, fun i j k _ _ => F.map_injective ?_⟩,
      ⟨HomologicalComplex.Hom.isoOfComponents φ fun i j _ => ?_⟩⟩
  · rw [F.map_preimage, K.shape i j hij, zero_comp, comp_zero, F.map_zero]
  · simp
  · show (φ i).hom ≫ K.d i j = F.map (F.preimage _) ≫ (φ j).hom
    simp

variable {k : Type u} [CommRing k] {n : ℕ}

/-- **A complex of sums of webs** is, up to isomorphism, a bounded complex in the category of the
sums of webs and foams of degree zero. -/
theorem isWebComplex_iff_exists_iso {a b : NFoam k n}
    (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) :
    IsWebComplex K ↔ ∃ L : CochainComplex (a ⟶ b) ℤ, {i | ¬ IsZero (L.X i)}.Finite ∧
      Nonempty (((Idempotents.toKaroubi (a ⟶ b)).mapHomologicalComplex _).obj L ≅ K) := by
  have h0 (W : a ⟶ b) : IsZero ((Idempotents.toKaroubi (a ⟶ b)).obj W) ↔ IsZero W :=
    ⟨fun h => (IsZero.iff_id_eq_zero _).2 ((Idempotents.toKaroubi (a ⟶ b)).map_injective
      (h.eq_of_src _ _)), (Idempotents.toKaroubi (a ⟶ b)).map_isZero⟩
  refine ⟨fun h => ?_, fun ⟨L, hL, ⟨e⟩⟩ => ⟨hL.subset fun i hi h => hi ?_, fun i =>
    ⟨L.X i, ⟨HomologicalComplex.Hom.isoApp e i⟩⟩⟩⟩
  · obtain ⟨L, ⟨e⟩⟩ :=
      exists_iso_mapHomologicalComplex (Idempotents.toKaroubi (a ⟶ b)) K h.exists_iso
    exact ⟨L, h.finite.subset fun i hi h => hi ((h0 _).1
      (h.of_iso (HomologicalComplex.Hom.isoApp e i))), ⟨e⟩⟩
  · exact ((h0 _).2 h).of_iso (HomologicalComplex.Hom.isoApp e i).symm

end FoamCat
