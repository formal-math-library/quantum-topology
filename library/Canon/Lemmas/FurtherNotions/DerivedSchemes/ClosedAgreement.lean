import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SeparatedPairs
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ClosedDiagonal
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack

/-!
# Closed diagonals and ideals of agreement

If the diagonal of the prestack of a functor is a closed immersion, then two elements over an
algebra agree exactly where an ideal vanishes.  Two copies of the spectrum of a domain, glued along
an open, have no such diagonal: they agree over the fractions.

## Main results

* `FurtherNotions.exists_ideal_map_eq_iff`
* `FurtherNotions.not_isAffineMorphismWith_diagonal_doubledPrestack`
-/

universe u

open CategoryTheory Simplicial Opposite Limits AlgebraicGeometry SSet InfinityCat

noncomputable section

namespace FurtherNotions

open DerivedGeometry

variable {k : Type u} [CommRing k]

section Elements

variable {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

/-- Edges between points over discrete animated algebras take elements to elements. -/
theorem map_value {x y : DiscretePoint (elementsPrestack F).proj} (e : Edge x.pt y.pt) :
    F.map (DiscretePoint.hom e) (value x) = value y := by
  rw [DiscretePoint.hom, value, ← Functor.map_comp_apply, Iso.hom_inv_id_assoc]
  exact map_elementAt_value e

/-- A map of algebras taking the element of a point to another element is that of an edge. -/
theorem exists_edge_hom_eq {x : DiscretePoint (elementsPrestack F).proj} {S : CommAlgCat.{u} k}
    {c : F.obj S} {φ : x.R ⟶ S} (h : F.map φ (value x) = c) :
    ∃ e : Edge x.pt (classicalPoint c).pt,
      DiscretePoint.hom (y := classicalPoint c) e = φ := by
  obtain rfl : F.map (x.ringIso.hom ≫ φ) (elementAt x.pt) = c :=
    (Functor.map_comp_apply F _ _ _).trans h
  obtain ⟨e, he⟩ := exists_edge_classicalPoint x.pt (x.ringIso.hom ≫ φ)
  exact ⟨e, (Iso.inv_comp_eq _).2 he⟩

variable (h : IsAffineMorphismWith
  ((fibreProduct (elementsPrestack F).proj (elementsPrestack F).proj).ι ≫
    CartesianMonoidalCategory.fst _ _ ≫ (elementsPrestack F).proj) (surjections k)
  (diagonal (elementsPrestack F).proj))
include h

/-- **With a closed diagonal, elements agree exactly where an ideal vanishes.** -/
theorem exists_ideal_value (x : DiscretePoint (elementsPrestack F).proj)
    {y : (elementsPrestack F).points _⦋0⦌}
    (hy : (elementsPrestack F).proj.app _ y = discreteVertex x.R) :
    ∃ I : Ideal x.R, ∀ (S : CommAlgCat.{u} k) (φ : x.R ⟶ S),
      F.map φ (value x) = F.map φ (value ⟨y, x.R, hy⟩) ↔ I ≤ RingHom.ker φ.hom := by
  obtain ⟨I, hI, hI'⟩ := DiscretePoint.exists_ideal_of_diagonal (elementsPrestack F).property h x hy
  refine ⟨I, fun S φ ↦ ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := exists_edge_hom_eq hφ
    obtain ⟨b, hb⟩ := exists_edge_hom_eq (x := ⟨y, x.R, hy⟩) (φ := φ) rfl
    exact (hI (classicalPoint _) a b (ha.trans hb.symm)).trans_eq
      (congrArg (fun m : x.R ⟶ S ↦ RingHom.ker m.hom) ha)
  · obtain ⟨z, hz, a, b, ha, hb⟩ := hI' φ hφ
    have e₀ := map_value (y := ⟨z, _, hz⟩) a
    have e₁ := map_value (x := ⟨y, x.R, hy⟩) (y := ⟨z, _, hz⟩) b
    rw [ha] at e₀
    rw [hb] at e₁
    exact e₀.trans e₁.symm

/-- **With a closed diagonal, elements over an algebra agree exactly where an ideal vanishes.** -/
theorem exists_ideal_map_eq_iff {R : CommAlgCat.{u} k} (b c : F.obj R) :
    ∃ I : Ideal R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      F.map φ b = F.map φ c ↔ I ≤ RingHom.ker φ.hom := by
  obtain ⟨I, hI⟩ := exists_ideal_value h (classicalPoint b) (classicalPoint c).over
  refine ⟨I, fun S φ ↦ Iff.trans ?_ (hI S φ)⟩
  exact Eq.congr (congrArg (F.map φ) (value_classicalPoint b).symm)
    (congrArg (F.map φ) (value_classicalPoint c).symm)

end Elements

/-- **With a closed part of a domain doubled, the diagonal is no closed immersion.** -/
theorem not_isAffineMorphismWith_diagonal_doubledPrestack [IsDomain k]
    {U : (Spec (CommRingCat.of k)).Opens} {x : k} (hx : x ≠ 0) (hX : PrimeSpectrum.basicOpen x ≤ U)
    (hU : U ≠ ⊤) : ¬ IsAffineMorphismWith
      ((fibreProduct (doubledPrestack U).proj (doubledPrestack U).proj).ι ≫
        CartesianMonoidalCategory.fst _ _ ≫ (doubledPrestack U).proj) (surjections k)
      (diagonal (doubledPrestack U).proj) := fun h ↦ by
  obtain ⟨I, hI⟩ := exists_ideal_map_eq_iff h (sectionPoint (firstCopy U) (CommAlgCat.of k k))
    (sectionPoint (secondCopy U) (CommAlgCat.of k k))
  have hinj := FaithfulSMul.algebraMap_injective k (FractionRing k)
  have hK := (hI (CommAlgCat.of k (FractionRing k)) (CommAlgCat.ofHom (Algebra.ofId k _))).1 (by
    rw [map_sectionPoint, map_sectionPoint]
    exact sectionPoint_copies_eq_of_isUnit U hX _ (IsUnit.mk0 (algebraMap k (FractionRing k) x)
      fun h ↦ hx (hinj (h.trans (map_zero _).symm))))
  refine sectionPoint_copies_ne hU ?_
  have := (hI _ (𝟙 _)).2 fun y hy ↦ hinj ((hK hy).trans (map_zero _).symm)
  rwa [map_sectionPoint, map_sectionPoint] at this

end FurtherNotions

end
