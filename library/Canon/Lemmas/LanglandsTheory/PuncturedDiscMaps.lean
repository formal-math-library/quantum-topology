import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# Maps of punctured discs as inclusions

Over a field points are equal or apart.  So a map of algebras to a field is a map of punctured discs
exactly when the disc of the target lies over that of the source and its punctured part over the
punctured part.  Every map of punctured discs is a change of algebra followed by such an inclusion.

## Main results

* `LanglandsTheory.exists_hom_iff_mem`: the maps to a field in terms of the points.
* `LanglandsTheory.exists_hom_iff_le`: the maps to a field are the inclusions of punctured discs.
* `LanglandsTheory.exists_baseChange_comp`: every map is a change of algebra and an inclusion.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K]
  [Algebra k K]

/-- A point with values in a field is off the graphs of a finite set of points when it is none of
them. -/
theorem liesOffGraphs_iff_notMem (s : Finset (testScheme (CommAlgCat.of k K) ⟶ X))
    (p : testScheme (CommAlgCat.of k K) ⟶ X) :
    LiesOffGraphs (fun q : {q // q ∈ s} => q.1.left) (𝟙 _) p.left ↔ p ∉ s := by
  have : IsIso ((Spec (.of K)).fromSpecResidueField default) := by
    have : IsClosedImmersion ((Spec (.of K)).fromSpecResidueField default) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (.of K)).fromSpecResidueField default) :=
      ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  have : Subsingleton (testScheme (CommAlgCat.of k K)).left :=
    inferInstanceAs (Subsingleton (Spec (.of K)))
  constructor
  · intro h hp
    refine h (default : Spec (.of K)) ⟨p, hp⟩ ?_
    rw [Category.id_comp]
  · intro h t q e
    obtain rfl : t = (default : Spec (.of K)) := Subsingleton.elim _ _
    rw [Category.id_comp] at e
    have : p = q.1 := Over.OverMorphism.ext
      ((cancel_epi ((Spec (.of K)).fromSpecResidueField default)).1 e)
    exact h (this ▸ q.2)

/-- A value of a point of a tuple comes from the first neighbourhood of the graphs. -/
theorem exists_neighbourhood_eq [IsProper X.hom] {S : Over (Spec (CommRingCat.of k))} {ι : Type*}
    [Fintype ι] (x : ι → (S ⟶ X)) (i : ι) (u : S.left) :
    ∃ z, (graphsIdeal x ^ (0 + 1)).subschemeι z =
      (pullback.lift (x i).left (𝟙 _) (by simp) : S.left ⟶ pullback X.hom S.hom) u := by
  refine Set.mem_range.1 ?_
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ,
    support_graphsIdeal]
  exact Set.mem_iUnion.2 ⟨i, u, rfl⟩

variable (D : PuncturedDiscData X) {s t : Finset (testScheme (CommAlgCat.of k K) ⟶ X)}
  (hts : t ⊆ s) (f : D.algebra ⟶ CommAlgCat.of k K)

/-- **Maps of punctured discs to a field**: every point comes from one of the source, and a
punctured point that goes to a point of the target goes to a punctured one. -/
theorem exists_hom_iff_mem :
    (∃ g : D ⟶ ⟨CommAlgCat.of k K, s, t, hts⟩, g.map = f) ↔
      (∀ q ∈ s, ∃ p ∈ D.points, testHom f ≫ p = q) ∧
        ∀ p ∈ D.punctured, testHom f ≫ p ∈ s → testHom f ≫ p ∈ t := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.exists_eq, fun p hp hs => (g.mem_punctured p hp).resolve_right fun h =>
      (liesOffGraphs_iff_notMem s _).1 h hs⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨f, h, fun p hp => ?_⟩, rfl⟩
    by_cases hs : testHom f ≫ p ∈ s
    · exact Or.inl (h' p hp hs)
    · exact Or.inr ((liesOffGraphs_iff_notMem s _).2 hs)

/-- **Maps of punctured discs to a field are inclusions**: the disc of the target maps to that of
the source, and its punctured part to the punctured part. -/
theorem exists_hom_iff_le [IsProper X.hom] :
    (∃ g : D ⟶ ⟨CommAlgCat.of k K, s, t, hts⟩, g.map = f) ↔
      ∃ h : IsSubtuple (testHom f) D.tuple (Subtype.val : {q // q ∈ s} → _),
        puncturedAt (Subtype.val : {q // q ∈ s} → _) {q | q.1 ∈ t} ≤
          Spec.map h.discMap ⁻¹ᵁ puncturedAt D.tuple D.puncturedLabels := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨PuncturedDiscData.isSubtuple g, PuncturedDiscData.puncturedAt_le g⟩
  · rintro ⟨h, hle⟩
    refine (exists_hom_iff_mem D hts f).2 ⟨fun q hq => ?_, fun p hp hs => ?_⟩
    · obtain ⟨p, hp⟩ := h.2 ⟨q, hq⟩
      exact ⟨p.1, p.2, hp⟩
    · by_contra ht
      set x' : {q // q ∈ s} → (testScheme (CommAlgCat.of k K) ⟶ X) := Subtype.val with hx'
      let q : {q // q ∈ s} := ⟨testHom f ≫ p, hs⟩
      let u : (testScheme (CommAlgCat.of k K)).left := (default : Spec (.of K))
      obtain ⟨z, hz⟩ := exists_neighbourhood_eq x' q u
      have hq : neighbourhoodToDisc x' 0 z ∈ PrimeSpectrum.zeroLocus
          (pointDiscIdeal x' q : Set (discRing x')) :=
        (mem_zeroLocus_pointDiscIdeal_iff x' q _).2 ⟨z, rfl, u, hz.symm⟩
      refine hle (x := neighbourhoodToDisc x' 0 z) (fun hmem => ?_)
        (Set.mem_iUnion₂.2 ⟨⟨p, D.punctured_subset hp⟩, hp, ?_⟩)
      · obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hmem
        obtain ⟨z', e, hz'⟩ := (mem_zeroLocus_pointDiscIdeal_iff x' r _).1 hzr
        have hinj : Function.Injective (neighbourhoodToDisc x' 0) :=
          (PrimeSpectrum.comap_injective_of_surjective _ (surjective_discRestrict x' 0)).comp
            ((graphsNeighbourhood x').obj 0).isoSpec.hom.homeomorph.injective
        rw [hinj e, hz] at hz'
        have hoff := (liesOffGraphs_iff_notMem {r.1} (testHom f ≫ p)).2 fun h =>
          ht (Finset.mem_singleton.1 h ▸ hr)
        refine Set.disjoint_left.1 hoff.disjoint_range ?_ ⟨u, rfl⟩
        rw [support_graphsIdeal]
        exact Set.mem_iUnion.2 ⟨⟨r.1, Finset.mem_singleton_self _⟩, hz'⟩
      · exact Ideal.map_le_iff_le_comap.1 ((h.map_pointDiscIdeal (i := ⟨p, D.punctured_subset hp⟩)
          (j := q) rfl).le.trans hq)

/-- **Every map of punctured discs is a change of algebra followed by an inclusion** of discs over
the algebra of the target. -/
theorem exists_baseChange_comp {D D' : PuncturedDiscData X} (g : D ⟶ D')
    [DecidableEq (testScheme D'.algebra ⟶ X)] :
    ∃ (b : D ⟶ ⟨D'.algebra, D.points.image (testHom g.map ≫ ·),
        D.punctured.image (testHom g.map ≫ ·), Finset.image_subset_image D.punctured_subset⟩)
      (i : (⟨D'.algebra, D.points.image (testHom g.map ≫ ·),
        D.punctured.image (testHom g.map ≫ ·), Finset.image_subset_image D.punctured_subset⟩ :
          PuncturedDiscData X) ⟶ D'), b.map = g.map ∧ i.map = 𝟙 _ ∧ b ≫ i = g := by
  refine ⟨⟨g.map, fun q hq => ?_, fun p hp => Or.inl (Finset.mem_image_of_mem _ hp)⟩,
    ⟨𝟙 _, fun q hq => ?_, fun q hq => ?_⟩, rfl, rfl, PuncturedDiscData.Hom.ext (Category.comp_id _)⟩
  · obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hq
    exact ⟨p, hp, h⟩
  · obtain ⟨p, hp, h⟩ := g.exists_eq q hq
    exact ⟨q, Finset.mem_image.2 ⟨p, hp, h⟩, by
      rw [PuncturedDiscData.testHom_id, Category.id_comp]⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact g.mem_punctured p hp

end LanglandsTheory
