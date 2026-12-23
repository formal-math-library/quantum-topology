import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Punctured discs and the union of the graphs

The union of the graphs of a tuple, as a closed subset of its affine disc, is the union of the
zero loci of the ideals of the single graphs.  So puncturing every point gives the punctured disc
around the tuple with its functions, puncturing none gives the disc, and in between the opens
shrink as more graphs are removed.

## Main results

* `LanglandsTheory.puncturedAt_univ`: all punctured is the complement of the union of the graphs.
* `LanglandsTheory.exists_iso_functions_puncturedDisc`: the functions are those on that complement.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsTheory

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]

variable [IsProper X.hom] [IsAffine S.left]

/-- The functions vanishing on the union of the graphs vanish on each graph. -/
theorem discKer_zero_le_pointDiscIdeal (x : ι → (S ⟶ X)) (i : ι) :
    discKer x 0 ≤ pointDiscIdeal x i := fun r hr => by
  rw [pointDiscIdeal, Ideal.mem_comap, (mem_discKer x).1 hr]
  exact zero_mem _

/-- **Puncturing every point removes the union of the graphs.** -/
theorem puncturedAt_univ (x : ι → (S ⟶ X)) :
    puncturedAt x Set.univ = (puncturedDisc x : (Spec (discRing x)).Opens) := by
  refine SetLike.coe_injective (congrArg compl (Set.ext fun q => ?_))
  change PrimeSpectrum (discRing x) at q
  change q ∈ _ ↔ (discKer x 0 : Set (discRing x)) ⊆ (q.asIdeal : Set _)
  constructor
  · intro hq
    obtain ⟨p, -, hz⟩ := Set.mem_iUnion₂.1 hq
    exact Set.Subset.trans (discKer_zero_le_pointDiscIdeal x p) hz
  · intro hq
    obtain ⟨p, -, hp⟩ := q.isPrime.prod_le.1 ((prod_pointDiscIdeal_le x).trans hq)
    exact Set.mem_iUnion₂.2 ⟨p, trivial, hp⟩

/-- Puncturing more points leaves a smaller open. -/
theorem puncturedAt_antitone (x : ι → (S ⟶ X)) {P Q : Set ι} (h : P ⊆ Q) :
    puncturedAt x Q ≤ puncturedAt x P :=
  fun _ hq => Set.notMem_subset (Set.biUnion_subset_biUnion_left h) hq

/-- Every choice of punctures contains the complement of the union of the graphs. -/
theorem puncturedDisc_le_puncturedAt (x : ι → (S ⟶ X)) (P : Set ι) :
    (puncturedDisc x : (Spec (discRing x)).Opens) ≤ puncturedAt x P :=
  (puncturedAt_univ x).ge.trans (puncturedAt_antitone x (Set.subset_univ P))

variable {k : Type u} [CommRing k] {Y : Over (Spec (CommRingCat.of k))} [IsProper Y.hom]
  (D : LanglandsStatement.PuncturedDiscData Y)

/-- For punctured disc data the open contains the complement of the union of the graphs, and is
that complement when all points are punctured. -/
theorem puncturedAt_puncturedLabels (h : D.punctured = D.points) :
    puncturedAt D.tuple D.puncturedLabels =
      (puncturedDisc D.tuple : (Spec (discRing D.tuple)).Opens) := by
  rw [show D.puncturedLabels = Set.univ from Set.eq_univ_iff_forall.2 fun p =>
    (show p.1 ∈ D.punctured by rw [h]; exact p.2)]
  exact puncturedAt_univ D.tuple

/-- **With all points punctured the functions are those on the punctured disc around the points**,
by an isomorphism under the functions on the disc and under the ground ring. -/
theorem exists_iso_functions_puncturedDisc (h : D.punctured = D.points) :
    ∃ e : puncturedAtFunctions D.tuple D.puncturedLabels ≅
        Γ(Spec (discRing D.tuple), (puncturedDisc D.tuple : (Spec (discRing D.tuple)).Opens)),
      toPuncturedAt D.tuple D.puncturedLabels ≫ e.hom =
          (Scheme.ΓSpecIso _).inv ≫ (Spec (discRing D.tuple)).presheaf.map
            (homOfLE (le_top : (puncturedDisc D.tuple : (Spec (discRing D.tuple)).Opens) ≤ ⊤)).op ∧
        D.functionsStructureMap ≫ e.hom =
          (Scheme.ΓSpecIso _).inv ≫ discBaseMap D.tuple ≫ (Scheme.ΓSpecIso _).inv ≫
            (Spec (discRing D.tuple)).presheaf.map
              (homOfLE
                (le_top : (puncturedDisc D.tuple : (Spec (discRing D.tuple)).Opens) ≤ ⊤)).op := by
  refine ⟨(Spec (discRing D.tuple)).presheaf.mapIso
    (eqToIso (puncturedAt_puncturedLabels D h).symm).op, ?_, ?_⟩
  · simp only [toPuncturedAt, Functor.mapIso_hom]
    rfl
  · simp only [LanglandsStatement.PuncturedDiscData.functionsStructureMap, toPuncturedAt,
      Functor.mapIso_hom]
    rfl

end LanglandsTheory

end
