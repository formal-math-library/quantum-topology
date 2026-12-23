import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianAlgebras
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.DiagramFamilies
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.DiagramInvariance
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Objects
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Proofs.DiagramEquivalence
import Canon.Lemmas.FurtherNotions.ModuleFunctors.SectionTransformations

/-!
# The infinity-category of iterated algebras for the Cartesian product

Let `π : C.total ⟶ D` be a Cartesian structure on a symmetric monoidal infinity-category `C`.  The
iterated algebras in `C`, the maps from `N(Δⁿ)ᵒᵖ` over the cut functor that send inert edges to
coCartesian ones, form an infinity-category, and by their values under `π` it is the full
subcategory of `Fun(N(Δⁿ)ᵒᵖ, D)` on the monoid diagrams (Lurie, *Higher algebra*,
Proposition 2.4.2.5, for the `n`-fold simplex category).

## Main results

* `InfinityCat.exists_isEquivalence_algebraSections`: the equivalence.
* `InfinityCat.isComponentEquivalence_algebraSections`: on cores, an equivalence onto the
  components of the monoid diagrams.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat
open MonoidalClosed (curry uncurry curry_uncurry)

noncomputable section

namespace InfinityCat

variable (C : SymmetricMonoidalInfinityCategory.{u}) {n : ℕ} {K : SSet.{u}}

/-- The iterated algebras form an infinity-category. -/
theorem quasicategory_algebraSections (n : ℕ) :
    Quasicategory (algebraSections C n : SSet.{u}) :=
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_sectionsWith (m := NDelta.cut n) fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)

/-- A family of algebras is a family of sections of the base change along the cut functor that
send inert edges to coCartesian ones. -/
theorem exists_family_cut (a : K ⟶ (algebraSections C n : SSet.{u})) :
    ∃ B : NDelta.{u} n ⊗ K ⟶ pullback C.proj (NDelta.cut n),
      B ≫ pullback.fst _ _ = uncurry (a ≫ (algebraSections C n).ι) ∧
        B ≫ pullback.snd _ _ = fst _ _ ∧ ∀ (k : K _⦋0⦌) e, NDelta.IsInertEdge e →
          IsCoCartesianEdge (pullback.snd C.proj (NDelta.cut n))
            ((lift (𝟙 _) (SSet.const k) ≫ B).app _ e) := by
  let B : NDelta.{u} n ⊗ K ⟶ pullback C.proj (NDelta.cut n) :=
    pullback.lift (uncurry (a ≫ (algebraSections C n).ι)) (fst _ _)
      (uncurry_sections_comp (a ≫ Subcomplex.homOfLE inf_le_left))
  have hB : B ≫ pullback.fst _ _ = uncurry (a ≫ (algebraSections C n).ι) :=
    pullback.lift_fst _ _ _
  refine ⟨B, hB, pullback.lift_snd _ _ _, fun k e he =>
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_⟩
  change IsCoCartesianEdge C.proj ((lift (𝟙 _) (SSet.const k) ≫ B ≫ pullback.fst _ _).app _ e)
  rw [hB, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ k).2.2 e he

variable {C} {D : SSet.{u}} [Quasicategory D] {π : C.total ⟶ D}
  (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π)

include h

/-- Families of algebras with equivalent values are equivalent. -/
theorem areNaturallyEquivalent_of_comp_cartesian {a b : K ⟶ (algebraSections C n : SSet.{u})}
    (hab : AreNaturallyEquivalent (a ≫ (algebraSections C n).ι ≫ (ihom _).map π)
      (b ≫ (algebraSections C n).ι ≫ (ihom _).map π)) : AreNaturallyEquivalent a b := by
  obtain ⟨A, hAa, hA, hA'⟩ := exists_family_cut C a
  obtain ⟨B, hBb, hB, hB'⟩ := exists_family_cut C b
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have e : AreNaturallyEquivalent (uncurry ((a ≫ (algebraSections C n).ι) ≫ (ihom _).map π))
      (uncurry ((b ≫ (algebraSections C n).ι) ≫ (ihom _).map π)) := by
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    exact ((hab.comp_left (snd _ _)).lift (fst _ _)).comp_right _
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right, ← hAa, ← hBb,
    Category.assoc, Category.assoc] at e
  refine FurtherNotions.areNaturallyEquivalent_of_uncurry (m := NDelta.cut n) (P := fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)) (F := ![a, b]) ?_
  have h' : AreNaturallyEquivalentOver C.proj (A ≫ pullback.fst _ _) (B ≫ pullback.fst _ _) :=
    ((isCartesianFamily_cut C h n).areNaturallyEquivalentOver_family hA hA' hB hB'
      e).comp_of_comm _ (NDelta.cut n) pullback.condition
  rwa [hAa, hBb] at h'

/-- Every family of monoid diagrams is, up to equivalence, that of the values of a family of
algebras. -/
theorem exists_algebras_comp_cartesian (m : K ⟶ (ihom (NDelta.{u} n)).obj D)
    (hm : ∀ k, IsMonoidDiagram ((homVertexEquiv _ D).symm (m.app (op ⦋0⦌) k))) :
    ∃ a : K ⟶ (algebraSections C n : SSet.{u}),
      AreNaturallyEquivalent (a ≫ (algebraSections C n).ι ≫ (ihom _).map π) m := by
  obtain ⟨B, hB, hB', hBm⟩ : ∃ B : NDelta.{u} n ⊗ K ⟶ pullback C.proj (NDelta.cut n),
      B ≫ pullback.snd _ _ = fst _ _ ∧ (∀ (k : K _⦋0⦌) e, NDelta.IsInertEdge e →
        IsCoCartesianEdge (pullback.snd C.proj (NDelta.cut n))
          ((lift (𝟙 _) (SSet.const k) ≫ B).app _ e)) ∧
            AreNaturallyEquivalent (B ≫ pullback.fst _ _ ≫ π) (uncurry m) :=
    (isCartesianFamily_cut C h n).exists_family fun k =>
      homVertexEquiv_symm_app_eq_lift_comp_uncurry m k ▸ hm k
  obtain ⟨a, ha⟩ := exists_hom_sectionsWith (π := C.proj) (m := NDelta.cut n)
    (P := fun A => ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e))
    (B ≫ pullback.fst _ _) (by rw [Category.assoc, pullback.condition, reassoc_of% hB])
    fun k e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback C.isSymmetricMonoidal.1
      (IsPullback.of_hasPullback _ _) _).2 (hB' k e he)
  refine ⟨a, ?_⟩
  have e := (hBm.ihom_map (NDelta.{u} n)).comp_left (curry (𝟙 _))
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_right, Category.id_comp,
    Category.id_comp, curry_uncurry, ← Category.assoc, ← ha,
    ← MonoidalClosed.uncurry_natural_right, curry_uncurry, Category.assoc] at e
  exact e

omit [Quasicategory D] in
/-- The values of the iterated algebras are monoid diagrams. -/
theorem isMonoidDiagram_algebraSections (x : (algebraSections C n : SSet.{u}) _⦋0⦌) :
    ((algebraSections C n).ι ≫ (ihom _).map π).app _ x ∈
      ({m | IsMonoidDiagram ((homVertexEquiv _ D).symm m)} :
        Set (((ihom (NDelta.{u} n)).obj D) _⦋0⦌)) := by
  have hx := sectionsWith_vertex (m := NDelta.cut n) (P := fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)) x
  change IsMonoidDiagram ((homVertexEquiv _ D).symm (((ihom _).map π).app (op ⦋0⦌) x.1))
  rw [homVertexEquiv_symm_ihom_map]
  exact isMonoidDiagram_comp_of_algebra h hx.1 hx.2

variable (n)

/-- **The infinity-category of iterated algebras** for a Cartesian structure is, by their values,
that of the monoid diagrams. -/
theorem exists_isEquivalence_algebraSections :
    ∃ f : (algebraSections C n : SSet.{u}) ⟶ (fullSubcomplex ((ihom (NDelta.{u} n)).obj D)
        {m | IsMonoidDiagram ((homVertexEquiv _ D).symm m)} : SSet.{u}),
      f ≫ (fullSubcomplex _ _).ι = (algebraSections C n).ι ≫ (ihom _).map π ∧ IsEquivalence f :=
  have := quasicategory_algebraSections C n
  exists_isEquivalence_of_diagrams (isMonoidDiagram_algebraSections h)
    (fun _ => exists_algebras_comp_cartesian h)
    fun _ _ _ => areNaturallyEquivalent_of_comp_cartesian h

/-- **The space of iterated algebras** for a Cartesian structure is, by their values, that of the
monoid diagrams, whose path components it has in the space of all diagrams. -/
theorem isComponentEquivalence_algebraSections : Supplements.IsComponentEquivalence
    (coreMap ((algebraSections C n).ι ≫ (ihom (NDelta.{u} n)).map π)) ∧
      ∀ v, π₀.mk v ∈ Set.range
        (mapπ₀ (coreMap ((algebraSections C n).ι ≫ (ihom (NDelta.{u} n)).map π))) ↔
          IsMonoidDiagram ((homVertexEquiv _ D).symm v.1) := by
  have := quasicategory_algebraSections C n
  refine isComponentEquivalence_coreMap_of_diagrams (isMonoidDiagram_algebraSections h)
    (fun _ => exists_algebras_comp_cartesian h)
    (fun _ _ _ => areNaturallyEquivalent_of_comp_cartesian h) fun {a b} e he => ?_
  have hab : AreNaturallyEquivalent ((homVertexEquiv _ D).symm a) ((homVertexEquiv _ D).symm b) :=
    areNaturallyEquivalent_iff_nonempty_iso.2 (by
      have := (isInvertibleEdge_iff_isIso_class e).1 he
      change Nonempty (hoObj (homVertexEquiv _ D ((homVertexEquiv _ D).symm a)) ≅
        hoObj (homVertexEquiv _ D ((homVertexEquiv _ D).symm b)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨@asIso _ _ _ _ _ this⟩)
  exact ⟨fun ha => ha.of_areNaturallyEquivalent hab,
    fun hb => hb.of_areNaturallyEquivalent hab.symm⟩

end InfinityCat

end
