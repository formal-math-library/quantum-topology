import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.LanglandsSpectral.ICN.MappingSquares
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramMaps

/-!
# Maps out of a diagram covered by two parts

Let two full subcategories of a finite diagram of classical points contain every chain of the
diagram between them.  Then maps out of the diagram form, on every fibre, the homotopy fibre
product of the maps out of the two parts over those out of their intersection: the nerve is the
union of the nerves of the parts and maps out of a diagram are its sections.

## Main results

* `LanglandsSpectral.isHomotopyPullback_fibre_diagramRestrict`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement
open SSet (overFibreMap leftFibrations)
open HigherCat (IsWeakEquivalence IsHomotopyPullback)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J']
  {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X}

/-- The algebras of a diagram as a simplicial set over animated algebras. -/
abbrev diagramNerve (F : J ⥤ ReductionPoint X) :
    nerve J ⟶ (animatedAlgebras k : SSet.{u + 1}) :=
  nerveMap (F ⋙ ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k

/-- The sections of a prestack over a diagram. -/
abbrev diagramSections (F : J ⥤ ReductionPoint X)
    (V : Over (animatedAlgebras k : SSet.{u + 1})) : SSet.{u + 1} :=
  mapOver (diagramNerve F) V.hom

omit [CharZero k] in
/-- A functor of diagrams lies over the algebras. -/
theorem nerveMap_diagramNerve (Φ : J' ⥤ J) (h : Φ ⋙ F = F') :
    nerveMap Φ ≫ diagramNerve F = diagramNerve F' := by
  subst h
  exact (Category.assoc _ _ _).symm

/-- Sections restrict along a functor of diagrams. -/
abbrev sectionsRestrict (V : Over (animatedAlgebras k : SSet.{u + 1})) (Φ : J' ⥤ J)
    (h : Φ ⋙ F = F') : diagramSections F V ⟶ diagramSections F' V :=
  mapOver.precomp (nerveMap Φ) (nerveMap_diagramNerve Φ h) V.hom

/-- Maps out of what a diagram generates restrict to sections over it. -/
abbrev toDiagramSections (F : J ⥤ ReductionPoint X)
    (V : Over (animatedAlgebras k : SSet.{u + 1})) :
    mapOver (diagramSupport F).hom V.hom ⟶ diagramSections F V :=
  mapOver.precomp (diagramUnit F).left (Over.w (diagramUnit F)) V.hom

omit [CharZero k] in
/-- It is a weak equivalence for a left fibration. -/
theorem isWeakEquivalence_toDiagramSections (F : J ⥤ ReductionPoint X)
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : leftFibrations V.hom) :
    IsWeakEquivalence (toDiagramSections F V) :=
  have := SSet.leftAnodyne_le_monomorphisms _ (leftAnodyne_diagramUnit F)
  hV.isWeakEquivalence_precomp _ (leftAnodyne_diagramUnit F) (Over.w (diagramUnit F))

omit [CharZero k] in
/-- It is natural. -/
theorem toDiagramSections_natural (V : Over (animatedAlgebras k : SSet.{u + 1})) (Φ : J' ⥤ J)
    (h : Φ ⋙ F = F') :
    mapOver.precomp (diagramSupportMap Φ h).left (Over.w (diagramSupportMap Φ h)) V.hom ≫
        toDiagramSections F' V = toDiagramSections F V ≫ sectionsRestrict V Φ h := by
  rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
  exact LeftLocalization.precomp_congr (diagramUnit_natural Φ h) _ _

variable (F) (P Q : ObjectProperty J)

omit [CharZero k] in
/-- The sections over a diagram covered by two parts are the homotopy fibre product of those over
the parts. -/
theorem isHomotopyPullback_sectionsRestrict (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y)
    (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : leftFibrations V.hom) :
    IsHomotopyPullback (sectionsRestrict (F := F) V P.ι rfl)
      (sectionsRestrict (F := F) V Q.ι rfl)
      (sectionsRestrict (F := P.ι ⋙ F) V
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
      (sectionsRestrict (F := Q.ι ⋙ F) V
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) := by
  have := InfinityCat.mono_nerveMap_ι.{u, u + 1} P
  have := InfinityCat.mono_nerveMap_ι.{u, u + 1} Q
  have := InfinityCat.mono_nerveMap_ι.{u, u + 1} (P ⊓ Q)
  let A := SSet.Subcomplex.range (nerveMap P.ι)
  let B := SSet.Subcomplex.range (nerveMap Q.ι)
  have hAB : A ⊔ B = ⊤ := by
    refine top_unique fun Δ c _ => ?_
    by_contra hc
    rw [Subfunctor.max_obj, Set.mem_union,
      InfinityCat.mem_range_nerveMap_ι.{u, u + 1} P c,
      InfinityCat.mem_range_nerveMap_ι.{u, u + 1} Q c, not_or, not_forall, not_forall] at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    rcases le_total i j with hij | hij
    · exact hj (hPQ (c.map (homOfLE hij)) hi)
    · exact hi (hQP (c.map (homOfLE hij)) hj)
  have hinf : SSet.Subcomplex.range (nerveMap (P ⊓ Q).ι) = A ⊓ B := by
    refine Subfunctor.ext (funext fun Δ => Set.ext fun c => ?_)
    exact (InfinityCat.mem_range_nerveMap_ι.{u, u + 1} (P ⊓ Q) c).trans (forall_and.trans
      (and_congr (InfinityCat.mem_range_nerveMap_ι.{u, u + 1} P c).symm
        (InfinityCat.mem_range_nerveMap_ι.{u, u + 1} Q c).symm))
  obtain ⟨eA, heA⟩ := mappingFibration.exists_iso_of_range_eq (nerveMap P.ι) (A := A) rfl
  obtain ⟨eB, heB⟩ := mappingFibration.exists_iso_of_range_eq (nerveMap Q.ι) (A := B) rfl
  obtain ⟨e₀, he₀⟩ :=
    mappingFibration.exists_iso_of_range_eq (nerveMap (P ⊓ Q).ι) (A := A ⊓ B) hinf
  let h := diagramNerve F
  have hA : SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫ A.ι ≫ h = (A ⊓ B).ι ≫ h := by
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
  have hB : SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫ B.ι ≫ h = (A ⊓ B).ι ≫ h := by
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
  have hp := mapOver.isPullback_precomp_union V.hom h hAB hA hB
  have := hV.kanComplex_mapOver (A.ι ≫ h)
  have := hV.kanComplex_mapOver (B.ι ≫ h)
  have := hV.kanComplex_mapOver ((A ⊓ B).ι ≫ h)
  have := hV.fibration_precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB
  have hU := HigherCat.IsHomotopyPullback.of_isWeakEquivalence_lift hp.w
    (HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration hp)
  have wA : eA.hom ≫ A.ι ≫ h = diagramNerve (P.ι ⋙ F) := by
    rw [reassoc_of% heA]
    exact nerveMap_diagramNerve P.ι rfl
  have wB : eB.hom ≫ B.ι ≫ h = diagramNerve (Q.ι ⋙ F) := by
    rw [reassoc_of% heB]
    exact nerveMap_diagramNerve Q.ι rfl
  have w₀ : e₀.hom ≫ (A ⊓ B).ι ≫ h = diagramNerve ((P ⊓ Q).ι ⋙ F) := by
    rw [reassoc_of% he₀]
    exact nerveMap_diagramNerve (P ⊓ Q).ι rfl
  have := mappingFibration.isIso_precomp eA.hom wA V.hom
  have := mappingFibration.isIso_precomp eB.hom wB V.hom
  have := mappingFibration.isIso_precomp e₀.hom w₀ V.hom
  have nA : eA.hom ≫ A.ι = nerveMap P.ι := heA
  have nB : eB.hom ≫ B.ι = nerveMap Q.ι := heB
  have lA : nerveMap (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) ≫ eA.hom =
      e₀.hom ≫ SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) := by
    rw [← cancel_mono A.ι, Category.assoc, nA, Category.assoc, SSet.Subcomplex.homOfLE_ι, he₀]
    rfl
  have lB : nerveMap (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) ≫ eB.hom =
      e₀.hom ≫ SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) := by
    rw [← cancel_mono B.ι, Category.assoc, nB, Category.assoc, SSet.Subcomplex.homOfLE_ι, he₀]
    rfl
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := 𝟙 (mapOver h V.hom)) (α := mapOver.precomp eA.hom wA V.hom)
    (β := mapOver.precomp eB.hom wB V.hom) (γ := mapOver.precomp e₀.hom w₀ V.hom)
    (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_of_isIso _)
    (HigherCat.isWeakEquivalence_of_isIso _) (HigherCat.isWeakEquivalence_of_isIso _)
    ?_ ?_ ?_ ?_ hU.1 ?_).1 hU
  · rw [Category.id_comp, SSet.ArrowRetraction.precomp_comp]
    exact LeftLocalization.precomp_congr nA _ _
  · rw [Category.id_comp, SSet.ArrowRetraction.precomp_comp]
    exact LeftLocalization.precomp_congr nB _ _
  · rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact LeftLocalization.precomp_congr lA.symm _ _
  · rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact LeftLocalization.precomp_congr lB.symm _ _
  · rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact LeftLocalization.precomp_congr rfl _ _

variable (Z : Prestack k)

omit [CharZero k] in
/-- **Maps out of a diagram covered by two parts**, on every fibre. -/
theorem isHomotopyPullback_fibre_diagramRestrict
    (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y) (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyPullback (overFibreMap (diagramRestrict (F := F) Z P.ι rfl) s)
      (overFibreMap (diagramRestrict (F := F) Z Q.ι rfl) s)
      (overFibreMap (diagramRestrict (F := P.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) s)
      (overFibreMap (diagramRestrict (F := Q.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) s) := by
  have := animatedAlgebras.quasicategory k
  have w : diagramSupportMap (F := P.ι ⋙ F)
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F) ≫
        diagramSupportMap (F := F) P.ι rfl =
      diagramSupportMap (F := Q.ι ⋙ F)
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F) ≫
        diagramSupportMap (F := F) Q.ι rfl := by
    rw [diagramSupportMap_comp, diagramSupportMap_comp]
    rfl
  refine isHomotopyPullback_fibre_precomp s Z.property (leftFibrations_diagramSupport _)
    (leftFibrations_diagramSupport _) (leftFibrations_diagramSupport _)
    (leftFibrations_diagramSupport _) _ _ _ _ w fun V hV => ?_
  have hS := isHomotopyPullback_sectionsRestrict F P Q hPQ hQP hV
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_toDiagramSections _ hV) (isWeakEquivalence_toDiagramSections _ hV)
    (isWeakEquivalence_toDiagramSections _ hV) (isWeakEquivalence_toDiagramSections _ hV)
    (toDiagramSections_natural V _ _) (toDiagramSections_natural V _ _)
    (toDiagramSections_natural V _ _) (toDiagramSections_natural V _ _) ?_ hS.1).2 hS
  rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
  exact LeftLocalization.precomp_congr (congrArg CommaMorphism.left w) _ _

end LanglandsSpectral

end
