import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.InfinityCat.PiEquivalenceObjects
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionCovers
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SectionDecomposition
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SeparatedPoints

/-!
# Crystals on the Grassmannian of a torus over different points

Over the tuples of pairwise different points the Beilinson–Drinfeld Grassmannian `Gr_{T,X^J}` of a
torus is, for reduced algebras, the disjoint union of the sections through points of the affine
Grassmannian.  So crystals on it are the families of crystals on these sections, and crystals on
`Gr_{T,X}` are the families of crystals on the sections over the curve.

## Main definitions and results

* `LanglandsStatement.separatedSection`: the part of a section over different points.
* `LanglandsStatement.isEquivalence_piLift_separatedSection`,
  `LanglandsStatement.isEquivalence_piLift_powerSection`: crystals are families of crystals.
* `LanglandsStatement.nonempty_iso_of_isFusionSection`: crystals over pairs of different points are
  isomorphic if their pullbacks along all fusion sections are.
* `LanglandsStatement.exists_iso_powerSection`: a crystal on `Gr_{T,X}` with given pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry CartesianMonoidalCategory SSet Limits
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {J : Type u} [Finite J]

section Section

variable {U : (power X J).left.Opens}
  (hU : ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ power X J),
    IsBlockSeparated id x ↔ Set.range x.left ⊆ (U : Set (power X J).left))
  (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J)))))

include hU in
omit [IsSeparated X.hom] in
/-- Points of the open part are tuples of different points. -/
theorem isBlockSeparated_comp_openι {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ openOver U) :
    IsBlockSeparated id (z ≫ openι U) :=
  (hU _).2 <| by
    rintro _ ⟨t, rfl⟩
    exact (z.left t).2

/-- The part over different points of a section of `Gr_{T,X^J}` over `X^J`. -/
def separatedSection : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      (openOver U))).toBasedCategory ⥤ᵇ
    (setPrestack (separatedGrassmannian X (torusScheme k M) (id : J → J))).toBasedCategory where
  toFunctor :=
    { obj z := ⟨z.1, sectionPoint s (z.2 ≫ openι U),
        (x_sectionPoint s (z.2 ≫ openι U)).symm ▸ isBlockSeparated_comp_openι hU z.2⟩
      map {z _} f := CategoryOfElements.homMk _ _ f.1 <| Subtype.ext <|
        (map_sectionPoint s f.1 (z.2 ≫ openι U)).trans (congrArg (sectionPoint s)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ openι U) f.2)))
      map_id _ := rfl
      map_comp _ _ := rfl }
  w := rfl

/-- It is bijective on maps between points. -/
theorem bijective_separatedSection_map (z z' : (ofFunctor ((Scheme.schemePoints
      (CommRingCat.of k)).obj (openOver U))).obj) :
    Function.Bijective ((separatedSection hU s).map : (z ⟶ z') → _) := by
  refine ⟨fun _ _ h => CategoryOfElements.ext _ _ _ (congrArg (·.1) h), fun f =>
    ⟨CategoryOfElements.homMk z z' f.1 (openι_cancel ?_), CategoryOfElements.ext _ _ _ rfl⟩⟩
  have h := congrArg (fun y => Point.x (Subtype.val y)) f.2
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (x_sectionPoint s (z.2 ≫ openι U))).symm.trans ?_
  exact h.trans (x_sectionPoint s (z'.2 ≫ openι U))

end Section

section Equivalence

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {U : (power X J).left.Opens}
  (hU : ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ power X J),
    IsBlockSeparated id x ↔ Set.range x.left ⊆ (U : Set (power X J).left))

/-- **Crystals on the Grassmannian over different points** are the families of crystals on the
sections through points of the affine Grassmannian. -/
theorem isEquivalence_piLift_separatedSection : InfinityCat.IsEquivalence
    (Pi.lift fun a : ULift.{u + 1} (J → TorusGrassmannianPoints k M) =>
      dmodPullback (separatedSection hU (sectionThrough a.down))) := by
  refine isEquivalence_piLift_dmodPullback _
    (fun a z z' _ _ => bijective_separatedSection_map hU _ z z')
    (fun a b z z' _ hn ⟨φ⟩ => ULift.ext _ _ ?_) fun y hy => ?_
  · have : Nontrivial z'.1 := hn
    exact eq_of_map_sectionPoint_eq (S := z'.1) φ.1 (isBlockSeparated_comp_openι hU z'.2)
      (congrArg Subtype.val φ.2)
  · have : IsReduced y.1 := hy
    obtain ⟨n, e, a, he, h⟩ := exists_idempotents_sectionPoint_eq y.2.2
    refine ⟨n, e, he, fun l b φ _ hφ => ⟨⟨a l⟩, ?_⟩⟩
    obtain ⟨q, hq, -⟩ := openOver_lift U (Point.x b.2.1) ((hU _).1 b.2.2)
    have hb := congrArg Subtype.val φ.2
    have h' := h l b.1 φ.1 hφ
    refine ⟨⟨b.1, q⟩, ⟨CategoryOfElements.homMk _ _ (𝟙 b.1) (((separatedGrassmannian X
      (torusScheme k M) id).map_id_apply _ _).trans (Subtype.ext ?_))⟩⟩
    exact (congrArg (sectionPoint _) (hq.trans (congrArg Point.x hb).symm)).trans (h'.trans hb)

/-- Crystals over different points are isomorphic if their pullbacks along the sections are. -/
theorem nonempty_iso_of_separatedSection
    {N N' : (Prestack.QCoh (setPrestack (separatedGrassmannian X (torusScheme k M)
      (id : J → J))).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ a : J → TorusGrassmannianPoints k M,
      Nonempty (hoObj ((dmodPullback (separatedSection hU (sectionThrough a))).app _ N) ≅
        hoObj ((dmodPullback (separatedSection hU (sectionThrough a))).app _ N'))) :
    Nonempty (hoObj N ≅ hoObj N') :=
  have := Prestack.quasicategory_qcoh (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
    (openOver U))).deRham
  nonempty_iso_of_components_of_isEquivalence (isEquivalence_piLift_separatedSection hU)
    fun a => h a.down

end Equivalence

section Pairs

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- **Crystals on the Grassmannian over pairs of different points** are isomorphic if their
pullbacks along all fusion sections are. -/
theorem nonempty_iso_of_isFusionSection
    {N N' : (Prestack.QCoh (setPrestack (separatedGrassmannian X (torusScheme k M)
      (id : ULift.{u} Bool → ULift.{u} Bool))).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ (a b : TorusGrassmannianPoints k M) (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))), IsFusionSection a b s →
        Nonempty (hoObj ((dmodPullback (separatedSection
          (fun _ => isBlockSeparated_iff_range_subset) s)).app _ N) ≅
            hoObj ((dmodPullback (separatedSection
              (fun _ => isBlockSeparated_iff_range_subset) s)).app _ N'))) :
    Nonempty (hoObj N ≅ hoObj N') :=
  nonempty_iso_of_separatedSection (fun _ => isBlockSeparated_iff_range_subset) fun a =>
    h _ _ _ (isFusionSection_sectionThrough a)

end Pairs

section Curve

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] [Subsingleton J]

/-- **Crystals on the Grassmannian over the curve** are the families of crystals on the sections
through points of the affine Grassmannian. -/
theorem isEquivalence_piLift_powerSection : InfinityCat.IsEquivalence
    (Pi.lift fun a : ULift.{u + 1} (J → TorusGrassmannianPoints k M) =>
      dmodPullback (powerSection (X := X) (sectionThrough a.down))) := by
  have hJ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ power X J) : IsBlockSeparated id x :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  refine isEquivalence_piLift_dmodPullback _
    (fun a z z' _ _ => powerSection_map_bijective _ z z')
    (fun a b z z' _ hn ⟨φ⟩ => ULift.ext _ _ ?_) fun y hy => ?_
  · have : Nontrivial z'.1 := hn
    exact eq_of_map_sectionPoint_eq (S := z'.1) φ.1 (hJ z'.2) φ.2
  · have : IsReduced y.1 := hy
    obtain ⟨n, e, a, he, h⟩ := exists_idempotents_sectionPoint_eq (hJ (Point.x y.2))
    refine ⟨n, e, he, fun l b φ _ hφ => ⟨⟨a l⟩, ⟨b.1, Point.x b.2⟩,
      ⟨CategoryOfElements.homMk _ _ (𝟙 b.1) (((grassmannian X (torusScheme k M) J).map_id_apply
        _ _).trans ?_)⟩⟩⟩
    have h' := h l b.1 φ.1 hφ
    exact (congrArg (fun y => sectionPoint _ (Point.x y)) φ.2.symm).trans (h'.trans φ.2)

/-- Every family of crystals on the sections over the curve comes from a crystal on the
Grassmannian. -/
theorem exists_iso_powerSection (Q : (J → TorusGrassmannianPoints k M) →
      (Prestack.QCoh (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
        (power X J))).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (Prestack.QCoh (setPrestack (grassmannian X (torusScheme k M) J)).deRham :
      SSet.{u + 1}) _⦋0⦌, ∀ a, Nonempty
        (hoObj ((dmodPullback (powerSection (sectionThrough a))).app _ N) ≅ hoObj (Q a)) := by
  obtain ⟨N, hN⟩ := exists_iso_components_of_isEquivalence
    (isEquivalence_piLift_powerSection (X := X)) fun a => Q a.down
  exact ⟨N, fun a => hN ⟨a⟩⟩

/-- Crystals on the Grassmannian over the curve are isomorphic if their pullbacks along the sections
are. -/
theorem nonempty_iso_of_powerSection
    {N N' : (Prestack.QCoh (setPrestack (grassmannian X (torusScheme k M) J)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (h : ∀ a : J → TorusGrassmannianPoints k M,
      Nonempty (hoObj ((dmodPullback (powerSection (sectionThrough a))).app _ N) ≅
        hoObj ((dmodPullback (powerSection (sectionThrough a))).app _ N'))) :
    Nonempty (hoObj N ≅ hoObj N') :=
  have := Prestack.quasicategory_qcoh (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
    (power X J))).deRham
  nonempty_iso_of_components_of_isEquivalence isEquivalence_piLift_powerSection fun a => h a.down

end Curve

end LanglandsStatement

end
