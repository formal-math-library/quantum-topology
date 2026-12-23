import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColouredTransports
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddleBijective
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransportComposite
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# The support of the product of the start of the middle map

The tuple at the start of the Hecke map has the colour as a member, whose values are those of the
colour at the images of the points.  So the product of the tuple is acyclic over every set of
points, closed under maps, over whose images the colour is.

## Main results

* `LanglandsTheory.exists_startMember`
* `LanglandsTheory.homologyVanishes_startProduct`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

/-- The value of a sheaf at a point is that of its family. -/
theorem valueTuple_eq_familyAt {k : Type u} [Field k] [CharZero k] (Y : Prestack k)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    valueTuple Y F y = tupleOf ((familyAt (p := moduleFamilyProj k) (a := dgPoints.algebra Y)
      F.1).app _ y) := by
  refine congrArg tupleOf ?_
  change (coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y).app _
    F.1 = _
  exact congrArg (fun z =>
    (familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})).app _ z) (Prod.ext (const_app_zero y F.1) (const_app_zero F.1 y).symm)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- The start of the last face of the triangle of stages. -/
abbrev startFace : Fin 1 →o Fin 2 := (SimplexCategory.δ (n := 0) 1).toOrderHom

/-- The colour alone at the start of the last face. -/
abbrev colourEnd : SubOperation HeckeActionOperad.toFinPtd.{u + 1}
    (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) :=
  (SubOperation.restrict _ startFace).obj ⟨0, 0, 0, le_rfl, le_rfl, colourPosition.{u + 1} n⟩

/-- The output starts at the colour. -/
noncomputable def toColourEnd : startPart (unitSingle.{u + 1} n).output ⟶ colourEnd.{u} n :=
  ⟨le_rfl, le_rfl, Fin.zero_le _, rfl⟩

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  {v : partPoints (globalOperations χ hχ)
      (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) ⟶
        moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
    (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) v)

/-- Tuples with the colour have its value at the colour alone. -/
theorem toPoints_colourEnd_comp
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌))) =
      (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌))) :
    toPoints (globalOperations χ hχ) _ (colourEnd.{u} n) ≫ v =
      (colourValue χ hχ n hv₀ : partSpace (globalOperations χ hχ) (colourEnd.{u} n) ⟶ _) := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity n)
  let e : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
      (op ⦋1⦌) := ⟨_, v, hv⟩
  let y := (globalHeckeSheaves χ hχ).δ 1 e
  let x : SubOperation HeckeActionOperad.toFinPtd.{u + 1}
      (ComposableArrows.whiskerLeft (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙
        (unitInsertion.{u + 1} n).toBase) startFace.monotone.functor) :=
    ⟨0, 0, 0, le_rfl, le_rfl, colourPosition.{u + 1} n⟩
  have h := comp_eq_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (colourIdentity n)
      ⟨_, v₀, hv₀⟩ (colourPart n) (colourPart_toOperation n)
      (fun _ _ h => colourOperation_whole_injective h) (eq_colourPart n) y (𝟙 _)
      (hc.trans (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id (correspondenceFamily
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k))
        (op ⦋0⦌)) _).symm)
      (toPoints (globalOperations χ hχ) _ x) ((congrArg (· ≫ globalOperations χ hχ)
        (toPoints_snd x)).trans ((pullback.condition.symm).trans (SSet.comp_const _ _)))
  refine Eq.trans (Eq.trans ?_ h) ?_
  · refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ v) (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (toPoints (globalOperations χ hχ) _ x ≫ ·)
        (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
        (pullback.lift_fst _ _ _)).trans ?_)
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (toPoints (globalOperations χ hχ) _ x ≫ ·)
        (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))
  · refine (congrArg (· ≫ _) (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ :
      _ = 𝟙 (partSpace (globalOperations χ hχ) (colourEnd.{u} n)))).trans (Category.id_comp _)
    exact (pullback.lift_snd _ _ _).trans ((toPoints_snd x).trans (Category.id_comp _).symm)

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The images of the points at the colour alone. -/
abbrev colourImage (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ) (toColourEnd.{u} n))
    (y : (dgPoints (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌) :
    ((unitSingle.{u + 1} n).colourPoints (globalOperations χ hχ)) _⦋0⦌ :=
  T.target.app _ ((operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom.app _ y)

/-- The value at the colour alone, pulled back to the points over the Hecke map. -/
abbrev startColourSheaf (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
      (toColourEnd.{u} n)) :
    (sectionsOn (moduleFamilyProj k)
      (dgPoints.algebra (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)) _⦋0⦌ :=
  (sectionsPullback (moduleFamilyProj k) (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom
      (operationSpaceIso_hom_base χ hχ hG _)).app _
    ((T.restrict (moduleFamilyProj k)).app _ (SSet.yonedaEquiv (partValue (colourEnd.{u} n) hv)))

/-- It is a single sheaf. -/
theorem startColourSheaf_mem (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
      (toColourEnd.{u} n)) :
    startColourSheaf χ hχ n hv hG T ∈
      (QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  change pointedSetAt (moduleFamilyProj k) (dgPoints.algebra _) (startColourSheaf χ hχ n hv hG T) =
    NFin.pt.{u + 1} 1
  have h : (colourEnd.{u} n).leaves.card = 1 :=
    Finset.card_eq_one.2 ⟨(colourEnd.{u} n).root, Finset.ext fun a => by
      exact SubOperation.mem_leaves.trans ((congrArg (· = some (colourEnd.{u} n).root)
        (positionMap_map_self _ _)).to_iff.trans (Option.some_inj.trans Finset.mem_singleton.symm))⟩
  exact (pointedSetAt_sectionsPullback _ _ _).trans ((pointedSetAt_sectionsPullback _ _ _).trans
    ((pointedSetAt_partValue hv _).trans ((positionsVertex_eq _).trans
      (congrArg nerveEquiv.symm (congrArg FinPtd.of h)))))

/-- Its values are those of the colour at the images. -/
theorem valueTuple_startColourSheaf (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
      (toColourEnd.{u} n))
    (hc : toPoints (globalOperations χ hχ) _ (colourEnd.{u} n) ≫ v =
      (colourValue χ hχ n hv₀ : partSpace (globalOperations χ hχ) (colourEnd.{u} n) ⟶ _))
    (y) : valueTuple _ (⟨_, startColourSheaf_mem χ hχ n hv hG T⟩ :
        (QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌) y =
      tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y)) := by
  refine (valueTuple_eq_familyAt _ _ y).trans (congrArg tupleOf ?_)
  have e : familyAt (startColourSheaf χ hχ n hv hG T) =
      (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom ≫ T.target ≫ _ :=
    (familyAt_sectionsPullback _ _ _).trans (congrArg (_ ≫ ·)
      ((familyAt_sectionsPullback _ _ _).trans (congrArg (_ ≫ ·)
        ((familyAt_partValue hv _).trans hc))))
  exact (congrArg (fun φ => φ.app _ y) e).trans rfl

/-- **The colour is a member of the start of the Hecke map.** -/
theorem exists_startMember
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌))) =
      (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌))) :
    ∃ (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ) (toColourEnd.{u} n))
      (A : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham))
      (π : (actedSheaves χ hχ n hG).obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶
        ((toSheafColours _).obj A).1),
      IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) π ∧
        ∀ y, valueTuple _ A.as.as y =
          tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T⟩ := exists_partTransport (leftFibrations_globalOperations χ hχ hG) (toColourEnd.{u} n)
  have h : ((toSheafColours _).obj (hoObj (⟨_, startColourSheaf_mem χ hχ n hv hG T⟩ :
      (QCoh _ : SSet.{u + 1}) _⦋0⦌))).1 = (actedSheaves χ hχ n hG).obj
        ((T.pullFunctor (moduleFamilyProj k)).obj (valueObj hv (colourEnd.{u} n))) := rfl
  have key : ∀ (A : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham))
      (w : SectionsHo (moduleFamilyProj k)
        (dgPoints.algebra (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham))
      (π : (actedSheaves χ hχ n hG).obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶
        w),
      IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) π → ((toSheafColours _).obj A).1 = w →
      ∃ π' : (actedSheaves χ hχ n hG).obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶
        ((toSheafColours _).obj A).1,
          IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) π' := by
    rintro A _ π hπ rfl
    exact ⟨π, hπ⟩
  obtain ⟨π, hπ⟩ := key _ _ _ ((sectionsOperatorMap hq
    (operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom
    (operationSpaceIso_hom_base χ hχ hG _)).preservesUniversal
      _ (T.isUniversalArrow_valueHom_of_level_eq hq hv (Eq.refl _))) h
  exact ⟨T, _, π, hπ,
    valueTuple_startColourSheaf χ hχ n hv₀ hv hG T (toPoints_colourEnd_comp χ hχ n hv₀ hv hc)⟩

/-- **The product of the start of the Hecke map is acyclic over a set of points over whose images
the colour is.** -/
theorem homologyVanishes_startProduct
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌))) =
      (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)))
    {O : Set (chainPrestack χ hχ hG (actedOperation.{u} n)).obj}
    (hO : ∀ {a b}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hzero : ∀ T y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (j : ℤ) a,
      ((tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y))).obj a
        ).toDGModule.HomologyVanishes j)
    {M : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)}
    {m : (actedSheaves χ hχ n hG).obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶
      ((toSheafColours _).obj M).1}
    (hm : IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) m)
    (hsome : ∀ i, selection (x := (toSheafColours _).obj M) m i ≠ none)
    {y : (dgPoints (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : ClassicalPrestack.classicalPointAt y ∈ O) (j : ℤ) :
    ∀ a, ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes j := by
  obtain ⟨T, A, π, hπ, hA⟩ := exists_startMember χ hχ n hv₀ hv hG hc
  exact homologyVanishes_of_member hO hπ hm (fun i _ => hsome i)
    (fun w hw i => by rw [hA]; exact hzero T w hw i) hy j

end LanglandsTheory

end
