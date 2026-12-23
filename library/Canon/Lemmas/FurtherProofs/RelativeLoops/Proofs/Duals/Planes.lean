import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsPlane
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Basic
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Main
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells

/-!
# The planes of the diagram with new objects

Replace the objects of a symmetric monoidal diagram `D` of complete fold Segal spaces by a functor
`Q` marked by the tuples of integers. The planes of 1-morphisms and 2-morphisms of the new diagram
are pinned and satisfy the Segal condition, their objects have inverses for the tensor product, and
their edges have left adjoints if the 1-morphisms of `D` have them.

## Main definitions

* `FurtherProofs.RelativeLoops.repointedPlanes g`: the planes.

## Main results

* `FurtherProofs.RelativeLoops.isPinned_repointedPlanes`
* `FurtherProofs.RelativeLoops.segalDiagram_simplexDiagram_repointedPlanes`
* `FurtherProofs.RelativeLoops.hasInverse_repointedPlanes`
* `FurtherProofs.RelativeLoops.exists_isAdjointPair_repointedPlanes`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers BraidedDualizability.FramedPart HigherCat.Bridge

/-- An object of a diagram of categories over `Γ` whose objects are marked by tuples of integers
has an inverse for the tensor product. -/
theorem hasInverse_of_marks {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P)
    (σ : ∀ m : ℕ, gammaLevel P m → Fin m → ℤ)
    (hσ : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (x : gammaLevel P m),
      σ k ((gammaPr P f).obj x) = integerTuples.map f (σ m x))
    (hsurj : ∀ a : Fin 2 → ℤ, ∃ x, σ 2 x = a)
    (hiso : ∀ x y : gammaLevel P 1, σ 1 x = σ 1 y → Nonempty (x ≅ y)) (x : gammaLevel P 1) :
    HasInverse hP x := by
  obtain ⟨Z, hZ⟩ := hsurj ![σ 1 x 0, - σ 1 x 0]
  obtain ⟨i⟩ := hiso x ((gammaPr P (SegalGamma.segalMorphism 2 0)).obj Z) (by
    rw [hσ, hZ, map_segalMorphism]
    funext j
    rw [Subsingleton.elim j 0]
    rfl)
  obtain ⟨j⟩ := hiso ((gammaPr P gammaFold).obj Z) hP.unitObj (by
    rw [hσ, hσ, hZ]
    funext j
    rw [Subsingleton.elim j 0]
    have h (q r : ℤ) : gammaPush gammaFold.hom.toFun ![q, r] 0 = q + r := by
      rw [gammaPush, Fin.sum_univ_two]
      rfl
    exact (h _ _).trans (add_neg_cancel _))
  exact ⟨_, ⟨hP.foldIso SegalDiagram.split₂ i (Iso.refl _) ≪≫ j⟩⟩

/-- The cells of dimension one of a simplicial object read as an n-uple simplicial space. -/
noncomputable def joinFirstPlaneIso {n : ℕ}
    (S : SimplicialObject (NUpleSimplicialSpace.{u} (n + 1))) :
    ((joinFirst (n + 1)).obj S).cells 1 ≅
      S ⋙ (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex (n + 1))).op :=
  haveI e : ((joinFirst (n + 1)).obj S).cells 1 =
      Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
        ((𝟭 SimplexCategory).prod (sliceFunctor 0 (zeroIndex (n + 1))) ⋙ consFunctor (n + 1)).op ⋙
          (joinFirst (n + 1)).obj S) := by
    unfold NUpleSimplicialSpace.cells
    rw [← cellIndexFunctor_one_eq]
  eqToIso e ≪≫ NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (S.map (𝟙 a)).app _ ≫ (S.obj _).map _ = _
    rw [S.map_id]
    exact Category.id_comp _)) (by
    intro a a' h
    refine NatTrans.ext (funext fun b => ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (S.map h).app _ ≫ (S.obj _).map _ = _
    refine Eq.trans (congrArg _ ?_) (Category.comp_id _)
    refine Eq.trans (congrArg _ ?_) ((S.obj _).map_id _)
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    exact congrArg (fun t => t j) ((sliceFunctor 0 (zeroIndex (n + 1))).map_id _))

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} {Q : SegalGamma ⥤ SSet.{0}}
  (g : Q ⟶ D ⋙ objectSpace (n + 1)) (μ : Q ⟶ integerTuples ⋙ discrete)

/-- The planes of 1-morphisms and 2-morphisms of the diagram with the new objects. -/
noncomputable abbrev repointedPlanes : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{0}) :=
  repointedLevels D g ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex (n + 1))).op)

/-- The marks of the objects of the planes. -/
noncomputable def planeMark (m : SegalGamma) :
    ((repointedPlanes g).obj m) _⦋0⦌ ⟶ discreteSpace (integerTuples.obj m) where
  app b := hoPullback.snd (vertexLegAt D m (op ⦋0⦌) ((sliceFunctor 0 (zeroIndex (n + 1))).op.obj b))
      ((vertexPower.obj (op ⦋0⦌)).map
        (markAt D g m ((sliceFunctor 0 (zeroIndex (n + 1))).op.obj b))) ≫
    vertexPower.π (op ⦋0⦌) (Q.obj m) 0 ≫ μ.app m
  naturality b b' β := by
    let Ψ := Prod.mkHom (𝟙 (m, op ⦋0⦌)) ((sliceFunctor 0 (zeroIndex (n + 1))).op.map β)
    have h := (hoPullback.map_snd _ _ _ ((vertexLegs D).naturality Ψ).symm
      ((markLegs D g).naturality Ψ).symm).trans (congrArg (_ ≫ ·) (uncurry_map_later _ _ _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.comp_id _).symm)

/-- The maps of planes push the marks of objects forward. -/
theorem markOf_mapPoint {m m' : SegalGamma} (f : m ⟶ m')
    (x : levelPoint ((repointedPlanes g).obj m) 0) :
    markOf (planeMark g μ m') (mapPoint ((repointedPlanes g).map f) x) =
      integerTuples.map f (markOf (planeMark g μ m) x) := by
  let k := (sliceFunctor 0 (zeroIndex (n + 1))).op.obj (op ⦋0⦌)
  let Ψ := Prod.mkHom (Prod.mkHom f (𝟙 (op ⦋0⦌))) (𝟙 k)
  have h := (hoPullback.map_snd _ _ _ ((vertexLegs D).naturality Ψ).symm
    ((markLegs D g).naturality Ψ).symm).trans (congrArg (_ ≫ ·) (uncurry_map_index _ _ _ _))
  have e : (((repointedPlanes g).map f).app (op ⦋0⦌)).app (op ⦋0⦌) ≫
      (planeMark g μ m').app (op ⦋0⦌) =
        (planeMark g μ m).app (op ⦋0⦌) ≫ discrete.map (integerTuples.map f) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (vertexPower.map_π _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (μ.naturality f))
      (Category.assoc _ _ _).symm)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) e

/-- The planes are marked. -/
theorem isMarked_planeMark (hD : IsSymmetricMonoidal D) (kQ : ∀ m, SSet.KanComplex (Q.obj m))
    (hμ : ∀ m, IsWeakEquivalence (μ.app m)) (m : SegalGamma) : IsMarked (planeMark g μ m) where
  row a :=
    have := kQ m
    isSegalSpace_slice_repointedLevels a 0 _ (((hD.1 m).curry_obj a.unop).1 0 _)
      (((hD.1 m).curry_obj ⦋0⦌).1 0 _)
  column b := by
    have := kQ m
    refine isSegalSpace_repointedLevels_comp_evaluation _ ?_
    have h := (hD.1 m).1 0 ((consFunctor (n + 1)).obj
      (⦋0⦌, (sliceFunctor 0 (zeroIndex (n + 1))).obj b.unop))
    rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
    exact h
  mark b := by
    let k := (sliceFunctor 0 (zeroIndex (n + 1))).op.obj b
    have : IsIso (vertexLegAt D m (op ⦋0⦌) k) :=
      isIso_vertexMaps_app_app_zero ((splitFirst (n + 1)).obj (D.obj m)) k
    have := isIso_vertexPower_π_zero (Q.obj m)
    exact (isWeakEquivalence_hoPullback_snd_of_isIso (vertexLegAt D m (op ⦋0⦌) k) _).comp
      ((isWeakEquivalence_of_isIso (vertexPower.π (op ⦋0⦌) (Q.obj m) 0)).comp (hμ m))

section

variable (hD : IsSymmetricMonoidal D) (kQ : ∀ m, SSet.KanComplex (Q.obj m))
  (hμ : ∀ m, IsWeakEquivalence (μ.app m))

include hD kQ hμ

/-- The planes are pinned. -/
theorem isPinned_repointedPlanes (m : SegalGamma) : IsPinned ((repointedPlanes g).obj m) :=
  (isMarked_planeMark g μ hD kQ hμ m).isPinned

/-- The homotopy categories of the simplices of the planes satisfy the Segal condition. -/
theorem segalDiagram_simplexDiagram_repointedPlanes (l : ℕ) :
    SegalDiagram (simplexDiagram (isPinned_repointedPlanes g μ hD kQ hμ) l) := fun p =>
  HoPoint.isEquivalence_pi' (ι := Fin p)
    (W := fun _ => ((repointedPlanes g).obj (1 : ℕ)) _⦋l⦌)
    ((isPinned_repointedPlanes g μ hD kQ hμ _).segal l)
    (fun _ => (isPinned_repointedPlanes g μ hD kQ hμ _).segal l)
    (fun β => ((repointedPlanes g).map (SegalGamma.segalMorphism p β)).app (op ⦋l⦌))
    (fun b => isWeakEquivalence_pi_lift_repointed_map (SegalGamma.segalMorphism p)
      (fun m K => (hD.1 m).1.kanComplex_obj 0 K.unop) kQ (hD.2 p)
      (isWeakEquivalence_segal_of_mark kQ μ hμ bijective_integerTuples p)
      (op ((consFunctor (n + 1)).obj (⦋l⦌, (sliceFunctor 0 (zeroIndex (n + 1))).obj b.unop))))

/-- The objects of the planes have inverses for the tensor product. -/
theorem hasInverse_repointedPlanes
    (x : gammaLevel (simplexDiagram (isPinned_repointedPlanes g μ hD kQ hμ) 0) 1) :
    HasInverse (segalDiagram_simplexDiagram_repointedPlanes g μ hD kQ hμ 0) x :=
  hasInverse_of_marks (segalDiagram_simplexDiagram_repointedPlanes g μ hD kQ hμ 0)
    (fun m y => markOf (planeMark g μ m) y.point)
    (fun f y => markOf_mapPoint g μ f y.point)
    (fun a => by
      obtain ⟨y, hy⟩ := CobordismLow.DimensionTwo.DualPart.exists_markOf_eq
        (h := isMarked_planeMark g μ hD kQ hμ (2 : ℕ)) ⟨a⟩
      exact ⟨⟨y⟩, hy⟩)
    (fun y z h => (isMarked_planeMark g μ hD kQ hμ (1 : ℕ)).nonempty_iso_of_mark_eq h) x

end

/-- The edges of the planes have left adjoints. -/
theorem exists_isAdjointPair_repointedPlanes {m : SegalGamma} [SSet.KanComplex (Q.obj m)]
    (hD : IsCompleteNFoldSegal (D.obj m)) (hA : AdmitsAdjoints 1 (D.obj m))
    (f : levelPoint ((repointedPlanes g).obj m) 1) :
    ∃ l, AdmitsAdjoints.IsAdjointPair ((repointedPlanes g).obj m) l f := by
  obtain ⟨ι⟩ : Nonempty (((repointed D g).obj m).cells 1 ≅ (repointedPlanes g).obj m) :=
    ⟨joinFirstPlaneIso ((repointedLevels D g).obj m)⟩
  let f' : levelPoint (((repointed D g).obj m).cells 1) 1 := mapPoint ι.inv f
  have hf : mapPoint ι.hom f' = f :=
    congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) ι.inv_hom_id
  obtain ⟨⟨l, hl⟩, -⟩ := hA (mapPoint (cellsMap 1 ((repointedι D g).app m)) f')
  obtain ⟨l₀, hl₀, -⟩ := CobordismGeneral.Algebras.exists_isAdjointPair_left_of_map _
    (isNFoldSegal_repointed hD.1) hD
    (isWeakEquivalence_homSpaceMap_repointedι fun K => hD.2.1 K.unop) f' hl
  exact ⟨_, (congrArg (AdmitsAdjoints.IsAdjointPair _ _) hf).mp
    (CobordismLow.DualLink.isAdjointPair_map ι.hom hl₀)⟩

end FurtherProofs.RelativeLoops
