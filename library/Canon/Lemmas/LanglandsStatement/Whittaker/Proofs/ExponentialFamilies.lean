import Canon.Lemmas.InfinityCat.NerveComposite
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialPairs
import Canon.Lemmas.LanglandsStatement.Whittaker.PairInverse
import Canon.Lemmas.LanglandsStatement.Whittaker.ResolvedLinePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.SemifreeLinePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.ClassesFamily
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.LineLocality

/-!
# A sheaf with the exponential crystal on the resolved points

The crystal of the exponential connection, read on the resolved points of the de Rham prestack of
the line, is the restriction of a sheaf up to an invertible homotopy over the algebras.  The
homotopy gives at each element of a resolved algebra an invertible map of pairs from the value of
the sheaf to that of the crystal, natural on classes of degree zero.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.resolvedToSemifree k`: resolved elements among semifree ones;
* `DerivedGeometry.DeRhamLine.exists_sheaf_exponentialHomotopy`: the sheaf and the comparison.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace InfinityCat

/-- Maps to the chains of elements of a composite are known from their images in the base and
among the elements over the target. -/
theorem hom_ext_nerve_elements_comp {B B' : Type (u + 1)} [Category.{u} B] [Category.{u} B']
    (Φ : B ⥤ B') (G : B' ⥤ Type u) {T : SSet.{u + 1}} {f g : T ⟶ nerve (Φ ⋙ G).Elements}
    (h₁ : f ≫ nerveMap (CategoryOfElements.π (Φ ⋙ G)) =
      g ≫ nerveMap (CategoryOfElements.π (Φ ⋙ G)))
    (h₂ : f ≫ nerveMap (Functor.Elements.precomp Φ G) =
      g ≫ nerveMap (Functor.Elements.precomp Φ G)) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let s : ComposableArrows (Φ ⋙ G).Elements d.unop.len := f.app d x
  let t : ComposableArrows (Φ ⋙ G).Elements d.unop.len := g.app d x
  have g₁ : s ⋙ CategoryOfElements.π (Φ ⋙ G) = t ⋙ CategoryOfElements.π (Φ ⋙ G) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x
  have g₂ : s ⋙ Functor.Elements.precomp Φ G = t ⋙ Functor.Elements.precomp Φ G :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) x
  show s = t
  refine ComposableArrows.ext (fun i => Sigma.ext (Functor.congr_obj g₁ i)
    (Sigma.ext_iff.1 (Functor.congr_obj g₂ i)).2) fun i hi => ?_
  apply CategoryOfElements.ext
  refine Eq.trans ?_ (congrArg₂ (fun p q => p ≫ _ ≫ q)
    (elements_eqToHom_coe.{u, u + 1} _ _).symm
    (elements_eqToHom_coe.{u, u + 1} _ _).symm)
  exact Functor.congr_hom g₁ (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i)) :
    (⟨i, by omega⟩ : Fin (d.unop.len + 1)) ⟶ ⟨i + 1, by omega⟩)

end InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- An element of a reduced quotient of an algebra of finite type, as one of its resolution. -/
def resolvedToSemifree : (resolvedClasses k).Elements ⥤ (semifreeClasses k).Elements where
  obj r := ⟨(RanContractible.resolution k).obj r.1, r.2⟩
  map f := CategoryOfElements.homMk _ _ ((RanContractible.resolution k).map f.val) f.2
  map_id r := CategoryOfElements.ext _ _ _ ((RanContractible.resolution k).map_id r.1)
  map_comp f g :=
    CategoryOfElements.ext _ _ _ ((RanContractible.resolution k).map_comp f.val g.val)

/-- The exponential crystal at the elements, as a functor to semifree tuples. -/
abbrev resolvedExponential : (resolvedClasses k).Elements ⥤ SemifreeTuples k :=
  resolvedToFinitePoints k ⋙ (finitePoints k).ι ⋙ crystalFunctor (exponentialConnection k)

/-- It lies over the resolutions of the algebras. -/
theorem resolvedExponential_toAlgebra :
    (nerveMap (resolvedExponential k) ≫ SemifreeTuples.toFamily k) ≫ moduleFamilyToAlgebra k =
      nerveMap (CategoryOfElements.π (resolvedClasses k)) ≫
        RanContractible.resolutionPoints k := by
  refine Eq.trans ?_ (resolvedToFinitePoints_map k)
  let F := CategoryTheory.Prod.sectL (LinePoint k)
    ((ConnectionModule.single _).obj (exponentialConnection k))
  exact congrArg (nerveMap (resolvedToFinitePoints k ⋙ (finitePoints k).ι ⋙ F) ≫ ·)
    (connectionFamily_toAlgebra (k := k))

/-- It has one position. -/
theorem resolvedExponential_toNFin :
    (nerveMap (resolvedExponential k) ≫ SemifreeTuples.toFamily k) ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by
  let F := CategoryTheory.Prod.sectL (LinePoint k)
    ((ConnectionModule.single _).obj (exponentialConnection k))
  refine (congrArg (nerveMap (resolvedToFinitePoints k ⋙ (finitePoints k).ι ⋙ F) ≫ ·)
    (connectionFamily_toNFin (k := k))).trans ?_
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq rfl

/-- The dg points of the resolved elements. -/
def resolvedLinePointsMap : nerve (resolvedClasses k).Elements ⟶
    pullback (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
      (RanContractible.resolutionPoints k) :=
  pullback.lift (nerveMap (resolvedToSemifree k) ≫ linePoints k)
    (nerveMap (CategoryOfElements.π (resolvedClasses k)))
    ((Category.assoc _ _ _).trans (congrArg (nerveMap (resolvedToSemifree k) ≫ ·)
      (linePoints_algebra k)))

/-- A map to the elements is known from the algebras and the images among semifree ones. -/
theorem comp_eq_id_of_projections {c : pullback
      (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
      (RanContractible.resolutionPoints k) ⟶ nerve (resolvedClasses k).Elements}
    (h₁ : c ≫ nerveMap (CategoryOfElements.π (resolvedClasses k)) = pullback.snd _ _)
    (h₂ : c ≫ nerveMap (Functor.Elements.precomp (RanContractible.resolution.{u} k ⋙
          RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k)
          (forget (CommAlgCat.{u} k))) =
        resolvedInclusion k ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
          (fibreProduct (ClassicalPrestack.affineLine k).pointsProjection
            (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) :
    resolvedLinePointsMap k ≫ c = 𝟙 _ := by
  have e₁ : (resolvedLinePointsMap k ≫ c) ≫ nerveMap (CategoryOfElements.π (resolvedClasses k)) =
      nerveMap (CategoryOfElements.π (resolvedClasses k)) := by
    rw [Category.assoc, h₁]
    exact pullback.lift_snd _ _ _
  have e₂ : (resolvedLinePointsMap k ≫ c) ≫
      nerveMap (Functor.Elements.precomp (RanContractible.resolution.{u} k ⋙
          RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k)
          (forget (CommAlgCat.{u} k))) =
      nerveMap (Functor.Elements.precomp (RanContractible.resolution.{u} k ⋙
          RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k)
          (forget (CommAlgCat.{u} k))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (resolvedLinePointsMap k ≫ ·) h₂).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (nerveMap (resolvedToSemifree k) ≫ ·) (linePoints_classes k)).trans
      ((nerveMap_comp _ _).symm.trans (congrArg nerveMap rfl))
  exact hom_ext_nerve_elements_comp
    (RanContractible.resolution.{u} k ⋙ RanContractible.semifreePiZero k ⋙
      CommAlgCat.nilradicalReduction k) (forget (CommAlgCat.{u} k))
    (e₁.trans (Category.id_comp _).symm) (e₂.trans (Category.id_comp _).symm)

/-- **A sheaf with the exponential crystal on the resolved elements**, up to an invertible
homotopy over the algebras. -/
theorem exists_sheaf_exponentialHomotopy :
    ∃ (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
      (H : nerve (resolvedClasses k).Elements ⊗ Δ[1] ⟶ moduleFamily k),
      ι₀ ≫ H = nerveMap (resolvedToSemifree k) ≫ LanglandsStatement.classesFamily e ∧
        ι₁ ≫ H = nerveMap (resolvedExponential k) ≫ SemifreeTuples.toFamily k ∧
        H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
        H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
          nerveMap (CategoryOfElements.π (resolvedClasses k)) ≫
          RanContractible.resolutionPoints k ∧
        IsInvertibleTransformation H := by
  obtain ⟨c, h₁, h₂⟩ := exists_hom_resolvedPoints k (resolvedInclusion k) (pullback.snd _ _)
    pullback.condition
  let σ := c ≫ nerveMap (resolvedExponential k) ≫ SemifreeTuples.toFamily k
  have hσ : σ ≫ moduleFamilyProj k = lift (resolvedInclusion k ≫
      Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham)
      (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [moduleFamilyProj, comp_lift]
    refine congrArg₂ lift ?_ ?_
    · exact (Category.assoc c _ _).trans ((congrArg (c ≫ ·) (resolvedExponential_toAlgebra k)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans pullback.condition.symm)))
    · exact (Category.assoc c _ _).trans ((congrArg (c ≫ ·) (resolvedExponential_toNFin k)).trans
        (SSet.comp_const _ _))
  have he : ∀ ε, IsCoCartesianEdge (moduleFamilyProj k) (σ.app _ ε) := fun ε => by
    let E : ComposableArrows (resolvedClasses k).Elements 1 := c.app (op ⦋1⦌) ε
    let f := (finitePoints k).ι.map ((resolvedToFinitePoints k).map E.hom)
    have hE : σ.app (op ⦋1⦌) ε =
        SemifreeTuples.edge ((crystalFunctor (exponentialConnection k)).map f) :=
      congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [hE]
    exact isCoCartesianEdge_connectionModel _ f
  obtain ⟨e, h, i₀, i₁, hp, hh⟩ := exists_sheaf_of_resolvedSection k σ hσ he
  refine ⟨e, resolvedLinePointsMap k ▷ Δ[1] ≫ h, ?_, ?_, ?_, ?_, fun r => ?_⟩
  · rw [ι₀_comp_assoc, i₀, resolvedInclusion, resolvedLinePointsMap, pullback.lift_fst_assoc,
      Category.assoc]
    rfl
  · rw [ι₁_comp_assoc, i₁]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (comp_eq_id_of_projections k h₁ h₂)).trans (Category.id_comp _))
  · have w := hp =≫ snd _ _
    simp only [moduleFamilyProj, Category.assoc, lift_snd, SSet.comp_const] at w
    rw [Category.assoc, w, SSet.comp_const]
  · have w := hp =≫ fst _ _
    simp only [moduleFamilyProj, Category.assoc, lift_fst] at w
    rw [Category.assoc, w, whiskerRight_fst_assoc, resolvedInclusion, pullback.condition,
      resolvedLinePointsMap, pullback.lift_snd_assoc]
  · refine isInvertibleEdge_of_edge_eq ?_ (hh ((resolvedLinePointsMap k).app _ r))
    refine congrArg SSet.yonedaEquiv ?_
    rw [lift_whiskerRight_assoc, SSet.const_comp]

end DerivedGeometry.DeRhamLine

end
