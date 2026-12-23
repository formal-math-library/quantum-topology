import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadVertices

/-!
# The graphs of finite subsets read from tuples

Let the tuples over the operations of a category have finite subsets of their entries, naturally in
the operations and the algebras.  If the outputs of these operations see graphs, then the points of
the curve in the graphs of these subsets count at the tuples.

## Main results

* `FurtherNotions.seesPoints_readDeRham`: the graphs of the subsets count.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction LanglandsTheory.ModuleLabels SatakeTheory
open LanglandsTheory.SpectralFibration (tupleChains SeesGraphs slotSupports_iff pairPointFunctor)
open LanglandsSpectral (ranIncidencePoint ranIncidence markedInGraphs homotopy_ext_of_start)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : Type (u + 1)}
  [Category.{0} C] {T : C ⥤ HeckeOperation.{u}} {F : CommAlgCat.{u} k ⥤ Type u}
  {K : SSet.{u + 1}}

/-- Points read from tuples depend on the operations and the tuples alone. -/
theorem readDeRham_eq (α : operationOver k T ⋙ heckeTupleFunctor X ⟶ pointsOver C F)
    {c c' : K ⟶ nerve C} {q q' : K ⟶ (heckeTuples X).left} (hc : c = c') (hq : q = q')
    (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)
    (h' : c' ≫ nerveMap T = q' ≫ (heckeTuples X).hom ≫ fst _ _) :
    readDeRham α h = readDeRham α h' := by
  subst hc hq
  rfl

variable {c : K ⟶ nerve C} {q : K ⟶ (heckeTuples X).left}
  (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)
  (α : operationOver k T ⋙ heckeTupleFunctor X ⟶
    pointsOver C (finiteSubsets (Prestack.algebraPoints X)))

/-- A point in the graphs of a finite subset of the entries of a tuple counts at the tuple, when the
output sees graphs. -/
private theorem exists_subsetSupport (hs : ∀ a, SeesGraphs (outputSlot (T.obj a)))
    (hα : ∀ p (x : HeckeTuple X ((operationOver k T).obj p)),
      (α.app p ⟨x⟩).down.1 ⊆ Set.range x.1) {a : (operationOver k T ⋙ heckeTupleFunctor X).Elements}
    {b : (markedInGraphs X).toFunctor.Elements} (hab : (readElements α).obj a =
      (CategoryOfElements.map ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)).obj b) :
    ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e =
        (Functor.Elements.precomp (operationOver k T) (heckeTupleFunctor X)).obj a ∧
      (pairPointFunctor X).obj e = ⟨b.1, b.2.1.2 PUnit.unit⟩ := by
  obtain ⟨⟨a₀, R⟩, ⟨x⟩⟩ := a
  obtain ⟨R', ⟨⟨S, y⟩, hy⟩⟩ := b
  obtain ⟨rfl, hS⟩ := Sigma.mk.inj hab
  refine ⟨⟨(T.obj a₀, R), ⟨(x, y PUnit.unit)⟩⟩,
    (slotSupports_iff _ _ _).2 (Or.inr ⟨hs a₀, fun t => ?_⟩), rfl, rfl⟩
  obtain ⟨⟨z, hz⟩, hi⟩ := hy t
  obtain ⟨i, rfl⟩ := hα (a₀, R) x ((congrArg Subtype.val (eq_of_heq hS)).ge hz)
  exact ⟨i, hi⟩

/-- **The graphs of finite subsets of the entries of tuples count** at them, when the outputs of the
operations see graphs. -/
theorem seesPoints_readDeRham (hs : ∀ a, SeesGraphs (outputSlot (T.obj a)))
    (hα : ∀ p (x : HeckeTuple X ((operationOver k T).obj p)),
      (α.app p ⟨x⟩).down.1 ⊆ Set.range x.1) :
    SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) q (readDeRham α h) where
  algebras := readDeRham_proj α h
  counts r h₀ hr m := by
    let τ := readDeRham α h
    let N := ranIncidence X
    let p := triplePoint τ N.hom
    have hc : (fst _ _ ≫ p ≫ c) ≫ nerveMap T = toHomotopy r ≫ (heckeTuples X).hom ≫ fst _ _ := by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) hr).trans (lift_fst _ _))).symm
      exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) h).trans (Category.assoc _ _ _).symm)))
    have hp : (p ≫ c) ≫ nerveMap T = (p ≫ q) ≫ (heckeTuples X).hom ≫ fst _ _ :=
      (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) h).trans (Category.assoc _ _ _).symm)
    have hi : ∀ i : arrowTriples τ N.hom ⟶ arrowTriples τ N.hom ⊗ Δ[1], (i ≫ fst _ _ ≫ p ≫ c) ≫
        nerveMap T = (i ≫ toHomotopy r) ≫ (heckeTuples X).hom ≫ fst _ _ := fun i =>
      (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hc).trans (Category.assoc _ _ _).symm)
    have key : readDeRham α hc = toHomotopy (tripleArrow τ N.hom) := by
      refine homotopy_ext_of_start (Prestack.isDiscreteLeftFibration_functorDeRham _) ?_ ?_
      · refine (readDeRham_proj α hc).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ snd _ _) hr).trans (lift_snd _ _)))
      · refine (comp_readDeRham α hc ι₀ (hi ι₀)).trans ?_
        refine (readDeRham_eq α (ι₀_fst_assoc _ _) ((comp_source r).symm.trans h₀) (hi ι₀)
          hp).trans ?_
        refine (comp_readDeRham α h p hp).symm.trans ?_
        exact (triplePoint_comp τ N.hom).trans (comp_source _)
    have hend : (p ≫ c) ≫ nerveMap T = (r ≫ target _) ≫ (heckeTuples X).hom ≫ fst _ _ :=
      (congrArg (· ≫ nerveMap T) (ι₁_fst_assoc _ _).symm).trans ((hi ι₁).trans
        (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) (comp_target r).symm))
    have hτ : readDeRham α hend = tripleEnd τ N.hom ≫ N.hom := by
      refine (readDeRham_eq α (ι₁_fst_assoc _ _).symm (comp_target r) hend (hi ι₁)).trans ?_
      refine (comp_readDeRham α hc ι₁ (hi ι₁)).symm.trans ((congrArg (ι₁ ≫ ·) key).trans ?_)
      exact (comp_target _).symm.trans (tripleArrow_comp τ N.hom)
    obtain ⟨a, ha⟩ : ∃ a, nerveEquiv ((OutputReading.elements hend).app _ m) = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, nerveEquiv ((tripleEnd τ N.hom ≫
      deRhamElements (markedInGraphs X).toFunctor).app _ m) = b := ⟨_, rfl⟩
    have hab : (readElements α).obj a = (CategoryOfElements.map
        ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)).obj b := by
      subst ha hb
      refine (congrArg (fun f : arrowTriples τ N.hom ⟶ _ => nerveEquiv (f.app _ m))
        ((readDeRham_elements α hend).symm.trans (congrArg (· ≫ deRhamElements _) hτ))).trans ?_
      rfl
    obtain ⟨e, he, h₁, h₂⟩ := exists_subsetSupport α hs hα hab
    subst ha hb
    exact ⟨e, he, h₁.trans (congrArg (fun f : arrowTriples τ N.hom ⟶ _ => nerveEquiv (f.app _ m))
      (OutputReading.elements_precomp hend)), h₂⟩

end FurtherNotions

end
