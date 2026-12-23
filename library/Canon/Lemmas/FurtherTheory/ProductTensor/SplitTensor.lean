import Canon.Lemmas.FurtherTheory.ProductTensor.BarSplitting
import Canon.Lemmas.InfinityCat.FunctorSmallColimits

/-!
# Relative tensor products of modules that split

Let a right module over `A` split by linear functors into pieces, each object being the sum of its
pieces, and let an infinity-category `T` split likewise into the relative tensor products of the
pieces with a left module `N`.  Then `T` is the relative tensor product of the module with `N`.

## Main results

* `FurtherTheory.isStableRelativeTensor_of_splitting`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat CobordismGeneral.Localisation

noncomputable section

namespace FurtherTheory

variable {J : Type u} {A M N T : SSet.{u}} {Y S : J → SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {r : M ⟶ A} {r' : ∀ j, Y j ⟶ A} {l : N ⟶ A}

/-- **Relative tensor products of modules that split.** -/
theorem isStableRelativeTensor_of_splitting [Small.{w} J] (hr : IsCoCartesianFibration (r ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hr' : ∀ j, IsCoCartesianFibration (r' j ≫ p))
    (hrc' : ∀ j e, IsCoCartesianEdge (r' j ≫ p) e → IsCoCartesianEdge p ((r' j).app _ e))
    (hl : IsLeftTensored p l) {s : Splitting M Y}
    (hproj : ∀ j, IsLinearFunctor p r (r' j) (s.proj j))
    (hincl : ∀ j, IsLinearFunctor p (r' j) r (s.incl j))
    (hcyl : ∀ j, s.cyl j ≫ r = fst M Δ[1] ≫ r)
    (hs : (s.fibre (q := r ≫ p) (q' := fun j => r' j ≫ p)
      (fun j => by rw [← Category.assoc, (hproj j).1])
      (fun j => by rw [← Category.assoc, (hincl j).1])
      (fun j => by rw [← Category.assoc, hcyl, Category.assoc]) (NDelta.pt fun _ => ⦋0⦌)).IsAdditive
        (𝟙 _))
    (hc : ∀ j, SSet.PreservesSmallColimits.{w} (hincl j).underlying)
    {P : ∀ j, pullback (r' j) l ⟶ S j} (hP : ∀ j, IsStableRelativeTensor.{w} p (r' j) l (P j))
    {t : Splitting T S} (ht : t.IsAdditive (𝟙 T))
    (htp : ∀ j, SSet.PreservesSmallColimits.{w} (t.proj j))
    (hti : ∀ j, SSet.PreservesSmallColimits.{w} (t.incl j)) {Q : pullback r l ⟶ T}
    (hQ : IsBalancedCocontinuous.{w} p r l Q)
    (hQp : ∀ j, Q ≫ t.proj j = moduleBarMap l (hproj j).1 ≫ P j)
    (hQi : ∀ j, NatEquiv (moduleBarMap l (hincl j).1 ≫ Q) (P j ≫ t.incl j))
    (hT : ∃ _ : T.Quasicategory, InfinityCat.IsPresentable.{w} T) (hTs : SSet.IsStableCategory T) :
    IsStableRelativeTensor.{w} p r l Q := by
  obtain ⟨_, hTp⟩ := id hT
  refine ⟨hT, hTs, hQ, fun E _ hE hEs => ?_⟩
  have hE' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hE.hasColimitsOfShape hK
  have hJ : ∀ n, Small.{w} ((DiscreteDiagram.sset J).obj n) := fun _ => ‹_›
  have hTe := fun j => (hP j).2.2.2 E ‹_› hE hEs
  refine Splitting.restrictsToEquivalence (hE' _ hJ) (s := barSplitting l s (fun j => (hproj j).1)
    (fun j => (hincl j).1) hcyl) (t := t) (fun j => hTe j) hQp hQi (fun v hv => ?_)
    (fun j v hv => ?_) (fun j v hv => ?_) (fun j v hv => ?_)
    (fun h x hh hj => preservesSmallColimits_of_isColimitCocone hE' hJ hh hj)
    (fun v hv => isAdditive_barSplitting hr hrc hr' hrc' hl hproj hincl hcyl hs hv) fun v hv x => ?_
  · change IsBalancedCocontinuous.{w} p r l
      (homOfVertex (((MonoidalClosed.pre Q).app E).app (op ⦋0⦌) v))
    rw [homOfVertex_pre]
    exact hQ.comp hv
  · change IsBalancedCocontinuous.{w} p (r' j) l
      (homOfVertex (((MonoidalClosed.pre (moduleBarMap l (hincl j).1)).app E).app (op ⦋0⦌) v))
    rw [homOfVertex_pre]
    exact isBalancedCocontinuous_moduleBarMap_comp (hr' j) (hrc' j) hl (hincl j) (hc j) hv
  · change SSet.PreservesSmallColimits.{w}
      (homOfVertex (((MonoidalClosed.pre (t.incl j)).app E).app (op ⦋0⦌) v))
    rw [homOfVertex_pre]
    exact PresentableObj.preservesSmallColimits_comp (hti j) hv
  · change SSet.PreservesSmallColimits.{w}
      (homOfVertex (((MonoidalClosed.pre (t.proj j)).app E).app (op ⦋0⦌) v))
    rw [homOfVertex_pre]
    exact PresentableObj.preservesSmallColimits_comp (htp j) hv
  · have h := (preservesSmallColimits_iff _).1 hv _ hJ _ _ (ht x)
    rwa [Category.comp_id] at h

end FurtherTheory
