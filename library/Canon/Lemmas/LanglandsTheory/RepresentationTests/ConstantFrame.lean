import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Frames at the constant maps to two points

For the prestack with two points and a constant map from a classifying prestack, the constant maps
from the neighbourhood of the one point of `Spec k` have frames.

## Main results

* `LanglandsTheory.nonempty_torsorFrame_partVertex`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement
open LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

variable (k) in
/-- The map from a classifying prestack to one of two points. -/
def constantClassifying (H : Type u) [CommRing H] [HopfAlgebra k H] (b : Bool) :
    classifyingPoints k H ⟶ (twoPoints k).obj :=
  Over.homMk ((classifyingPoints k H).hom ≫ pointSection k b)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointSection_proj b)).trans
      (Category.comp_id _)))

/-- A vertex of the two points is determined by its algebra and its value. -/
theorem eq_of_whichPoint (x x' : (twoPoints k).points _⦋0⦌)
    (hp : (twoPoints k).proj.app _ x = (twoPoints k).proj.app _ x')
    (hb : whichPoint.app _ x = whichPoint.app _ x') : x = x' := by
  have hc := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := animatedAlgebras.reducedPiZero k)
      (g := nerveMap (CategoryOfElements.π
        ((Functor.const (CommAlgCat.{u} k)).obj (ULift.{u + 1} Bool))))) (op ⦋0⦌)) z
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm))
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hp
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm))
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ComposableArrows.ext₀ (Sigma.ext ?_ (heq_of_eq hb))
    exact congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
      ((hc x).symm.trans ((congrArg ((animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)) hp).trans
        (hc x')))

/-- A vertex over an algebra with the value `b` is the section `b` there. -/
theorem eq_pointSection (x : (twoPoints k).points _⦋0⦌) (b : Bool)
    (hb : whichPoint.app _ x = ⟨b⟩) :
    x = (pointSection k b).app _ ((twoPoints k).proj.app _ x) :=
  eq_of_whichPoint _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSection_proj b)
    (op ⦋0⦌)) _).symm (hb.trans (whichPoint_pointSection b _).symm)

/-- A map followed by a map to a power given by its members. -/
theorem comp_powerLift {W : Prestack k} {m : ℕ} {T T' : Over (animatedAlgebras k)} (g : T' ⟶ T)
    (f : Fin m → (T.left ⟶ W.points)) (h : labelFamily f ≫ W.obj.hom = snd _ _ ≫ T.hom)
    (f' : Fin m → (T'.left ⟶ W.points)) (h' : labelFamily f' ≫ W.obj.hom = snd _ _ ≫ T'.hom)
    (e : ∀ i, g.left ≫ f i = f' i) :
    g ≫ fibrewisePower.lift (labelFamily f) h = fibrewisePower.lift (labelFamily f') h' := by
  refine fibrewisePower.hom_ext (Eq.trans ?_ (fibrewisePower.lift_ev _ _).symm)
  rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    fibrewisePower.lift_ev]
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e x.1.down) d) x.2

variable [CharZero k]

variable (k) in
/-- The animated algebras as points of a power of the two points, all equal to one of them. -/
def constantPower (b : Bool) (m : ℕ) :
    Over.mk (𝟙 (animatedAlgebras k)) ⟶ (prestackPower (twoPoints k) m).obj :=
  fibrewisePower.lift (labelFamily fun _ => pointSection k b)
    (labelFamily_comp _ _ _ fun _ => pointSection_proj b)

omit [CharZero k] in
/-- The map of classifying prestacks to a power is constant. -/
theorem powerClassifyingMap_constant (H : Type u) [CommRing H] [HopfAlgebra k H] (b : Bool)
    (m : ℕ) : (powerClassifyingMap (constantClassifying k H b) m).left =
      (powerClassifying k H m).hom ≫ (constantPower k b m).left := by
  refine congrArg Over.Hom.left (show powerClassifyingMap (constantClassifying k H b) m =
    Over.homMk (V := Over.mk (𝟙 (animatedAlgebras k))) (powerClassifying k H m).hom
      (Category.comp_id _) ≫ constantPower k b m from
      (comp_powerLift _ _ _ _ _ fun i => ?_).symm)
  exact (congrArg (· ≫ pointSection k b) (Over.w
    (powerClassifyingProj (k := k) (H := H) i))).symm.trans
    (Category.assoc _ _ _)

/-- The algebra of a constant map on the neighbourhood is the ground algebra. -/
theorem algebra_partVertex (b : Bool) :
    partVertex k b ≫ wholePartPoints.algebra (spectrum k) (twoPoints k) 0 =
      SSet.yonedaEquiv.symm (groundPoint k) := by
  rw [partVertex, pullback.lift_snd_assoc]
  exact pullback.lift_snd _ _ _

/-- Its bundle at the marked point is the constant. -/
theorem markedValue_partVertex (b : Bool) (i : Fin 1) :
    partVertex k b ≫ markedValue (spectrum k) (twoPoints k) 0 i =
      (SSet.yonedaEquiv.symm (groundPoint k) ≫ toAnimated k) ≫ pointSection k b := by
  obtain rfl := Fin.fin_one_eq_zero i
  have hp : partVertex k b ≫ markedValue (spectrum k) (twoPoints k) 0 0 ≫ (twoPoints k).proj =
      SSet.yonedaEquiv.symm (groundPoint k) ≫ toAnimated k :=
    (congrArg (partVertex k b ≫ ·) (markedValue_proj (spectrum k) (twoPoints k) 0 0)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) (algebra_partVertex b)))
  rw [← hp, ← Category.assoc]
  generalize hg : partVertex k b ≫ markedValue (spectrum k) (twoPoints k) 0 0 = g
  have hw : whichPoint.app _ (SSet.yonedaEquiv g) = ⟨b⟩ := by
    rw [← hg, SSet.yonedaEquiv_comp]
    exact whichPoint_markedValue k b
  refine SSet.yonedaEquiv.injective ((eq_pointSection _ b hw).trans ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]

omit [CharZero k] in
/-- Members of a map to a power that are constant along a map make it constant there. -/
theorem comp_lift_eq_constantPower {A Δ' : SSet.{u + 1}} (a : A ⟶ animatedAlgebras k) {m : ℕ}
    (f : Fin m → (A ⟶ (twoPoints k).points))
    (hf : labelFamily f ≫ (twoPoints k).obj.hom = snd _ _ ≫ a) (v : Δ' ⟶ A)
    (t : Δ' ⟶ animatedAlgebras k) (ht : v ≫ a = t) (b : Bool)
    (e : ∀ i, v ≫ f i = t ≫ pointSection k b) :
    v ≫ (fibrewisePower.lift (T := Over.mk a) (labelFamily f) hf).left =
      t ≫ (constantPower k b m).left := by
  have h' : labelFamily (fun _ : Fin m => t ≫ pointSection k b) ≫ (twoPoints k).obj.hom =
      snd _ _ ≫ (Over.mk t).hom :=
    labelFamily_comp _ _ _ fun i => (Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) (pointSection_proj b)).trans (Category.comp_id _))
  exact congrArg Over.Hom.left
    ((comp_powerLift (Over.homMk (U := Over.mk t) (V := Over.mk a) v ht) f hf _ h' e).trans
      (comp_powerLift (Over.homMk (U := Over.mk t) (V := Over.mk (𝟙 (animatedAlgebras k))) t
        (Category.comp_id _)) (fun _ => pointSection k b) _ _ h' fun _ => rfl).symm)

/-- At a constant map on the neighbourhood the bundles at the marked points are the constant
power at the ground algebra. -/
theorem markedEvaluation_partVertex (b : Bool) :
    ((markedEvaluation (spectrum k) (twoPoints k) 0).app _
        (SSet.yonedaEquiv (partVertex k b))).1.1 =
      (constantPower k b (0 + 1)).left.app _ (groundAnimated k) := by
  have key := comp_lift_eq_constantPower
    (wholePartPoints.algebra (spectrum k) (twoPoints k) 0 ≫ toAnimated k)
    (fun i => markedValue (spectrum k) (twoPoints k) 0 i)
    (labelFamily_comp _ _ _ fun i => markedValue_proj (spectrum k) (twoPoints k) 0 i)
    (partVertex k b) (SSet.yonedaEquiv.symm (groundPoint k) ≫ toAnimated k)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) (algebra_partVertex b))) b
    (markedValue_partVertex b)
  refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv key).trans ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _))))))
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- A constant map on the neighbourhood has a frame. -/
theorem nonempty_torsorFrame_partVertex (H : Type u) [CommRing H] [HopfAlgebra k H] (b : Bool) :
    Nonempty (TorsorFrame (powerClassifyingMap (constantClassifying k H b) (0 + 1))
      ((markedEvaluation (spectrum k) (twoPoints k) 0).app _
        (SSet.yonedaEquiv (partVertex k b)))) := by
  obtain ⟨e⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  let o : PowerTorsor k H (0 + 1) := ⟨CommAlgCat.of k k, PUnit.unit⟩
  have ho : (powerClassifying k H (0 + 1)).hom.app (op ⦋0⦌) (ComposableArrows.mk₀ o) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let g := e.map (constantPower k b (0 + 1)).left
  refine ⟨⟨o, SSet.Edge.mk g.edge (g.src_eq.trans ?_)
    (g.tgt_eq.trans (markedEvaluation_partVertex b).symm)⟩⟩
  rw [powerClassifyingMap_constant]
  exact (congrArg ((constantPower k b (0 + 1)).left.app (op ⦋0⦌)) ho).symm

end LanglandsTheory

end
