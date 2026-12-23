import Canon.Lemmas.InfinityCat.MappingBaseChange
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.ConstantFactor
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Diagonal

/-!
# The spaces over the operations along a diagonal

Let a diagonal operation with output labels `J` have a part at a whole colour with labels `I`, the
map of labels `ψ : I → J` being surjective.  The edges from `x` over the operation to `x ∘ ψ` over
the part give a restriction of the spaces over the operations along all of the edges: at the
starts it is the restriction to `W_{X^J}`, and at the ends, followed by the diagonal
`W_{X^J} ⟶ W_{X^I}`, it is the restriction to `W_{X^I}`.  So the restrictions at the whole colours
are compatible with the diagonals up to the homotopy along the edges (Gaitsgory, *Outline of the
proof of the geometric Langlands conjecture for GL₂*, 4.1.2 and 4.2).

## Main results

* `LanglandsTheory.RanTuples.pathRestriction`, with `pathRestriction_start` and
  `pathRestriction_end`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {n m l : ℕ}
  (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)
  (f : diagonalOperation.{u} φ hφ ⟶ wholeOperation l)

/-- A point in the graphs of a tuple of a whole colour is in those of any tuple over a Hecke
colour with at least its points. -/
theorem incident_of_points {R : CommAlgCat.{u} k} {w w' : (operationPairFunctor X).Elements}
    {x : OperationTuple X (wholeOperation.{u} m, R)} {ρ : FactorisationOperation.{u + 1}}
    {x' : OperationTuple X (ρ, R)}
    (hw : (NatTrans.mapElements (operationPairTuple X)).obj w = ⟨(wholeOperation m, R), ⟨x⟩⟩)
    (hw' : (NatTrans.mapElements (operationPairTuple X)).obj w' = ⟨(ρ, R), ⟨x'⟩⟩)
    (hy : (pairPointFunctor X).obj w' = (pairPointFunctor X).obj w)
    (hρ : (FactorisationOperation.colour ρ).isHecke = true) (hx : ∀ i, ∃ j, x'.1 j = x.1 i)
    (hi : operationIncidenceProperty X w) : operationIncidenceProperty X w' := by
  obtain ⟨p, ⟨a, b⟩⟩ := w
  obtain ⟨p', ⟨a', b'⟩⟩ := w'
  obtain rfl : p = (wholeOperation m, R) := congrArg Sigma.fst hw
  obtain rfl : p' = (ρ, R) := congrArg Sigma.fst hw'
  obtain rfl : a = x := congrArg ULift.down (eq_of_heq (Sigma.mk.inj hw).2)
  obtain rfl : a' = x' := congrArg ULift.down (eq_of_heq (Sigma.mk.inj hw').2)
  obtain rfl : b' = b := eq_of_heq (Sigma.mk.inj hy).2
  refine ⟨hρ, fun t => ?_⟩
  obtain ⟨i, hi'⟩ := hi.2 t
  obtain ⟨j, hj⟩ := hx i
  exact ⟨j, hi'.trans (congrArg (fun q => _ ≫ _ ≫ q.left) hj.symm)⟩

/-- A point in the graphs of `x` is in those of `x` over the diagonal operation. -/
theorem incident_start {w w' : (operationPairFunctor X).Elements}
    (a : (tupleFunctor X (Labels m)).Elements)
    (hw : (NatTrans.mapElements (operationPairTuple X)).obj w = (powerTupleFunctor X m).obj a)
    (hw' : (NatTrans.mapElements (operationPairTuple X)).obj w' =
      (diagonalTupleFunctor X φ hφ).obj a)
    (hy : (pairPointFunctor X).obj w' = (pairPointFunctor X).obj w)
    (hi : operationIncidenceProperty X w) : operationIncidenceProperty X w' :=
  incident_of_points X (R := a.1) (x := (wholeTupleEquiv X m a.1).symm fun i => a.2.down ⟨i⟩)
    (ρ := diagonalOperation φ hφ)
    (x' := (diagonalTupleEquiv X φ hφ a.1).symm fun i => a.2.down ⟨i⟩)
    hw hw' hy rfl (fun i => ⟨i, rfl⟩) hi

/-- When `ψ` is surjective a point in the graphs of `x` is in those of `x ∘ ψ`. -/
theorem incident_end (hψ : Function.Surjective (FactorisationOperation.labelMap f))
    {w w' : (operationPairFunctor X).Elements} (a : (tupleFunctor X (Labels m)).Elements)
    (hw : (NatTrans.mapElements (operationPairTuple X)).obj w = (powerTupleFunctor X m).obj a)
    (hw' : (NatTrans.mapElements (operationPairTuple X)).obj w' = (powerTupleFunctor X l).obj
      ((NatTrans.mapElements (tupleDiagonal X (partLabels φ hφ f))).obj a))
    (hy : (pairPointFunctor X).obj w' = (pairPointFunctor X).obj w)
    (hi : operationIncidenceProperty X w) : operationIncidenceProperty X w' :=
  incident_of_points X (R := a.1) (x := (wholeTupleEquiv X m a.1).symm fun i => a.2.down ⟨i⟩)
    (ρ := wholeOperation l)
    (x' := (wholeTupleEquiv X l a.1).symm fun i =>
      a.2.down ⟨FactorisationOperation.labelMap f i⟩)
    hw hw' hy rfl (fun i => (hψ i).imp fun _ hj => congrArg (fun q => a.2.down ⟨q⟩) hj) hi

/-- Pairs with the same point have the same element of points. -/
theorem pairPointFunctor_obj_eq {w w' : (pairElements X).left _⦋0⦌}
    (h : (pairPoint X).app _ w' = (pairPoint X).app _ w) :
    (pairPointFunctor X).obj (pairAt X w') = (pairPointFunctor X).obj (pairAt X w) :=
  congrArg (fun z => ((Subtype.val z).1 : ComposableArrows _ 0).obj 0) h

/-- The tuples along the edges. -/
abbrev pathTuples :
    (Δ[1] : SSet.{u + 1}) ⊗ (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left :=
  MonoidalClosed.uncurry (diagonalArrow X φ hφ f)

theorem pathTuples_toAlgebras :
    pathTuples X φ hφ f ≫ operationTuples.toAlgebras X =
      CartesianMonoidalCategory.snd _ _ ≫ (tuplesDeRham X (Labels m)).proj := by
  rw [← Category.assoc, ← MonoidalClosed.uncurry_natural_right, diagonalArrow_map,
    MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

theorem pathTuples_start :
    factorSection (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ pathTuples X φ hφ f =
      diagonalSection X φ hφ :=
  (IsDiscreteLeftFibration.lift_const_uncurry _ _).trans (diagonalArrow_source X φ hφ f)

theorem pathTuples_end :
    factorSection (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ pathTuples X φ hφ f =
      Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l :=
  (IsDiscreteLeftFibration.lift_const_uncurry _ _).trans (diagonalArrow_target X φ hφ f)

theorem powerIncidenceSection_point_proj :
    powerIncidenceSection X m ≫ operationIncidencePoint X ≫ (schemeDeRham X).proj =
      (incidenceDeRham X (Labels m)).hom ≫ (tuplesDeRham X (Labels m)).proj :=
  (congrArg (_ ≫ ·) (operationIncidencePoint_proj X)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ operationTuples.toAlgebras X)
      (powerIncidenceSection_comm X m))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (powerSection_toAlgebras X m))))

/-- A tuple along an edge with a point in the graphs of the tuple at the start, as a pair. -/
def pathPair :
    (Δ[1] : SSet.{u + 1}) ⊗ (incidenceDeRham X (Labels m)).left ⟶ (pairElements X).left :=
  haveI := isIso_pairToProduct X
  pullback.lift ((Δ[1] ◁ (incidenceDeRham X (Labels m)).hom) ≫ pathTuples X φ hφ f)
      (CartesianMonoidalCategory.snd _ _ ≫ powerIncidenceSection X m ≫ operationIncidencePoint X)
      (by
        rw [Category.assoc, pathTuples_toAlgebras,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (powerIncidenceSection_point_proj X)))).symm) ≫
    inv (pairToProduct X)

theorem pathPair_pairTuple :
    pathPair X φ hφ f ≫ pairTuple X =
      (Δ[1] ◁ (incidenceDeRham X (Labels m)).hom) ≫ pathTuples X φ hφ f := by
  have := isIso_pairToProduct X
  rw [← show pairToProduct X ≫ pullback.fst _ _ = pairTuple X from pullback.lift_fst _ _ _,
    pathPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

theorem pathPair_pairPoint :
    pathPair X φ hφ f ≫ pairPoint X = CartesianMonoidalCategory.snd _ _ ≫
      powerIncidenceSection X m ≫ operationIncidencePoint X := by
  have := isIso_pairToProduct X
  rw [← show pairToProduct X ≫ pullback.snd _ _ = pairPoint X from pullback.lift_snd _ _ _,
    pathPair, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]

variable (hψ : Function.Surjective (FactorisationOperation.labelMap f))

/-- Maps with the same composite agree on it at each vertex. -/
theorem app_eq_of_comp_eq {A B C : SSet.{u}} {g g' : A ⟶ B} {p : B ⟶ C} {r : A ⟶ C}
    (h : g ≫ p = r) (h' : g' ≫ p = r) (v : A _⦋0⦌) :
    p.app _ (g.app _ v) = p.app _ (g'.app _ v) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app h _) v).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' _) v).symm

/-- A whiskered map at a vertex. -/
theorem whiskerLeft_vertex {Q S T : SSet.{u}} (g : T ⟶ S) (c : Q _⦋0⦌) (z : T _⦋0⦌)
    {B : SSet.{u}} (E : Q ⊗ S ⟶ B) {E' : S ⟶ B} (hE : factorSection c ≫ E = E') :
    ((Q ◁ g) ≫ E).app _ ((c, z) : (Q ⊗ T : SSet.{u}) _⦋0⦌) = E'.app _ (g.app _ z) := by
  subst hE
  refine congrArg (E.app _) (Prod.ext ?_ rfl)
  exact (congrArg (fun t => Q.map (Quiver.Hom.op t) c)
    (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans
      (ConcreteCategory.congr_hom (Q.map_id (op ⦋0⦌)) c) |>.symm

/-- The incidence at the start, forgetting the parameter, as a pair. -/
abbrev startPair :
    (Δ[1] : SSet.{u + 1}) ⊗ (incidenceDeRham X (Labels m)).left ⟶ (pairElements X).left :=
  CartesianMonoidalCategory.snd _ _ ≫ powerIncidenceSection X m ≫ incidenceInclusion X

theorem startPair_pairPoint :
    startPair X ≫ pairPoint X = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _ ≫
      powerIncidenceSection X m ≫ operationIncidencePoint X :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (incidenceInclusion_pairPoint X))))

theorem startPair_pairTuple :
    startPair X ≫ pairTuple X = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _ ≫
      (incidenceDeRham X (Labels m)).hom ≫ powerSection X m :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (incidenceInclusion_pairTuple X)).trans (powerIncidenceSection_comm X m))))

include hψ in
theorem incident_pathPair
    (v : ((Δ[1] : SSet.{u + 1}) ⊗ (incidenceDeRham X (Labels m)).left) _⦋0⦌) :
    Incident X ((pathPair X φ hφ f).app _ v) := by
  have hp := pairPointFunctor_obj_eq X
    (app_eq_of_comp_eq (pathPair_pairPoint X φ hφ f) (startPair_pairPoint X) v)
  have hw : Incident X ((startPair X).app _ v) :=
    incident_incidenceInclusion X ((powerIncidenceSection X m).app _ v.2)
  have ht := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pathPair_pairTuple X φ hφ f) (op ⦋0⦌)) v
  have e₀ := (tupleAt_pairTuple X _).symm.trans ((congrArg (tupleAt X)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (startPair_pairTuple X) (op ⦋0⦌)) v)).trans
      (tupleAt_powerSection X ((incidenceDeRham X (Labels m)).hom.app _ v.2)))
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v.1
  have hv : v = ((SSet.stdSimplex.obj₀Equiv.symm i, v.2) :
      ((Δ[1] : SSet.{u + 1}) ⊗ (incidenceDeRham X (Labels m)).left) _⦋0⦌) := Prod.ext hi.symm rfl
  have ha := congrArg ((((Δ[1] : SSet.{u + 1}) ◁ (incidenceDeRham X (Labels m)).hom) ≫
    pathTuples X φ hφ f).app (op ⦋0⦌)) hv
  fin_cases i
  · have e₁ := ht.trans (ha.trans (whiskerLeft_vertex (incidenceDeRham X (Labels m)).hom
      (SSet.stdSimplex.obj₀Equiv.symm 0) v.2 _ (pathTuples_start X φ hφ f)))
    exact incident_start X φ hφ _ e₀ ((tupleAt_pairTuple X _).symm.trans
      ((congrArg (tupleAt X) e₁).trans (tupleAt_diagonalSection X φ hφ _))) hp hw
  · have e₁ := ht.trans (ha.trans (whiskerLeft_vertex (incidenceDeRham X (Labels m)).hom
      (SSet.stdSimplex.obj₀Equiv.symm 1) v.2 _ (pathTuples_end X φ hφ f)))
    exact incident_end X φ hφ f hψ _ e₀ ((tupleAt_pairTuple X _).symm.trans
      ((congrArg (tupleAt X) e₁).trans ((tupleAt_powerSection X _).trans
        (congrArg (powerTupleFunctor X l).obj (powerTupleAt_diagonal X φ hφ f _))))) hp hw

/-- The incidences along the edges. -/
def pathIncidence :
    (Over.map (pathTuples X φ hφ f)).obj
        (timesFactor (incidenceDeRham X (Labels m)) (Δ[1] : SSet.{u + 1})) ⟶
      operationIncidence X :=
  Over.homMk
    (exists_incidenceLift (pathPair X φ hφ f) (incident_pathPair X φ hφ f hψ)).choose
    (by
      rw [← incidenceInclusion_pairTuple,
        reassoc_of% (exists_incidenceLift (pathPair X φ hφ f)
          (incident_pathPair X φ hφ f hψ)).choose_spec, pathPair_pairTuple]
      rfl)

theorem pathIncidence_point :
    (pathIncidence X φ hφ f hψ).left ≫ operationIncidencePoint X =
      CartesianMonoidalCategory.snd _ _ ≫ powerIncidenceSection X m ≫
        operationIncidencePoint X := by
  rw [← incidenceInclusion_pairPoint]
  change (exists_incidenceLift (pathPair X φ hφ f)
    (incident_pathPair X φ hφ f hψ)).choose ≫ _ = _
  rw [reassoc_of% (exists_incidenceLift (pathPair X φ hφ f)
      (incident_pathPair X φ hφ f hψ)).choose_spec, pathPair_pairPoint,
    incidenceInclusion_pairPoint]

/-- The incidences at a point of the edges. -/
def incidenceAt (i : Fin 2) {s : (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left}
    (hs : factorSection (SSet.stdSimplex.obj₀Equiv.symm i) ≫ pathTuples X φ hφ f = s) :
    (Over.map s).obj (incidenceDeRham X (Labels m)) ⟶ operationIncidence X :=
  Over.homMk (CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
      (𝟙 _) ≫ (pathIncidence X φ hφ f hψ).left)
    (by
      rw [Category.assoc, Over.w]
      change _ ≫ (Δ[1] ◁ (incidenceDeRham X (Labels m)).hom) ≫ pathTuples X φ hφ f = _
      rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp]
      refine Eq.trans ?_ (congrArg ((incidenceDeRham X (Labels m)).hom ≫ ·) hs)
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const,
        Category.comp_id])

theorem incidenceAt_point (i : Fin 2)
    {s : (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left}
    (hs : factorSection (SSet.stdSimplex.obj₀Equiv.symm i) ≫ pathTuples X φ hφ f = s) :
    (incidenceAt X φ hφ f hψ i hs).left ≫ operationIncidencePoint X =
      powerIncidenceSection X m ≫ operationIncidencePoint X := by
  change (CartesianMonoidalCategory.lift _ _ ≫ (pathIncidence X φ hφ f hψ).left) ≫ _ = _
  rw [Category.assoc, pathIncidence_point,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- The point of an incidence of a power, with its algebra. -/
theorem powerIncidenceSection_point_ι (j : ℕ) :
    powerIncidenceSection X j ≫ operationIncidencePoint X ≫ SSet.Subcomplex.ι _ =
      CartesianMonoidalCategory.lift
        (pullback.snd _ _ ≫
          nerveMap (powerIncidenceFunctor X j ⋙ operationIncidencePointFunctor X))
        (pullback.fst _ _) := by
  refine (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans
    ((CartesianMonoidalCategory.comp_lift _ _ _).trans
      (congrArg₂ CartesianMonoidalCategory.lift ?_ ?_))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))))

/-- Restricted along a diagonal an incidence keeps its point. -/
theorem incidenceRestrict_point (ψ : Labels.{u} l → Labels.{u} m) :
    (incidenceRestrict X ψ).left ≫ powerIncidenceSection X m ≫ operationIncidencePoint X =
      pullback.fst _ _ ≫ powerIncidenceSection X l ≫ operationIncidencePoint X := by
  let r := animatedAlgebras.reducedPiZero k
  have := isIso_elementPairsComparison r (incidenceTuple X (Labels.{u} l)) (tupleDiagonal X ψ)
  refine (cancel_epi (elementPairsComparison r (incidenceTuple X (Labels.{u} l))
    (tupleDiagonal X ψ))).1 ((cancel_mono (SSet.Subcomplex.ι _)).1 ?_)
  have h : ∀ {Z : SSet.{u + 1}} {j : ℕ}
      (a : Z ⟶ (incidenceDeRham X (Labels j)).left),
      (a ≫ powerIncidenceSection X j ≫ operationIncidencePoint X) ≫ SSet.Subcomplex.ι _ =
        a ≫ CartesianMonoidalCategory.lift (pullback.snd _ _ ≫
          nerveMap (powerIncidenceFunctor X j ⋙ operationIncidencePointFunctor X))
          (pullback.fst _ _) := fun a =>
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) ((Category.assoc _ _ _).trans
      (powerIncidenceSection_point_ι X _)))
  refine (congrArg (· ≫ _) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (elementPairsComparison_elementsOverPair r _ _ _))))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (elementPairsComparison_fst r _ _)))).symm
  refine (h _).trans (Eq.trans ?_ (h _).symm)
  refine (CartesianMonoidalCategory.comp_lift _ _ _).trans (Eq.trans ?_
    (CartesianMonoidalCategory.comp_lift _ _ _).symm)
  refine congrArg₂ CartesianMonoidalCategory.lift ?_
    ((elementsOverMap_fst r _).trans (elementsOverMap_fst r _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (elementsOverMap_snd r _)).trans ?_)
  refine Eq.trans ?_
    ((congrArg (· ≫ _) (elementsOverMap_snd r _)).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun F => pullback.snd _ _ ≫ nerveMap F)
    (CategoryTheory.Functor.hext (F := NatTrans.mapElements (incidenceOfPair X ψ) ⋙
        powerIncidenceFunctor X m ⋙ operationIncidencePointFunctor X)
      (G := NatTrans.mapElements (elementPairs.fst (incidenceTuple X (Labels.{u} l))
        (tupleDiagonal X ψ)) ⋙ powerIncidenceFunctor X l ⋙ operationIncidencePointFunctor X)
      (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

/-- Restricted to the incidences of a diagonal, the incidences at the end are those of the
power. -/
theorem incidenceRestrict_incidenceAt :
    (incidenceRestrict X (partLabels φ hφ f)).left ≫
        (incidenceAt X φ hφ f hψ 1 (pathTuples_end X φ hφ f)).left =
      pullback.fst (incidenceDeRham X (Labels l)).hom
          (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f))) ≫
        powerIncidenceSection X l := by
  refine incidences_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, powerIncidenceSection_comm, pullback.condition_assoc]
    erw [Over.w (incidenceAt X φ hφ f hψ 1 (pathTuples_end X φ hφ f))]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _ ≫ powerSection X l) (Over.w (incidenceRestrict X (partLabels φ hφ f))))
  · rw [Category.assoc, Category.assoc, incidenceAt_point]
    exact incidenceRestrict_point X (partLabels φ hφ f)

variable (W : Prestack k)

/-- The target over the operations pulled back along a section is the target over the power. -/
def targetAt {s : (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left}
    (hs : s ≫ operationTuples.toAlgebras X = (tuplesDeRham X (Labels m)).proj) :
    (Over.pullback s).obj (operationTarget X W) ⟶ powerTarget X W m :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ operationTuples.toAlgebras X) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs)))
    (pullback.lift_snd _ _ _)

/-- The target along the edges, forgetting the parameter. -/
def pathTarget :
    (Over.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _)).obj
        ((Over.pullback (pathTuples X φ hφ f)).obj (operationTarget X W)) ⟶ powerTarget X W m :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
      (pullback.snd _ _ ≫ CartesianMonoidalCategory.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ operationTuples.toAlgebras X) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pathTuples_toAlgebras X φ hφ f)).trans (Category.assoc _ _ _).symm)))
    (pullback.lift_snd _ _ _)

/-- At a point of the edges the target along them is the target over the power. -/
theorem pathTarget_at (i : Fin 2)
    {s : (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left}
    (hi : factorSection (SSet.stdSimplex.obj₀Equiv.symm i) ≫ pathTuples X φ hφ f = s)
    (hs : s ≫ operationTuples.toAlgebras X = (tuplesDeRham X (Labels m)).proj) :
    pullback.lift (pullback.fst (operationTarget X W).hom s)
        (pullback.snd (operationTarget X W).hom s ≫
          factorSection (SSet.stdSimplex.obj₀Equiv.symm i))
        (by rw [Category.assoc, hi]; exact pullback.condition) ≫
      (pathTarget X φ hφ f W).left = (targetAt X W hs).left := by
  refine pullback.hom_ext ?_ ?_
  · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst_assoc _ _ _ _))
  · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ?_))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))

/-- The restriction of the spaces over the operations along the edges. -/
def pathRestriction :
    (Over.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _)).obj
        ((Over.pullback (pathTuples X φ hφ f)).obj (representationPoints X W)) ⟶
      mappingFibration (incidenceDeRham X (Labels m)) (powerTarget X W m) :=
  (Over.map (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _)).map
      (mappingFibration.comap _ (pathIncidence X φ hφ f hψ) (operationTarget X W)) ≫
    dropFactor (pathTarget X φ hφ f W)

theorem diagonalSection_toAlgebras :
    diagonalSection X φ hφ ≫ operationTuples.toAlgebras X = (tuplesDeRham X (Labels m)).proj := by
  rw [← Category.assoc, diagonalSection_hom, Category.assoc, CartesianMonoidalCategory.lift_snd,
    Category.comp_id]

/-- At the starts it is the restriction over the diagonal operation to the prestack spread over
the power. -/
theorem pathRestriction_start :
    pullback.lift (pullback.fst (representationPoints X W).hom (diagonalSection X φ hφ))
        (pullback.snd _ _ ≫ factorSection (SSet.stdSimplex.obj₀Equiv.symm 0))
        (by rw [Category.assoc, pathTuples_start]; exact pullback.condition) ≫
      (pathRestriction X φ hφ f hψ W).left =
      (mappingFibration.comap _ (incidenceAt X φ hφ f hψ 0 (pathTuples_start X φ hφ f)) _ ≫
        mappingFibration.postcomp _ (targetAt X W (diagonalSection_toAlgebras X φ hφ))).left := by
  exact comap_dropFactor _ _ (pathTuples_start X φ hφ f) _ _ rfl _ _
    (pathTarget_at X φ hφ f W 0 (pathTuples_start X φ hφ f) _)

/-- At the ends, followed by the diagonal of `ψ`, it is the restriction to the prestack spread
over the power of the part. -/
theorem pathRestriction_end :
    pullback.lift (pullback.fst (representationPoints X W).hom
          (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l))
        (pullback.snd _ _ ≫ factorSection (SSet.stdSimplex.obj₀Equiv.symm 1))
        (by rw [Category.assoc, pathTuples_end]; exact pullback.condition) ≫
      (pathRestriction X φ hφ f hψ W).left ≫
      Prestack.Hom.points (spreadDiagonal X W (partLabels φ hφ f)) =
      pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)))
          (by rw [Category.assoc]; exact pullback.condition) ≫
        (spreadRestriction X W l).left := by
  have hs : (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l) ≫
      operationTuples.toAlgebras X = (tuplesDeRham X (Labels m)).proj := by
    rw [Category.assoc, powerSection_toAlgebras, Prestack.Hom.points_proj]
  have h₁ := comap_dropFactor _ _ (pathTuples_end X φ hφ f) (pathIncidence X φ hφ f hψ)
    (incidenceAt X φ hφ f hψ 1 (pathTuples_end X φ hφ f)) rfl
    (pathTarget X φ hφ f W) (targetAt X W hs) (V := operationTarget X W)
    (pathTarget_at X φ hφ f W 1 (pathTuples_end X φ hφ f) hs)
  have h₂ := mappingFibration.comap_pushBase
    (isDiscreteLeftFibration_tuplesDiagonal X (partLabels φ hφ f)) rfl
    (incidenceRestrict X (partLabels φ hφ f)) (powerIncidenceMap X l)
    (incidenceAt X φ hφ f hψ 1 (pathTuples_end X φ hφ f))
    (incidenceRestrict_incidenceAt X φ hφ f hψ)
    (Over.homMk (pullback.lift (pullback.fst (operationTarget X W).hom _)
      (pullback.snd _ _ ≫ Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)))
      (by rw [Category.assoc]; exact pullback.condition)) (pullback.lift_snd _ _ _)) rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ (mappingFibration.postcomp _ (powerTargetMap X W l)).left)
    h₂ |>.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
  let σ := MappingSimplex.base x
  change mappingFibration.triplesLift _ _ σ _ rfl ≫
      (x.map.left ≫ (targetAt X W hs).left) ≫ (targetRestrict X W (partLabels φ hφ f)).left =
    (mappingFibration.triplesLift _ _ σ _ rfl ≫ x.map.left ≫ pullback.lift
      (pullback.fst (operationTarget X W).hom _) _ _) ≫ (powerTargetMap X W l).left
  refine Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  refine pullback.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd_assoc _ _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

end LanglandsTheory.RanTuples

end
