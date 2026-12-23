import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.LanglandsStatement.TwoPointAction

/-!
# Free modules of two degrees, and maps to the prestack with two points

* Over a tuple of colours in which every part has one position a map to the algebras and a degree
  give an object of a family on correspondences: free modules on one generator.
* The constant maps from the neighbourhood of a tuple to the prestack with two points, which a twist
  exchanges.
-/

namespace LanglandsStatement.RepresentationFamilyFixtures

universe u w

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat
open CentralTwistFixtures
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

/-- Over a vertex each part has one position, and it stays. -/
theorem toFinPtd_vertex {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    (σ : ComposableArrows O 0) :
    SubOperation.toFinPtd (π := π) σ = (Functor.const _).obj (FinPtd.of 1) := by
  have hcard : ∀ x : SubOperation π σ, x.leaves.card = 1 := fun x => by
    obtain ⟨f, l, t, h₁, h₂, r⟩ := x
    obtain rfl : l = t := Fin.ext (by omega)
    rw [Finset.card_eq_one]
    refine ⟨r, Finset.ext fun a => ?_⟩
    rw [SubOperation.mem_leaves, Finset.mem_singleton,
      show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _, positionMap_id]
    exact Option.some_inj
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (hcard x)) fun x y f => ?_
  obtain rfl : x = y := by
    obtain ⟨a, b, c, h₁, h₂, r⟩ := x
    obtain ⟨a', b', c', h₁', h₂', r'⟩ := y
    obtain rfl : a = a' := Fin.ext (by omega)
    obtain rfl : b = b' := Fin.ext (by omega)
    obtain rfl : c = c' := Fin.ext (by omega)
    have h := f.map_root
    rw [show σ.map (homOfLE f.last_le) = 𝟙 _ from σ.map_id _, positionMap_id] at h
    obtain rfl : r' = r := Option.some_injective _ h
    rfl
  rw [show f = 𝟙 x from Subsingleton.elim (α := SubOperation.Hom x x) _ _,
    CategoryTheory.Functor.map_id]
  exact congr_arg_heq (fun m : FinPtd.{w} => 𝟙 m) (congrArg FinPtd.of (hcard x))

variable {k : Type u} [CommRing k]

/-- One generator, in degree zero or one. -/
def degree (b : Bool) : PUnit.{u + 1} → ℤ := fun _ => if b then 0 else 1

variable (k) in
/-- The free modules on one generator of either degree, chosen by a point of the two. -/
def casesSection : DGAlgebra k ⊗ boolSet.{u} ⟶ moduleFamily k where
  app d := ↾fun x => (freeSection (degree x.2.down)).app d x.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (freeSection (degree x.2.down)) θ x.1

/-- They lie over their algebras and one position. -/
theorem casesSection_proj :
    casesSection k ≫ moduleFamilyProj k = lift (fst _ _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d x
    rfl
  · rw [Category.assoc, moduleFamilyProj, lift_snd, lift_snd]
    ext d x
    exact (congrArg (fun f => f.app d x.1) (freeSection_toNFin (k := k) (degree x.2.down)) :)

variable [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k)

/-- Free modules of degrees read off by `c` on the points over a vertex form a section. -/
theorem isCorrespondenceSection_cases (σ : ComposableArrows O 0)
    (c : partPoints ω σ ⟶ boolSet.{u}) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) σ
      (lift (pullback.snd _ _ ≫ β) c ≫ casesSection k) := by
  refine ⟨?_, fun e _ => isCoCartesianEdge_freeSection _ _⟩
  rw [Category.assoc, casesSection_proj, comp_lift, lift_fst, partPoints.base]
  refine congrArg (lift _) ?_
  rw [SSet.comp_const, toFinPtd_vertex]
  ext d x
  rfl

/-- The object of free modules over a vertex. -/
def casesObject (σ : ComposableArrows O 0) (c : partPoints ω σ ⟶ boolSet.{u}) :
    CorrespondenceSimplex ω β (moduleFamilyProj k) (op ⦋0⦌) :=
  ⟨σ, lift (pullback.snd _ _ ≫ β) c ≫ casesSection k, isCorrespondenceSection_cases ω β σ c⟩

omit [Algebra ℚ k] in
/-- Free modules of the two degrees differ. -/
theorem casesSection_separates {a a' : (DGAlgebra k).obj (op ⦋0⦌)} {b b' : ULift.{u + 1} Bool}
    (h : (casesSection k).app (op ⦋0⦌) (a, b) = (casesSection k).app (op ⦋0⦌) (a', b')) :
    b = b' := by
  let P : SemifreeTuple k → Prop := fun T => ∀ i (j : (T.obj i).basis), (T.obj i).degree j = 0
  have key : ∀ (A : (DGAlgebra k).obj (op ⦋0⦌)) (c : ULift.{u + 1} Bool),
      P (((casesSection k).app (op ⦋0⦌) (A, c)).obj ⟨⟨0⟩⟩) ↔ c.down = true := fun A c => by
    refine ⟨fun hP => ?_, fun hc i j => ?_⟩
    · have h0 : degree.{u} c.down PUnit.unit = 0 := hP (0 : Fin 1) PUnit.unit
      cases hb : c.down
      · rw [hb] at h0
        exact absurd h0 (by simp [degree])
      · rfl
    · change degree c.down j = 0
      simp [degree, hc]
  refine ULift.ext _ _ (Bool.eq_iff_iff.mpr ?_)
  rw [← key a b, ← key a' b', h]

section TwoPoints

variable {k : Type u} [Field k]

/-- A constant map has its constant as value at every point of the neighbourhood. -/
theorem evalSimplex_constantPoint {S : SSet.{u + 1}} (N : Over S) (q : S ⟶ animatedAlgebras k)
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ S) (z : SSet.stdSimplex.obj ⦋0⦌ ⟶ N.left)
    (hz : z ≫ N.hom = σ) (b : Bool) :
    (pullback.fst (twoPoints k).proj q).app _
        (mappingFibration.evalSimplex (constantPoint N q σ b) z hz) =
      (pointSection k b).app _ (q.app _ (SSet.yonedaEquiv σ)) := by
  have hT : pullback.lift (𝟙 _) z (by rw [Category.id_comp]; exact hz.symm) ≫
      constantTriple N σ ≫ ((arrowsOut N).obj (Over.mk σ)).hom = σ := by
    refine ((Category.assoc _ _ _).symm.trans ?_)
    change (_ ≫ _) ≫ pullback.snd _ _ ≫ N.hom = _
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ N.hom) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans hz
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv ?_)
    (SSet.yonedaEquiv_comp σ (q ≫ pointSection k b)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_)
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ q ≫ pointSection k b) hT)

variable (k)

/-- The ground ring, as a dg algebra. -/
abbrev groundPoint : (DGAlgebra k).obj (op ⦋0⦌) :=
  algebraVertex (groundSemifree k)

/-- Its animated algebra. -/
abbrev groundAnimated [CharZero k] : (animatedAlgebras k).obj (op ⦋0⦌) :=
  (toAnimated k).app _ (groundPoint k)

/-- The tuple with one colour, of Hecke kind with one label. -/
abbrev oneLabel : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => FactorisationColour.whole 0 true⟩

/-- Its part. -/
abbrev wholePart : SubOperation FactorisationOperad.toFinPtd.{u + 1} oneLabel.{u} :=
  ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

variable [CharZero k]

/-- The reduced algebra under it. -/
def groundReduced : CommAlgCat.{u} k :=
  ComposableArrows.left ((animatedAlgebras.reducedPiZero k).app _ (groundAnimated k))

/-- The tuple of one point of `Spec k`. -/
def groundTuple : OperationTuple (spectrum k)
    ((SubOperation.toOperation oneLabel.{u}).obj wholePart, groundReduced k) :=
  ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _),
    fun _ _ h => absurd trivial h⟩

/-- The vertex of the tuples over it. -/
def tupleVertex : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples (spectrum k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm ((ComposableArrows.mk₀
      ((SubOperation.toOperation oneLabel.{u}).obj wholePart), groundAnimated k)))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (⟨((SubOperation.toOperation oneLabel.{u}).obj wholePart, groundReduced k),
        ⟨groundTuple k⟩⟩ : (operationTupleFunctor (spectrum k)).Elements)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- The constant map with one of the two values, over the tuple. -/
def representationVertex (b : Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ (representationPoints (spectrum k) (twoPoints k)).left :=
  SSet.yonedaEquiv.symm (constantPoint (operationIncidence (spectrum k))
    (operationTuples.toAlgebras (spectrum k)) (tupleVertex k) b)

/-- It lies over the tuple. -/
theorem representationVertex_hom (b : Bool) :
    representationVertex k b ≫ (representationPoints (spectrum k) (twoPoints k)).hom =
      tupleVertex k :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The twist by the constant system with the true value, for the swap, exchanges the constant
maps. -/
theorem representationTwist_representationVertex (b : Bool) :
    representationVertex k b ≫ (representationTwist (spectrum k) (W := twoPoints k)
      (V := twoPoints k) (swapAction k) (constantSystem k true)).left =
        representationVertex k (Bool.xor b true) :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
    (localSystemTwist_constantPoint _ _ _ (operationIncidencePoint_proj (spectrum k)) _ b true))

end TwoPoints

end

end LanglandsStatement.RepresentationFamilyFixtures
