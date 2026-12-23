import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CurveTrivial

/-!
# Idempotent crystals on tuples of one label

A tuple of points with one label is a point.  So a crystal on tuples of one label of a curve that
is its own square, with the values asked of an idempotent crystal on the curve, is the structure
crystal.

## Main definitions and results

* `LanglandsTheory.CrystalPoint.constantTuple`, `LanglandsTheory.CrystalPoint.tuplePoint`.
* `LanglandsTheory.CrystalPoint.sheafClass_eq_one_of_idempotent_tuples`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (ι : Type u) [Unique ι]

/-- The map of functors of points to tuples with all labels at the point. -/
def constantTupleHom : (Scheme.schemePoints (CommRingCat.of k)).obj X ⟶
    (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι where
  app _ := ↾fun x _ => x
  naturality _ _ _ := rfl

/-- The map of functors of tuples to the point at the default label. -/
def tuplePointHom : (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X ι ⟶
    (Scheme.schemePoints (CommRingCat.of k)).obj X where
  app _ := ↾fun x => x default
  naturality _ _ _ := rfl

omit [CharZero k] in
/-- A tuple with one label is constant. -/
theorem tuplePointHom_comp_constantTupleHom :
    tuplePointHom X ι ≫ constantTupleHom X ι = 𝟙 _ := by
  ext R x
  exact funext fun i => congrArg x (Unique.default_eq i)

/-- A point, as the tuple with all labels at it. -/
def constantTuple : (schemePrestack X).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (constantTupleHom X ι)

/-- The point of a tuple with one label. -/
def tuplePoint : (pointsStack X ι).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (tuplePointHom X ι)

variable {X ι}

omit [CharZero k] [Unique ι] in
/-- Maps of de Rham prestacks of maps of functors compose. -/
theorem deRhamMap_ofFunctorMap_comp {F F' F'' : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ F')
    (β : F' ⟶ F'') :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α) ≫
      ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β) =
      ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (α ≫ β)) :=
  rfl

omit [CharZero k] [Unique ι] in
/-- The map of de Rham prestacks of an identity of functors is the identity. -/
theorem deRhamMap_ofFunctorMap_id (F : CommAlgCat.{u} k ⥤ Type u) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (𝟙 F)) = 𝟙 _ :=
  rfl

/-- **A class of crystals on tuples of one label is trivial when its pullback to the curve
is.** -/
theorem sheafClass_eq_one_of_constantTuple
    {c : SheafClasses (pointsStack X ι).deRham}
    (h : pullbackClass (ClassicalPrestack.deRhamMap (constantTuple X ι)) c = 1) : c = 1 := by
  have := congrArg (pullbackClass (ClassicalPrestack.deRhamMap (tuplePoint X ι))) h
  rw [map_one, pullbackClass_pullbackClass, tuplePoint, constantTuple,
    deRhamMap_ofFunctorMap_comp, tuplePointHom_comp_constantTupleHom,
    deRhamMap_ofFunctorMap_id] at this
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, underlyingPullback_id] at this
  exact this

omit [CharZero k] [Unique ι] in
/-- The pullback of an idempotent class is idempotent. -/
theorem sheafClass_pullback_mul_self [Algebra ℚ k] {Y Y' : Prestack k} (f : Y ⟶ Y')
    {G : (Prestack.QCoh Y' : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass G * sheafClass G = sheafClass G) :
    sheafClass ((underlyingPullback f).app (op ⦋0⦌) G) *
        sheafClass ((underlyingPullback f).app (op ⦋0⦌) G) =
      sheafClass ((underlyingPullback f).app (op ⦋0⦌) G) := by
  rw [← pullbackClass_sheafClass, ← map_mul, h]

/-- **An idempotent crystal on tuples of one label of a curve with lines as values at field points
is the structure crystal.** -/
theorem sheafClass_eq_one_of_idempotent_tuples [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {G : (Prestack.QCoh (pointsStack X ι).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass G * sheafClass G = sheafClass G)
    (hconn : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
      IsConnectiveAt G ((mapPoints (constantTuple X ι)).obj ((ofReductionPoint X).obj c)))
    (hfield : ∀ w : CrystalPoint (schemePrestack X), IsField w.alg →
      (∀ a, ∀ n : ℤ, 0 < n → ((valueTuple (pointsStack X ι).deRham G
        (dgPoint ((mapPoints (constantTuple X ι)).obj w))).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ x y : ((modules ((underlyingPullback
          (ClassicalPrestack.deRhamMap (constantTuple X ι))).app (op ⦋0⦌) G)).obj w).module,
        y ≠ 0 → ∃ c : w.alg, x = c • y)
    (hrational : ∀ w : CrystalPoint (schemePrestack X), Function.Bijective (algebraMap k w.alg) →
      Nontrivial ((modules ((underlyingPullback
        (ClassicalPrestack.deRhamMap (constantTuple X ι))).app (op ⦋0⦌) G)).obj w).module) :
    sheafClass G = 1 := by
  refine sheafClass_eq_one_of_constantTuple ?_
  refine (pullbackClass_sheafClass _ G).trans ?_
  refine sheafClass_eq_one_of_idempotent_curve (X := X) hT ?_ (fun c hs ho => ?_)
    (fun w hw => ⟨?_, ?_⟩) hrational
  · exact sheafClass_pullback_mul_self (ClassicalPrestack.deRhamMap (constantTuple X ι)) h
  · exact isConnectiveAt_pullback_deRhamMap _ (hconn c hs ho)
  · exact fun a n hn => homologyVanishes_pullback_deRhamMap (k := k) _
      (fun b => (hfield w hw).1 b n hn) a
  · exact (hfield w hw).2

end LanglandsTheory.CrystalPoint

end
