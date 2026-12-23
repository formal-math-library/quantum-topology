import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleActions
import Canon.Lemmas.FurtherTheory.InfinityCat.RegularEndomorphisms
import Canon.Lemmas.FurtherTheory.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Modules over commutative algebras over the rational numbers as module objects

In the rational vector spaces with the tensor product a module `V` over a commutative algebra `R`
over `ℚ` is a module over the algebra object of `R`.  Its value at a pointed set with a marked point
is `V` at this point and `R` at the others, and a map multiplies over its fibres, which is done in
the square-zero extension of `R` by `V`.

A map `R ⟶ S` of algebras is a map of algebra objects.  If `V` is a module over `S`, its identity is
a map over `R ⟶ S` from the module object of `V` over `R` to that of `V` over `S`.

## Main definitions and results

* `InfinityCat.FurtherTheory.RationalAlgebra.moduleObject R V`
* `InfinityCat.FurtherTheory.RationalAlgebra.carries_moduleObject_iff`: the scalars act on it as
  on `V`.
* `InfinityCat.FurtherTheory.RationalAlgebra.algebraEdge R S`
* `InfinityCat.FurtherTheory.RationalAlgebra.exists_moduleEdge`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FoundationalLemmas.TensorPresentable
open FoundationalLemmas.TensorPresentable.RatVect hiding index

noncomputable section

namespace InfinityCat.FurtherTheory.RationalAlgebra

/-- The opposite action of a commutative ring. -/
abbrev opModule (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : Module Rᵐᵒᵖ V :=
  Module.compHom V ((RingHom.id R).fromOpposite mul_comm)

attribute [local instance] opModule

/-- The opposite action is the action. -/
local instance (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] : IsCentralScalar R V :=
  ⟨fun _ _ => rfl⟩

/-! ### Marked points -/

/-- The points at which a pointed set with a marked point is marked. -/
def marks (x : MarkedPointed.{1}) (j : Fin x.right.card) : Bool :=
  decide (x.hom (0 : Fin 1) = some j)

/-- The image of the marked point under a map. -/
theorem hom_zero {x y : MarkedPointed.{1}} (g : x ⟶ y) :
    y.hom (0 : Fin 1) = (x.hom (0 : Fin 1)).bind g.right :=
  (congrFun (Under.w g) (0 : Fin 1)).symm

/-- If the base point is marked, no other point is. -/
theorem marks_of_isNull {x : MarkedPointed.{1}} (h : FinPtd.IsNull x.hom) :
    marks x = fun _ => false :=
  funext fun _ => decide_eq_false fun e => Option.some_ne_none _ (e.symm.trans (h (0 : Fin 1)))

/-- The only preimage of a point is marked if and only if the point is. -/
theorem marks_eq {x y : MarkedPointed.{1}} (g : x ⟶ y) {i : Fin x.right.card}
    {j : Fin y.right.card} (hi : g.right i = some j)
    (hu : ∀ i', g.right i' = some j → i' = i) : marks x i = marks y j := by
  refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
  · rw [hom_zero g, h]
    exact hi
  · obtain ⟨i', hi', hj⟩ := Option.bind_eq_some_iff.1 ((hom_zero g).symm.trans h)
    rw [hi', hu i' hj]

/-! ### The values of a module -/

section Values

variable (R V : Type) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module ℚ V] [Module R V]
  [IsScalarTower ℚ R V]

/-- The value at a point: the module at a marked point, the algebra at another. -/
def member (b : Bool) : Vect :=
  match b with
  | true => ModuleCat.of ℚ V
  | false => ModuleCat.of ℚ R

/-- The inclusion of the values in the square-zero extension. -/
def incl (b : Bool) : member R V b →ₗ[ℚ] TrivSqZeroExt R V :=
  match b with
  | true => (TrivSqZeroExt.inrHom R V).restrictScalars ℚ
  | false => (TrivSqZeroExt.inlAlgHom ℚ R V).toLinearMap

/-- The projection of the square-zero extension to the values. -/
def coeff (b : Bool) : TrivSqZeroExt R V →ₗ[ℚ] member R V b :=
  match b with
  | true => (TrivSqZeroExt.sndHom R V).restrictScalars ℚ
  | false => (TrivSqZeroExt.fstHom ℚ R V).toLinearMap

/-- The projection of an included value is the value. -/
theorem coeff_incl (b : Bool) (v : member R V b) : coeff R V b (incl R V b v) = v := by
  cases b <;> rfl

/-- The products over the fibres of a pointed map, taken in the square-zero extension. -/
def product {m n : ℕ} (α : Fin m → Option (Fin n)) (b : Fin m → Bool) (c : Fin n → Bool)
    (k : Fin n) : MultilinearMap ℚ (fun i : Over α k => member R V (b i.1)) (member R V (c k)) :=
  (coeff R V (c k)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℚ (Over α k) (TrivSqZeroExt R V)).compLinearMap
      fun i => incl R V (b i.1))

/-- A product over a fibre is a value: it lies in the module if the fibre is marked, and in the
algebra otherwise. -/
theorem incl_coeff_prod {x y : MarkedPointed.{1}} (g : x ⟶ y) (k : Fin y.right.card)
    (v : ∀ i : Over g.right k, member R V (marks x i.1)) :
    incl R V (marks y k) (coeff R V (marks y k) (∏ i, incl R V (marks x i.1) (v i))) =
      ∏ i, incl R V (marks x i.1) (v i) := by
  have inl : ∀ {b} (_ : b = false) (v : member R V b),
      incl R V b v = TrivSqZeroExt.inl (incl R V b v).fst := by
    rintro _ rfl v
    rfl
  have inr : ∀ {b} (_ : b = true) (v : member R V b), (incl R V b v).fst = 0 := by
    rintro _ rfl v
    rfl
  have key : ∀ b, marks y k = b → incl R V b (coeff R V b (∏ i, incl R V (marks x i.1) (v i))) =
      ∏ i, incl R V (marks x i.1) (v i) := by
    rintro (_ | _) hb
    · have h : ∏ i, incl R V (marks x i.1) (v i) =
          TrivSqZeroExt.inl (∏ i, (incl R V (marks x i.1) (v i)).fst) :=
        (Finset.prod_congr rfl fun i _ => inl (decide_eq_false fun h => of_decide_eq_false hb (by
          rw [hom_zero g, h]
          exact i.2)) (v i)).trans (map_prod (TrivSqZeroExt.inlHom R V) _ Finset.univ).symm
      rw [h]
      rfl
    · obtain ⟨i, hi, hk⟩ := Option.bind_eq_some_iff.1
        ((hom_zero g).symm.trans (of_decide_eq_true hb))
      refine TrivSqZeroExt.ext (Eq.symm ?_) rfl
      exact (map_prod (TrivSqZeroExt.fstHom ℚ R V) _ _).trans (Finset.prod_eq_zero
        (Finset.mem_univ (⟨i, hk⟩ : Over g.right k)) (inr (decide_eq_true hi) _))
  exact key _ rfl

/-- The values of a module at the pointed sets with a marked point. -/
def values : MarkedPointed.{1} ⥤ RatVect.Fam where
  obj x := ⟨x.right.card, fun j => member R V (marks x j)⟩
  map {x y} g := ⟨g.right, product R V g.right (marks x) (marks y)⟩
  map_id x := RatVect.hom_ext rfl fun j _ =>
    (congrArg (coeff R V (marks x j)) (Finset.prod_eq_single (⟨j, rfl⟩ : Over some j)
      (fun i _ h => absurd (Subtype.ext (Option.some.inj i.2)) h)
      fun h => absurd (Finset.mem_univ _) h)).trans (coeff_incl R V _ _)
  map_comp {x _ z} f g := RatVect.hom_ext rfl fun k v =>
    congrArg (coeff R V (marks z k)) ((prod_comp f.right g.right k
      fun i => incl R V (marks x i.1) (v i)).trans
        (Finset.prod_congr rfl fun j _ => (incl_coeff_prod R V f j.1 _).symm))

/-- The values of a module carry inert maps to coCartesian edges. -/
theorem isInertPreserving_values :
    MarkedPointed.IsInertPreserving proj (nerveMap (values R V)) := fun e he => by
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge proj) (nerveMap_app_mk₁ _ g)).mpr
    (isCoCartesianEdge_of_universal _ fun (j : Fin y.right.card) => ?_)
  obtain ⟨i, hi, hu⟩ := he j
  have h : ∀ i' : Over g.right j, i' = ⟨i, hi⟩ := fun i' => Subtype.ext (hu _ i'.2)
  have e : ((values R V).map g).map j = ofUnique ⟨i, hi⟩ h
      ((coeff R V (marks y j)).comp (incl R V (marks x i))) :=
    MultilinearMap.ext fun v => congrArg (coeff R V (marks y j))
      (Finset.prod_eq_single (M := TrivSqZeroExt R V) (⟨i, hi⟩ : Over g.right j)
        (fun i' _ h' => absurd (h i') h') fun h => absurd (Finset.mem_univ _) h)
  have key : ∀ {b c}, b = c → Function.Bijective ((coeff R V c).comp (incl R V b)) := by
    rintro b _ rfl
    exact Function.bijective_iff_has_inverse.2 ⟨id, coeff_incl R V b, coeff_incl R V b⟩
  exact e ▸ bijective_lift_ofUnique _ h (key (marks_eq g hi hu))

/-- Where the base point is marked the values are those of the algebra. -/
theorem null_ι_values : (MarkedPointed.null.{1}).ι ≫ nerveMap (values R V) =
    (MarkedPointed.null.{1}).ι ≫ MarkedPointed.target ≫ nerveMap (powers R) := by
  have key : ∀ {m n : ℕ} (α : Fin m → Option (Fin n)) {b c}, b = (fun _ => false) →
      c = (fun _ => false) → HEq (⟨α, product R V α b c⟩ :
        (⟨m, fun i => member R V (b i)⟩ : RatVect.Fam) ⟶ ⟨n, fun j => member R V (c j)⟩)
        (⟨α, fun j => MultilinearMap.mkPiAlgebra ℚ (Over α j) R⟩ : power R m ⟶ power R n) := by
    rintro m n α _ _ rfl rfl
    exact heq_of_eq (RatVect.hom_ext rfl fun _ _ => map_prod (TrivSqZeroExt.fstHom ℚ R V) _ _)
  ext Δ x
  exact CategoryTheory.Functor.hext
    (fun i => congrArg (fun b => (⟨_, fun j => member R V (b j)⟩ : RatVect.Fam))
      (marks_of_isNull (x.2 i)))
    fun i j g => key _ (marks_of_isNull (x.2 i)) (marks_of_isNull (x.2 j))

/-- The module `V` over `R` as a module object. -/
def moduleObject : (underlying (commutativeModulesOver.proj proj (algebra R)) : SSet.{1}) _⦋0⦌ :=
  ⟨⟨{ chain := SSet.const (NFin.pt 1)
      algebra := SSet.const (algebra R)
      map := MarkedPointed.ofMatched ≫ nerveMap (values R V)
      map_proj := MarkedPointed.ofMatched_target
      map_null := fun Δ p hp => by
        have h : algebraSection proj (algebra R) = nerveMap (powers R) :=
          (homVertexEquiv _ _).symm_apply_apply _
        exact (congrArg (fun φ => φ.app Δ ⟨_, MarkedPointed.ofMatched_mem_null p hp⟩)
          (null_ι_values R V)).trans (congrArg (fun φ : NFin.{1} ⟶ nerve RatVect.Fam =>
            φ.app Δ (semiInertArrows.target.app Δ p.1.2)) h.symm)
      map_inert := fun _ _ _ hp => isInertPreserving_values R V _ hp },
    commutativeModulesOver.mem_of_algebra_eq rfl⟩, commutativeModulesOver.mem_underlying rfl⟩

/-! ### The action on a module object -/

/-- The values of a module object at an edge. -/
theorem valueEdge_moduleObject {x y : MarkedPointed.{1}} (g : x ⟶ y) :
    valueEdge (moduleObject R V) g = ComposableArrows.mk₁ ((values R V).map g) :=
  (congrArg ((nerveMap (values R V)).app (op ⦋1⦌))
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)).trans (nerveMap_app_mk₁ _ g)

variable {R V}

/-- Elements of the members of a family, as a morphism from the empty family. -/
def elements {n : ℕ} {X : Fin n → Vect} (v : ∀ j, X j) :
    (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶ ⟨n, X⟩ :=
  ⟨Fin.elim0, fun j => MultilinearMap.constOfIsEmpty ℚ _ (v j)⟩

/-- Morphisms from the empty family are given by elements. -/
theorem exists_elements {n : ℕ} {X : Fin n → Vect}
    (f : (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶ ⟨n, X⟩) : ∃ v, elements v = f :=
  ⟨fun j => f.map j fun i => i.1.elim0, RatVect.hom_ext (funext fun i => i.elim0) fun j _ =>
    congrArg (f.map j) (funext fun i => i.1.elim0)⟩

/-- The image of elements. -/
theorem elements_comp_map {x y : MarkedPointed.{1}} (g : x ⟶ y)
    (t : ∀ j, member R V (marks x j)) : elements t ≫ (values R V).map g =
      elements fun k => coeff R V (marks y k)
        (∏ i, if g.right i = some k then incl R V (marks x i) (t i) else 1) :=
  RatVect.hom_ext (funext fun i => i.elim0) fun k _ =>
    congrArg (coeff R V (marks y k)) (prod_over g.right k fun i => incl R V (marks x i) (t i))

/-- Elements are determined by their morphism. -/
theorem elements_injective {n : ℕ} {X : Fin n → Vect} {v w : ∀ j, X j}
    (h : elements v = elements w) : v = w :=
  funext fun j => congrArg (fun f : (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶ ⟨n, X⟩ =>
    f.map j fun i => i.1.elim0) h

variable (R) in
/-- An element of `V`, as a morphism to the underlying object of its module object. -/
def vector (v : V) :
    (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶ (values R V).obj (Under.mk (𝟙 (FinPtd.of.{1} 1))) :=
  elements fun j => coeff R V (marks (Under.mk (𝟙 (FinPtd.of.{1} 1))) j) (TrivSqZeroExt.inr v)

variable (V) in
/-- An element of `R`, as a morphism to the underlying object of the algebra object. -/
def scalar (r : R) : (⟨0, Fin.elim0⟩ : RatVect.Fam) ⟶
    (values R V).obj (Under.mk (fun _ => none : FinPtd.of.{1} 1 ⟶ FinPtd.of 1)) :=
  elements fun j => coeff R V (marks (Under.mk (fun _ => none : FinPtd.of.{1} 1 ⟶ FinPtd.of 1)) j)
    (TrivSqZeroExt.inl r)

/-- An element of `V` and a scalar. -/
def pair (v : V) (r : R) : ∀ j : Fin 2, member R V (marks twoPoints j) :=
  Fin.cons v (Fin.cons r finZeroElim)

/-- The images of an element and a scalar. -/
theorem elements_pair_comp {y : MarkedPointed.{1}} (g : twoPoints ⟶ y) (v : V) (r : R) :
    elements (pair v r) ≫ (values R V).map g = elements fun k => coeff R V (marks y k)
      ((if g.right (0 : Fin 2) = some k then TrivSqZeroExt.inr v else 1) *
        if g.right (1 : Fin 2) = some k then TrivSqZeroExt.inl r else 1) :=
  (elements_comp_map g _).trans (congrArg elements (funext fun k =>
    congrArg (coeff R V (marks y k)) (Fin.prod_univ_two _)))

/-- Forgetting the scalar leaves the element. -/
theorem pair_toModule (v : V) (r : R) :
    elements (pair v r) ≫ (values R V).map toModule = vector R v :=
  (elements_pair_comp _ v r).trans (congrArg elements (funext fun (k : Fin 1) => by
    obtain rfl := Subsingleton.elim k 0
    exact congrArg (coeff R V _) ((congrArg₂ (· * ·) (if_pos rfl) (if_neg nofun)).trans
      (mul_one _))))

/-- Forgetting the element leaves the scalar. -/
theorem pair_toScalar (v : V) (r : R) :
    elements (pair v r) ≫ (values R V).map toScalar = scalar V r :=
  (elements_pair_comp _ v r).trans (congrArg elements (funext fun (k : Fin 1) => by
    obtain rfl := Subsingleton.elim k 0
    exact congrArg (coeff R V _) ((congrArg₂ (· * ·) (if_neg nofun) (if_pos rfl)).trans
      (one_mul _))))

/-- The product of an element and a scalar. -/
theorem pair_multiply (v : V) (r : R) :
    elements (pair v r) ≫ (values R V).map multiply = vector R (r • v) :=
  (elements_pair_comp _ v r).trans (congrArg elements (funext fun (k : Fin 1) => by
    obtain rfl := Subsingleton.elim k 0
    exact congrArg (coeff R V _) ((congrArg₂ (· * ·) (if_pos rfl) (if_pos rfl)).trans
      (TrivSqZeroExt.inr_mul_inl _ _))))

/-- **The scalars act on the module object of `V` as on `V`.** -/
theorem carries_moduleObject_iff {r : R} {v w : V} :
    Carries (moduleObject R V) (ComposableArrows.mk₁ (scalar V r))
      (ComposableArrows.mk₁ (vector R v)) (ComposableArrows.mk₁ (vector R w)) ↔ r • v = w := by
  unfold Carries
  simp only [valueEdge_moduleObject]
  constructor
  · rintro ⟨z, h₀, h₁, h₂⟩
    obtain ⟨f, rfl, k₀⟩ := isComposite_mk₁_iff.1 h₀
    obtain ⟨f₁, e₁, k₁⟩ := isComposite_mk₁_iff.1 h₁
    obtain ⟨f₂, e₂, k₂⟩ := isComposite_mk₁_iff.1 h₂
    obtain rfl := mk₁_injective e₁
    obtain rfl := mk₁_injective e₂
    obtain ⟨t, rfl⟩ := exists_elements f
    obtain ⟨v', r', rfl⟩ : ∃ (v' : V) (r' : R), pair v' r' = t :=
      ⟨t (0 : Fin 2), t (1 : Fin 2), funext fun (j : Fin 2) => by fin_cases j <;> rfl⟩
    obtain rfl : v' = v :=
      congrFun (elements_injective ((pair_toModule _ _).symm.trans k₀)) (0 : Fin 1)
    obtain rfl : r' = r :=
      congrFun (elements_injective ((pair_toScalar _ _).symm.trans k₁)) (0 : Fin 1)
    exact congrFun (elements_injective ((pair_multiply _ _).symm.trans k₂)) (0 : Fin 1)
  · rintro rfl
    exact ⟨ComposableArrows.mk₁ (elements (pair v r)),
      isComposite_mk₁_iff.2 ⟨_, rfl, pair_toModule v r⟩,
      isComposite_mk₁_iff.2 ⟨_, rfl, pair_toScalar v r⟩,
      isComposite_mk₁_iff.2 ⟨_, rfl, pair_multiply v r⟩⟩

end Values

/-! ### Maps of algebras -/

section Maps

variable (R S V : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  [IsScalarTower ℚ R S]

/-- Linear maps of the members of a family, as a morphism. -/
def overId {n : ℕ} {X Y : Fin n → Vect} (φ : ∀ j, X j →ₗ[ℚ] Y j) :
    (⟨n, X⟩ : RatVect.Fam) ⟶ ⟨n, Y⟩ :=
  ⟨some, fun j => ofUnique ⟨j, rfl⟩ (fun i => Subtype.ext (Option.some.inj i.2)) (φ j)⟩

/-- A map of algebras, on powers. -/
def powersMap : powers R ⟶ powers S where
  app _ := overId fun _ => (IsScalarTower.toAlgHom ℚ R S).toLinearMap
  naturality _ _ α := RatVect.hom_ext (funext fun _ => Option.bind_fun_some _) fun j x =>
    map_prod (algebraMap R S)
      (fun i : Over α j => x ⟨i.1, (Option.bind_fun_some _).trans i.2⟩) Finset.univ

/-- A map of algebras, as a cylinder over the pointed sets. -/
def cylinder : NFin.{1} ⊗ Δ[1] ⟶ nerve RatVect.Fam :=
  nerveHomotopy (powersMap R S)

/-- The cylinder starts at the first algebra. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder R S = nerveMap (powers R) :=
  ι₀_nerveHomotopy _

/-- The cylinder ends at the second algebra. -/
theorem ι₁_cylinder : ι₁ ≫ cylinder R S = nerveMap (powers S) :=
  ι₁_nerveHomotopy _

/-- The cylinder lies over the pointed sets. -/
theorem cylinder_proj : cylinder R S ≫ proj = fst NFin.{1} Δ[1] ≫ 𝟙 NFin.{1} :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight (powersMap R S) _).trans
    ((congrArg nerveHomotopy (NatTrans.ext rfl : _ = 𝟙 (powers R ⋙ _))).trans (nerveHomotopy_id _))

/-- The vertices of the transposed cylinder are the two algebras. -/
theorem curry_cylinder_app (i : Fin 2) :
    (MonoidalClosed.curry (cylinder R S)).app _ (stdSimplex.obj₀Equiv.symm i) =
      ![(algebra R).1, (algebra S).1] i := by
  refine (_root_.FurtherTheory.SectionEdges.curry_app_vertex _ _).trans ?_
  fin_cases i
  · exact congrArg (homVertexEquiv _ _) (ι₀_cylinder R S)
  · exact congrArg (homVertexEquiv _ _) (ι₁_cylinder R S)

/-- A map of algebras, as a map from the interval to the algebra objects. -/
def algebraPath : Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{1}) proj : SSet.{1}) :=
  Subcomplex.lift (MonoidalClosed.curry (cylinder R S)) (le_inf
    (range_le_fibre _ _ _ ((MonoidalClosed.curry_natural_right _ _).symm.trans
      ((congrArg MonoidalClosed.curry ((cylinder_proj R S).trans
        (ChainFactorization.JoinFam.uncurry_const (T := Δ[1]) (𝟙 NFin.{1})).symm)).trans
          (MonoidalClosed.curry_uncurry _))))
    (range_le_fullSubcomplex _ fun v => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [curry_cylinder_app]
      fin_cases i
      · exact (vertex_mem_fullSubcomplex_iff _).1 (algebra R).2.2
      · exact (vertex_mem_fullSubcomplex_iff _).1 (algebra S).2.2))

/-- The values of a map of algebras. -/
theorem algebraPath_eval : algebraPath R S ▷ NFin.{1} ≫ algebraEval proj =
    lift (snd _ _) (fst _ _) ≫ cylinder R S := by
  have e : algebraPath R S ≫ (operadAlgebras (𝟙 NFin.{1}) proj).ι =
      MonoidalClosed.curry (cylinder R S) := Subcomplex.lift_ι _ _
  rw [algebraEval, ← Category.assoc, comp_lift, whiskerRight_snd, whiskerRight_fst_assoc, e,
    ← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]

/-- The ends of the edge of a map from the interval. -/
theorem δ_yonedaEquiv {X : SSet.{1}} (φ : Δ[1] ⟶ X) {i j : Fin 2}
    (h : (Δ[1] : SSet.{1}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) = stdSimplex.obj₀Equiv.symm j) :
    X.δ i (SSet.yonedaEquiv φ) = φ.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← h, SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The map `R ⟶ S` of algebras as a map of algebra objects. -/
def algebraEdge : Edge (algebra R) (algebra S) :=
  Edge.mk (SSet.yonedaEquiv (algebraPath R S))
    ((δ_yonedaEquiv _ stdSimplex_δ_one_id).trans (Subtype.ext (curry_cylinder_app R S 0)))
    ((δ_yonedaEquiv _ stdSimplex_δ_zero_id).trans (Subtype.ext (curry_cylinder_app R S 1)))

/-! ### Modules over two algebras -/

variable [AddCommGroup V] [Module ℚ V] [Module R V] [Module S V] [IsScalarTower ℚ R V]
  [IsScalarTower ℚ S V] [IsScalarTower R S V]

/-- The map of algebras at an unmarked point, and the identity of the module at a marked one. -/
def memberMap (b : Bool) : member R V b →ₗ[ℚ] member S V b :=
  match b with
  | true => LinearMap.id
  | false => (IsScalarTower.toAlgHom ℚ R S).toLinearMap

/-- The map of square-zero extensions. -/
def extMap : TrivSqZeroExt R V →+* TrivSqZeroExt S V where
  toFun t := (algebraMap R S t.fst, t.snd)
  map_one' := TrivSqZeroExt.ext (map_one _) rfl
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _)
    (congrArg₂ (· + ·) (algebraMap_smul S x.fst y.snd).symm (algebraMap_smul S y.fst x.snd).symm)
  map_zero' := TrivSqZeroExt.ext (map_zero _) rfl
  map_add' _ _ := TrivSqZeroExt.ext (map_add _ _ _) rfl

/-- The identity of `V`, on the values of `V` over the two algebras. -/
def valuesMap : values R V ⟶ values S V where
  app x := overId fun j => memberMap R S V (marks x j)
  naturality x y g := RatVect.hom_ext (funext fun _ => Option.bind_fun_some _) fun k v => by
    have h₁ : ∀ b t, coeff S V b (extMap R S V t) = memberMap R S V b (coeff R V b t) := by
      rintro (_ | _) _ <;> rfl
    have h₂ : ∀ b v, extMap R S V (incl R V b v) = incl S V b (memberMap R S V b v) := by
      rintro (_ | _) v
      · rfl
      · exact TrivSqZeroExt.ext (map_zero (algebraMap R S)) rfl
    exact (h₁ (marks y k) (∏ i : Over g.right k, incl R V (marks x i.1)
      (v ⟨i.1, (Option.bind_fun_some _).trans i.2⟩))).symm.trans
        (congrArg (coeff S V (marks y k)) ((map_prod (extMap R S V) _ _).trans
          (Finset.prod_congr rfl fun i _ => h₂ _ _)))

/-- The value of the homotopy of a transformation at an object. -/
theorem nerveHomotopy_app_σ {J D : Type 1} [Category.{0} J] [Category.{0} D] {F G : J ⥤ D}
    (α : F ⟶ G) (j : J) : (nerveHomotopy α).app _ ((nerve J).σ 0 (nerveEquiv.symm j),
      SSet.yonedaEquiv (𝟙 Δ[1])) = ComposableArrows.mk₁ (α.app j) :=
  (component_eq_app_σ _ _).symm.trans (component_nerveHomotopy α j)

/-- Where the base point is marked this is the map of algebras. -/
theorem null_ι_valuesMap : (MarkedPointed.null.{1}).ι ▷ Δ[1] ≫ nerveHomotopy (valuesMap R S V) =
    ((MarkedPointed.null.{1}).ι ≫ MarkedPointed.target) ▷ Δ[1] ≫ cylinder R S := by
  refine cylinder_hom_ext ?_ ?_ fun ⟨x, hx⟩ => ?_
  · rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_nerveHomotopy, ι₀_cylinder, null_ι_values]
    rfl
  · rw [ι₁_comp_assoc, ι₁_comp_assoc, ι₁_nerveHomotopy, ι₁_cylinder, null_ι_values]
    rfl
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    have key : ∀ {n : ℕ} {b : Fin n → Bool}, b = (fun _ => false) →
        ComposableArrows.mk₁ (overId fun j => memberMap R S V (b j)) =
          ComposableArrows.mk₁ (overId (X := fun _ => ModuleCat.of ℚ R)
            (Y := fun _ => ModuleCat.of ℚ S) fun _ : Fin n =>
              (IsScalarTower.toAlgHom ℚ R S).toLinearMap) := by
      rintro n _ rfl
      rfl
    exact (nerveHomotopy_app_σ (valuesMap R S V) x).trans
      ((key (marks_of_isNull (hx 0))).trans (nerveHomotopy_app_σ (powersMap R S) x.right).symm)

/-- A family with the values of `V` at a vertex is the module object of `V` there. -/
theorem app_eq_moduleObject {K : SSet.{1}} {φ : K ⟶ commutativeModules proj}
    {H : nerve MarkedPointed.{1} ⊗ K ⟶ nerve RatVect.Fam} (h : MarkedPointed.IsFamilyOf φ H)
    (hφ : φ ≫ commutativeModules.toFinPointed proj = SSet.const (NFin.pt 1)) {t : K _⦋0⦌}
    (ha : (commutativeModules.toAlgebras proj).app _ (φ.app _ t) = algebra R)
    (hH : lift (𝟙 _) (SSet.const t) ≫ H = nerveMap (values R V)) :
    φ.app _ t = (moduleObject R V).1.1 := by
  refine CommutativeModuleSimplex.ext (MarkedPointed.chain_eq hφ _ t)
    (SSet.yonedaEquiv.injective (ha.trans (yonedaEquiv_const _).symm)) fun Δ p p' e => ?_
  refine (h _ t Δ p p' e).trans ?_
  rw [SSet.yonedaEquiv_symm_zero]
  exact congrArg (fun φ => φ.app Δ (MarkedPointed.ofMatched.app Δ p')) hH

/-- **The identity of a module `V` over `S`** is a map over `R ⟶ S` from `V` over `R`, and is
invertible on underlying vector spaces. -/
theorem exists_moduleEdge :
    ∃ y : Edge (X := commutativeModules proj) (moduleObject R V).1.1 (moduleObject S V).1.1,
      (commutativeModules.toAlgebras proj).app _ y.edge = (algebraEdge R S).edge ∧
        (commutativeModules.toFinPointed proj).app _ y.edge = NFin.{1}.σ 0 (NFin.pt 1) ∧
          IsInvertibleEdge (y.map (commutativeModules.forget proj)) := by
  obtain ⟨φ, ha, hp, h⟩ := MarkedPointed.exists_ofFamily (algebraPath R S)
    (nerveHomotopy (valuesMap R S V))
    ((nerveHomotopy_comp_nerveMap_eq_whiskerRight (valuesMap R S V) _).trans
      ((congrArg nerveHomotopy (NatTrans.ext rfl : _ = 𝟙 (values R V ⋙ _))).trans
        (nerveHomotopy_id _)))
    (fun d x k hx => (congrArg (fun φ => φ.app d (⟨x, hx⟩, k)) (null_ι_valuesMap R S V)).trans
      (congrArg (fun φ => φ.app d (k, MarkedPointed.target.app d x)) (algebraPath_eval R S)).symm)
    (fun t => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · exact (congrArg (MarkedPointed.IsInertPreserving proj)
          (ι₀_nerveHomotopy (valuesMap R S V))).mpr (isInertPreserving_values R V)
      · exact (congrArg (MarkedPointed.IsInertPreserving proj)
          (ι₁_nerveHomotopy (valuesMap R S V))).mpr (isInertPreserving_values S V))
  have hv : ∀ i, (commutativeModules.toAlgebras proj).app _
      (φ.app _ (stdSimplex.obj₀Equiv.symm i)) = ![algebra R, algebra S] i := fun i =>
    (congrArg (fun ψ => ψ.app _ (stdSimplex.obj₀Equiv.symm i)) ha).trans
      (Subtype.ext ((curry_cylinder_app R S i).trans (by fin_cases i <;> rfl)))
  refine ⟨Edge.mk (SSet.yonedaEquiv φ)
    ((δ_yonedaEquiv φ stdSimplex_δ_one_id).trans (app_eq_moduleObject R V h hp (hv 0)
      (ι₀_nerveHomotopy (valuesMap R S V))))
    ((δ_yonedaEquiv φ stdSimplex_δ_zero_id).trans (app_eq_moduleObject S V h hp (hv 1)
      (ι₁_nerveHomotopy (valuesMap R S V)))),
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ha),
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hp), ?_⟩
  let v := (valuesMap R S V).app (Under.mk (𝟙 (FinPtd.of.{1} 1)))
  have key : ∀ {n : ℕ} {b : Fin n → Bool}, b = (fun _ => true) →
      IsIso (overId fun j => memberMap R S V (b j)) := by
    rintro n _ rfl
    exact inferInstanceAs (IsIso (𝟙 (⟨n, fun _ => ModuleCat.of ℚ V⟩ : RatVect.Fam)))
  have : IsIso v :=
    key (funext fun _ => decide_eq_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))
  refine isInvertibleEdge_of_edge_eq (f := nerve.edgeMk v) ?_ (isInvertibleEdge_edgeMk_of_isIso v)
  exact ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv (h.forget hp)).trans
    (component_nerveHomotopy (valuesMap R S V) _))).symm

end Maps

end InfinityCat.FurtherTheory.RationalAlgebra
