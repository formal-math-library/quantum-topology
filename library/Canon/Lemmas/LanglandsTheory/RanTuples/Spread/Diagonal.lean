import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Equivalence

/-!
# The edge of a diagonal

A diagonal operation with output labels `J` and a part of it at a whole colour, whose map of
labels is `ψ`, give over `(X^J)_dR` a family of edges of tuples, from the tuple `x` over the
operation to `x ∘ ψ` over the part (Gaitsgory, *Outline of the proof of the geometric Langlands
conjecture for GL₂*, 4.1.2).

## Main results

* `LanglandsTheory.RanTuples.diagonalSection`: `(X^J)_dR` over the diagonal operation.
* `LanglandsTheory.RanTuples.diagonalArrow`, with `diagonalArrow_source` and
  `diagonalArrow_target`: the edges.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

/-- An element at the end of a morphism is the image of that at its start. -/
theorem elements_eq_of_hom {B : Type (u + 1)} [Category.{u} B] {F : B ⥤ Type (u + 1)}
    {a b : F.Elements} (g : a ⟶ b) {c : B} (h : b.1 = c) {q : a.1 ⟶ c}
    (hq : g.1 ≫ eqToHom h = q) : b = ⟨c, F.map q a.2⟩ := by
  obtain ⟨b₁, b₂⟩ := b
  obtain rfl : b₁ = c := h
  obtain rfl : g.1 = q := (Category.comp_id _).symm.trans hq
  exact congrArg (Sigma.mk b₁) g.2.symm

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {n m l : ℕ}
  (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)

/-- An algebra with a diagonal operation. -/
abbrev atDiagonal : CommAlgCat.{u} k ⥤ OperationWithAlgebra k :=
  Functor.prod' ((Functor.const _).obj (diagonalOperation φ hφ)) (𝟭 _)

/-- An animated algebra with a diagonal operation. -/
abbrev atDiagonalChains :
    animatedAlgebras k ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  CartesianMonoidalCategory.lift
    (SSet.const (ComposableArrows.mk₀ (diagonalOperation φ hφ))) (𝟙 _)

theorem atDiagonalChains_reducedChains :
    atDiagonalChains φ hφ ≫ reducedChains (k := k) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (atDiagonal φ hφ) := by
  ext d z
  rfl

/-- The tuples of the power as tuples of the diagonal operation. -/
def diagonalTupleFunctor :
    (tupleFunctor X (Labels m)).Elements ⥤ (operationTupleFunctor X).Elements where
  obj e := ⟨(diagonalOperation φ hφ, e.1),
    ⟨(diagonalTupleEquiv X φ hφ e.1).symm fun i => e.2.down ⟨i⟩⟩⟩
  map g := ⟨(𝟙 _, g.1), congrArg ULift.up (Subtype.ext (funext fun i =>
    congrFun (congrArg ULift.down g.2) ⟨i⟩))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- The map of `(X^J)_dR` to the tuples over the diagonal operation. -/
def diagonalSection : (tuplesDeRham X (Labels m)).points ⟶ (operationTuples X).left :=
  chainsLift (L := diagonalTupleFunctor X φ hφ) (atDiagonalChains_reducedChains φ hφ)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

theorem diagonalSection_hom :
    diagonalSection X φ hφ ≫ (operationTuples X).hom =
      (tuplesDeRham X (Labels m)).proj ≫ atDiagonalChains φ hφ :=
  pullback.lift_fst _ _ _

/-- The element of a vertex of a power. -/
abbrev powerTupleAt {j : ℕ} (v : (tuplesDeRham X (Labels j)).points _⦋0⦌) :
    (tupleFunctor X (Labels j)).Elements :=
  ((pullback.snd (animatedAlgebras.reducedPiZero k)
    (nerveMap (CategoryOfElements.π (tupleFunctor X (Labels j))))).app _ v :
      ComposableArrows _ 0).obj 0

theorem tupleAt_diagonalSection (v : (tuplesDeRham X (Labels m)).points _⦋0⦌) :
    tupleAt X ((diagonalSection X φ hφ).app _ v) =
      (diagonalTupleFunctor X φ hφ).obj (powerTupleAt X v) :=
  congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      diagonalSection X φ hφ ≫ pullback.snd reducedChains
        (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) = _) (op ⦋0⦌)) v)

theorem tupleAt_powerSection (v : (tuplesDeRham X (Labels l)).points _⦋0⦌) :
    tupleAt X ((powerSection X l).app _ v) = (powerTupleFunctor X l).obj (powerTupleAt X v) :=
  congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      powerSection X l ≫ pullback.snd reducedChains
        (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) = _) (op ⦋0⦌)) v)

/-- The element of a vertex of a power lies over the reduced ring of its algebra. -/
theorem powerTupleAt_fst {j : ℕ} (v : (tuplesDeRham X (Labels j)).points _⦋0⦌) :
    (powerTupleAt X v).1 = (((animatedAlgebras.reducedPiZero k).app _
      ((tuplesDeRham X (Labels j)).proj.app _ v))
        : ComposableArrows (CommAlgCat.{u} k) 0).obj 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := animatedAlgebras.reducedPiZero k)
    (g := nerveMap (CategoryOfElements.π (tupleFunctor X (Labels.{u} j))))) (op ⦋0⦌)) v
  exact congrArg (fun C : ComposableArrows (CommAlgCat.{u} k) 0 => C.obj 0) h.symm

variable (f : diagonalOperation.{u} φ hφ ⟶ wholeOperation l)

/-- The map of labels of the part. -/
abbrev partLabels : Labels.{u} l → Labels.{u} m :=
  fun i => ⟨FactorisationOperation.labelMap f i.down⟩

theorem powerTupleAt_diagonal (v : (tuplesDeRham X (Labels m)).points _⦋0⦌) :
    powerTupleAt X ((Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f))).app _ v) =
      (NatTrans.mapElements (tupleDiagonal X (partLabels φ hφ f))).obj (powerTupleAt X v) :=
  congrArg (fun c : ComposableArrows (tupleFunctor X (Labels l)).Elements 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (elementsOverMap_snd
      (animatedAlgebras.reducedPiZero k) (tupleDiagonal X (partLabels φ hφ f))) (op ⦋0⦌)) v)

/-- The part with constant algebras, as an arrow over `(X^J)_dR`. -/
abbrev partArrow : (tuplesDeRham X (Labels m)).points ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
  MonoidalClosed.curry (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
    (CartesianMonoidalCategory.snd _ _ ≫ (tuplesDeRham X (Labels m)).proj))

theorem partArrow_evalAt (i : Fin 2) :
    partArrow X φ hφ f ≫ SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i) =
      CartesianMonoidalCategory.lift
        (SSet.const (ComposableArrows.mk₀ ((ComposableArrows.mk₁ f).obj i)))
        (tuplesDeRham X (Labels m)).proj := by
  rw [← IsDiscreteLeftFibration.lift_const_uncurry, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, SSet.const_comp]
  refine congrArg (fun x => CartesianMonoidalCategory.lift (SSet.const x) _) ?_
  exact ComposableArrows.ext₀ rfl

/-- The edges from a tuple over the diagonal operation to that of the part. -/
def diagonalArrow : (tuplesDeRham X (Labels m)).points ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (operationTuples X).left :=
  pullback.lift (diagonalSection X φ hφ) (partArrow X φ hφ f) (by
    rw [arrowSource_eq, partArrow_evalAt, diagonalSection_hom, CartesianMonoidalCategory.comp_lift,
      Category.comp_id]
    rfl) ≫ (isDiscreteLeftFibration_operationTuples X).arrowsLift

theorem diagonalArrow_source : diagonalArrow X φ hφ f ≫ arrowSource _ = diagonalSection X φ hφ := by
  rw [diagonalArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_source, pullback.lift_fst]

theorem diagonalArrow_map :
    diagonalArrow X φ hφ f ≫ (ihom (Δ[1] : SSet.{u + 1})).map (operationTuples X).hom =
      partArrow X φ hφ f := by
  rw [diagonalArrow, Category.assoc, IsDiscreteLeftFibration.arrowsLift_map, pullback.lift_snd]

/-- Maps to the tuples with the same image and the same elements at vertices are equal. -/
theorem tuples_hom_ext {T : SSet.{u + 1}} {g g' : T ⟶ (operationTuples X).left}
    (h₁ : g ≫ (operationTuples X).hom = g' ≫ (operationTuples X).hom)
    (h₂ : ∀ v, tupleAt X (g.app _ v) = tupleAt X (g'.app _ v)) : g = g' :=
  (isDiscreteLeftFibration_operationTuples X).hom_ext h₁ fun v =>
    pullback_simplex_ext (f := reducedChains)
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v) (ComposableArrows.ext₀ (h₂ v))

/-- The value at a point of an edge with a given first part and constant second part. -/
theorem edgeValue {P Q T : SSet.{u}} (x : P _⦋1⦌) (p : T ⟶ Q) (w : T _⦋0⦌) :
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const w) ≫
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm x)
        (CartesianMonoidalCategory.snd _ _ ≫ p)) =
      ((x, Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (p.app _ w)) : (P ⊗ Q : SSet.{u}) _⦋1⦌) := by
  rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, SSet.const_comp]
  refine Prod.ext (SSet.yonedaEquiv.apply_symm_apply x) ?_
  rfl

/-- The edge of a curried arrow at a point. -/
theorem arrowEdge_curry {T Y : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⊗ T ⟶ Y) (w : T _⦋0⦌) :
    arrowEdge (SSet.yonedaEquiv.symm w ≫ MonoidalClosed.curry a) =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const w) ≫ a := by
  rw [arrowEdge, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.lift_whiskerLeft_assoc]
  congr 2

theorem diagonalArrow_edge (v : (tuplesDeRham X (Labels m)).points _⦋0⦌) :
    (operationTuples X).hom.app _
        (SSet.yonedaEquiv (arrowEdge (SSet.yonedaEquiv.symm v ≫ diagonalArrow X φ hφ f))) =
      ((ComposableArrows.mk₁ f, (animatedAlgebras k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((tuplesDeRham X (Labels m)).proj.app _ v)) :
        (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌) := by
  have e₁ : arrowEdge (SSet.yonedaEquiv.symm v ≫ diagonalArrow X φ hφ f) ≫ (operationTuples X).hom =
      arrowEdge (SSet.yonedaEquiv.symm v ≫ partArrow X φ hφ f) :=
    (arrowEdge_natural (operationTuples X).hom _).symm.trans (congrArg arrowEdge
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (diagonalArrow_map X φ hφ f))))
  have e₂ := arrowEdge_curry (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) _ ≫
      (SSet.yonedaEquiv (X := nerve FactorisationOperation.{u + 1})).symm
        (ComposableArrows.mk₁ f))
    (CartesianMonoidalCategory.snd _ _ ≫ (tuplesDeRham X (Labels m)).proj)) v
  have e₃ := SSet.yonedaEquiv_comp
    (arrowEdge (SSet.yonedaEquiv.symm v ≫ diagonalArrow X φ hφ f)) (operationTuples X).hom
  have e₄ := congrArg SSet.yonedaEquiv (e₁.trans e₂)
  have e₅ := e₃.symm.trans e₄
  have e₆ := edgeValue (P := nerve FactorisationOperation.{u + 1}) (ComposableArrows.mk₁ f)
    (tuplesDeRham X (Labels m)).proj v
  exact e₅.trans e₆

/-- The chain of an edge of tuples lies over its operations and algebras. -/
theorem tupleChain_π (η : (pullback (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) _⦋1⦌) :
    ((pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
      (op ⦋1⦌) η : ComposableArrows (operationTupleFunctor X).Elements 1) ⋙
        CategoryOfElements.π (operationTupleFunctor X) =
      (reducedChains (k := k)).app (op ⦋1⦌) ((pullback.fst (reducedChains (k := k))
        (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ η) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := reducedChains)
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) (op ⦋1⦌)) η).symm

/-- Chains of operations and of the images of algebras, as chains of pairs. -/
theorem operationChains_app {S : SSet.{u + 1}} (r : S ⟶ nerve (CommAlgCat.{u} k))
    {j : SimplexCategoryᵒᵖ}
    (g : (nerve FactorisationOperation.{u + 1}).obj j) (a : S.obj j) :
    ((nerve FactorisationOperation.{u + 1} ◁ r) ≫ operationChains).app j
        ((g, a) : (nerve FactorisationOperation.{u + 1} ⊗ S).obj j) =
      Functor.prod' (g : ComposableArrows FactorisationOperation.{u + 1} j.unop.len)
        (r.app j a : ComposableArrows (CommAlgCat.{u} k) j.unop.len) :=
  rfl

/-- The chain of an edge with constant algebras. -/
theorem reducedChains_edge (g : (nerve FactorisationOperation.{u + 1}) _⦋1⦌)
    (A : (animatedAlgebras k) _⦋0⦌) :
    (reducedChains (k := k)).app (op ⦋1⦌)
        ((g, (animatedAlgebras k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op A) :
          (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌) =
      Functor.prod' (g : ComposableArrows FactorisationOperation.{u + 1} 1)
        ((nerve (CommAlgCat.{u} k)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          ((animatedAlgebras.reducedPiZero k).app _ A) : ComposableArrows (CommAlgCat.{u} k) 1) :=
  by
  have h := NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op A
  refine Eq.trans ?_ (congrArg
    (Functor.prod' (g : ComposableArrows FactorisationOperation.{u + 1} 1)) h)
  exact operationChains_app (animatedAlgebras.reducedPiZero k) g _

/-- A degenerate chain has identities as arrows. -/
theorem map_degenerate {C : Type (u + 1)} [Category.{u} C] (x : (nerve C) _⦋0⦌) :
    ((nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x : ComposableArrows C 1).map
      (homOfLE (Fin.zero_le _) : (0 : Fin 2) ⟶ 1) = 𝟙 ((x : ComposableArrows C 0).obj 0) := by
  change (x : ComposableArrows C 0).map _ = _
  exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans ((x : ComposableArrows C 0).map_id _)

/-- A pair with an identity, conjugated by equalities of objects. -/
theorem eqToHom_pair {C : Type*} [Category C] {D : Type*} [Category D] {a b : C} (g : a ⟶ b)
    {r r' : D} (h : r = r') {x y y' : C × D} (h₁ : (a, r') = x) (h₂ : x = (a, r))
    (h₄ : (b, r) = y) (h₅ : y = y') (h₆ : y' = (b, r')) :
    (eqToHom h₁ ≫ (eqToHom h₂ ≫ ((g, 𝟙 r) : (a, r) ⟶ (b, r)) ≫ eqToHom h₄) ≫
      eqToHom h₅) ≫ eqToHom h₆ = (g, 𝟙 r') := by
  subst h h₂ h₄ h₅
  simp

/-- The end of an edge of elements over a morphism and a constant object. -/
theorem elements_edge_end {F : OperationWithAlgebra k ⥤ Type (u + 1)}
    (c : ComposableArrows F.Elements 1) {a b : FactorisationOperation.{u + 1}} (g : a ⟶ b)
    (R : (nerve (CommAlgCat.{u} k)) _⦋0⦌) (hc : c ⋙ CategoryOfElements.π _ =
      Functor.prod' (ComposableArrows.mk₁ g) ((nerve (CommAlgCat.{u} k)).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op R : ComposableArrows (CommAlgCat.{u} k) 1))
    {r : CommAlgCat.{u} k} (hR : r = (R : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)
    {q : F.obj (a, r)}
    (e₀ : c.obj 0 = ⟨(a, r), q⟩) :
    c.obj 1 = ⟨(b, r), F.map ((g, 𝟙 r) : (a, r) ⟶ (b, r)) q⟩ := by
  let d : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  have hd : (c.map d).1 = eqToHom (Functor.congr_obj hc 0) ≫
      ((g, 𝟙 ((R : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)) :
        (a, (R : ComposableArrows (CommAlgCat.{u} k) 0).obj 0) ⟶
          (b, (R : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)) ≫
          eqToHom (Functor.congr_obj hc 1).symm :=
    (Functor.congr_hom hc d).trans
      (congrArg (fun q => eqToHom _ ≫ q ≫ eqToHom _) (Prod.ext rfl (map_degenerate R)))
  have hend : (c.obj 1).1 = (b, r) := (Functor.congr_obj hc 1).trans (Prod.ext rfl hR.symm)
  refine elements_eq_of_hom (eqToHom e₀.symm ≫ c.map d ≫ eqToHom (rfl : c.obj 1 = c.obj 1)) hend
    (q := ((g, 𝟙 r) : (a, r) ⟶ (b, r))) ?_
  refine (congrArg (· ≫ eqToHom hend) ((π_map_eqToHom_comp _ _ _).trans
    (congrArg (fun x => eqToHom _ ≫ x ≫ eqToHom _) hd))).trans ?_
  exact eqToHom_pair g hR.symm _ _ _ _ _

/-- The part takes a tuple `x` to `x ∘ ψ`. -/
theorem map_part (R : CommAlgCat.{u} k) (x : Fin (m + 1) → (testScheme R ⟶ X)) :
    OperationTuple.map X ((f, 𝟙 R) : ((diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶
      (wholeOperation l, R)) ((diagonalTupleEquiv X φ hφ R).symm x) =
      (wholeTupleEquiv X l R).symm fun i => x (FactorisationOperation.labelMap f i) := by
  refine Subtype.ext (funext fun i => ?_)
  change (algSpec _).map (𝟙 R).op ≫ x (FactorisationOperation.labelMap f i) = _
  simp
  rfl

theorem diagonalArrow_target :
    diagonalArrow X φ hφ f ≫ arrowTarget _ =
      Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l := by
  have hb : (diagonalArrow X φ hφ f ≫ arrowTarget _) ≫ (operationTuples X).hom =
      (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)) ≫ powerSection X l) ≫
        (operationTuples X).hom := by
    rw [Category.assoc, ← mappingFibration.map_arrowTarget,
      reassoc_of% diagonalArrow_map X φ hφ f, arrowTarget_eq, partArrow_evalAt, Category.assoc,
      (isPullback_powerSection X l).w, ← Category.assoc, Prestack.Hom.points_proj,
      CartesianMonoidalCategory.comp_lift, Category.comp_id]
    rfl
  refine tuples_hom_ext X hb fun v => ?_
  rw [NatTrans.comp_app_apply (Prestack.Hom.points (tuplesDiagonal X (partLabels φ hφ f)))]
  rw [tupleAt_powerSection, powerTupleAt_diagonal]
  let v' := SSet.yonedaEquiv.symm v
  let ε := SSet.yonedaEquiv (arrowEdge (v' ≫ diagonalArrow X φ hφ f))
  have hv : ∀ {Z : SSet.{u + 1}} (g : (tuplesDeRham X (Labels m)).points ⟶ Z),
      g.app _ v = SSet.yonedaEquiv (v' ≫ g) :=
    fun g => by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h₀ : vertexOf ε (0 : Fin 2) = (diagonalSection X φ hφ).app _ v := by
    rw [vertexOf_arrowEdge, hv, ← diagonalArrow_source]
    exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _)
  have h₁ : vertexOf ε (1 : Fin 2) = (diagonalArrow X φ hφ f ≫ arrowTarget _).app _ v := by
    rw [vertexOf_arrowEdge, hv]
    exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _)
  let c : ComposableArrows (operationTupleFunctor X).Elements 1 :=
    (pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
      (op ⦋1⦌) ε
  let A := (tuplesDeRham X (Labels m)).proj.app _ v
  have hε : (operationTuples X).hom.app _ ε =
      ((ComposableArrows.mk₁ f, (animatedAlgebras k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op A) :
        (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌) :=
    diagonalArrow_edge X φ hφ f v
  let R := (animatedAlgebras.reducedPiZero k).app _ A
  have hc : c ⋙ CategoryOfElements.π _ = Functor.prod' (ComposableArrows.mk₁ f)
      ((nerve (CommAlgCat.{u} k)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op R :
        ComposableArrows (CommAlgCat.{u} k) 1) := by
    refine (tupleChain_π X ε).trans ((congrArg _ hε).trans ?_)
    exact reducedChains_edge (ComposableArrows.mk₁ f) A
  have hR : (powerTupleAt X v).1 = (R : ComposableArrows (CommAlgCat.{u} k) 0).obj 0 :=
    powerTupleAt_fst X v
  have e₀ : c.obj 0 = (diagonalTupleFunctor X φ hφ).obj (powerTupleAt X v) := by
    rw [← tupleAt_vertexOf, h₀, tupleAt_diagonalSection]
  have e₁ : c.obj 1 = tupleAt X ((diagonalArrow X φ hφ f ≫ arrowTarget _).app _ v) := by
    rw [← tupleAt_vertexOf, h₁]
  refine e₁.symm.trans ((elements_edge_end c f R hc hR e₀).trans ?_)
  exact congrArg (Sigma.mk _) (congrArg ULift.up
    (map_part X φ hφ f _ fun i => (powerTupleAt X v).2.down ⟨i⟩))

end LanglandsTheory.RanTuples

end
