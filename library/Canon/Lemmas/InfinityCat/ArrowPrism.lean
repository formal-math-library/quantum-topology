import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Prisms on the nerve of `0 < 1`

A monotone map `φ : {0, 1} × [b'] → {0, 1} × [b]` of partially ordered sets gives a map
`SSet.prismMap φ : N{0 < 1} ⊗ Δ[b'] ⟶ N{0 < 1} ⊗ Δ[b]`, hence an operation `SSet.prismAct φ`
on the simplices of `Fun(N{0 < 1}, E)`.  These operations extend the simplicial ones and
compose contravariantly, so that identities between simplices of `Fun(N{0 < 1}, E)` reduce to
identities between monotone maps of finite partially ordered sets.  A simplex `σ` of `E` and a
monotone map `f : {0, 1} × [b] → [c]` give the simplex `SSet.arrowPrismSimplex f σ`.

## Main results

* `SSet.prismAct_prismAct`, `SSet.map_eq_prismAct`: the operations compose, and the simplicial
  operators are among them.
* `SSet.δ_arrowPrismSimplex`, `SSet.arrowPrismSimplex_factor`: the calculus of the simplices
  `arrowPrismSimplex f σ`.
* `SSet.diagramVertex_eq_arrowPrismSimplex`: a map out of `N{0 < 1}` is the simplex of the image of
  the arrow.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {E : SSet.{0}} {b b' b'' c c' : ℕ}

/-- A simplex of `N{0 < 1} ⊗ Δ[b]` as a monotone map to `{0, 1} × [b]`. -/
def prismChain {n : SimplexCategoryᵒᵖ} (x : (nerve (Fin 2) ⊗ Δ[b] : SSet.{0}).obj n) :
    Fin (n.unop.len + 1) →o Fin 2 × Fin (b + 1) :=
  OrderHom.prod ⟨fun i => x.1.obj i, x.1.monotone⟩ (stdSimplex.objEquiv x.2).toOrderHom

/-- The simplex of `N{0 < 1} ⊗ Δ[b]` of a monotone map to `{0, 1} × [b]`. -/
def ofPrismChain {n : SimplexCategoryᵒᵖ} (s : Fin (n.unop.len + 1) →o Fin 2 × Fin (b + 1)) :
    (nerve (Fin 2) ⊗ Δ[b] : SSet.{0}).obj n :=
  ((OrderHom.fst.comp s).monotone.functor, stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk (OrderHom.snd.comp s)))

theorem ofPrismChain_prismChain {n : SimplexCategoryᵒᵖ}
    (x : (nerve (Fin 2) ⊗ Δ[b] : SSet.{0}).obj n) : ofPrismChain (prismChain x) = x :=
  Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
    ((congrArg stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.ext (SimplexCategory.Hom.mk (OrderHom.snd.comp (prismChain x)))
        (stdSimplex.objEquiv x.2) (OrderHom.ext _ _ (funext fun _ => rfl)))).trans (stdSimplex.objEquiv.symm_apply_apply x.2) :
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.snd.comp (prismChain x))) = x.2)

theorem prismChain_ofPrismChain {n : SimplexCategoryᵒᵖ}
    (s : Fin (n.unop.len + 1) →o Fin 2 × Fin (b + 1)) : prismChain (ofPrismChain s) = s :=
  rfl

/-- The map of prisms of a monotone map. -/
def prismMap (φ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1)) :
    (nerve (Fin 2) ⊗ Δ[b'] : SSet.{0}) ⟶ nerve (Fin 2) ⊗ Δ[b] where
  app n := ↾fun x => ofPrismChain (φ.comp (prismChain x))
  naturality n m θ := by
    ext x
    exact Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
      rfl

theorem prismMap_app (φ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1)) {n : SimplexCategoryᵒᵖ}
    (x : (nerve (Fin 2) ⊗ Δ[b'] : SSet.{0}).obj n) :
    (prismMap φ).app n x = ofPrismChain (φ.comp (prismChain x)) :=
  rfl

/-- The operation of a monotone map of prisms on the simplices of `Fun(N{0 < 1}, E)`. -/
def prismAct (φ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1))
    (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) : ((ihom (nerve (Fin 2))).obj E) _⦋b'⦌ :=
  mapSimplex (prismMap φ ≫ MonoidalClosed.uncurry (yonedaEquiv.symm v))

theorem uncurry_yonedaEquiv_symm_mapSimplex {X W : SSet.{0}} (m : X ⊗ Δ[b] ⟶ W) :
    MonoidalClosed.uncurry (yonedaEquiv.symm (mapSimplex m)) = m := by
  rw [mapSimplex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

theorem prismAct_mapSimplex (φ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1))
    (M : nerve (Fin 2) ⊗ Δ[b] ⟶ E) :
    prismAct φ (mapSimplex M) = mapSimplex (prismMap φ ≫ M) := by
  rw [prismAct, uncurry_yonedaEquiv_symm_mapSimplex]

theorem prismMap_id : prismMap (OrderHom.id : Fin 2 × Fin (b + 1) →o _) = 𝟙 _ := by
  exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ofPrismChain_prismChain x

theorem prismAct_id (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) : prismAct OrderHom.id v = v := by
  obtain ⟨M, rfl⟩ := mapSimplex_surjective v
  rw [prismAct_mapSimplex, prismMap_id, Category.id_comp]

/-- The operations of monotone maps compose contravariantly. -/
theorem prismAct_prismAct (φ : Fin 2 × Fin (b'' + 1) →o Fin 2 × Fin (b' + 1))
    (ψ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1))
    (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) :
    prismAct φ (prismAct ψ v) = prismAct (ψ.comp φ) v := by
  obtain ⟨M, rfl⟩ := mapSimplex_surjective v
  rw [prismAct_mapSimplex, prismAct_mapSimplex, prismAct_mapSimplex, ← Category.assoc]
  rfl

/-- The monotone map of a simplicial operator, constant in the direction of `{0, 1}`. -/
def opPrism (θ : ⦋b'⦌ ⟶ ⦋b⦌) : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1) :=
  OrderHom.prodMap OrderHom.id θ.toOrderHom

/-- The simplicial operators are operations of monotone maps of prisms. -/
theorem map_eq_prismAct (θ : ⦋b'⦌ ⟶ ⦋b⦌) (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) :
    ((ihom (nerve (Fin 2))).obj E).map θ.op v = prismAct (opPrism θ) v := by
  obtain ⟨M, rfl⟩ := mapSimplex_surjective v
  rw [map_mapSimplex, prismAct_mapSimplex]
  refine congrArg mapSimplex (congrArg (· ≫ M) ?_)
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (ofPrismChain_prismChain _).symm

theorem δ_prismAct (i : Fin (b' + 2)) (φ : Fin 2 × Fin (b' + 2) →o Fin 2 × Fin (b + 1))
    (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) :
    ((ihom (nerve (Fin 2))).obj E).δ i (prismAct φ v) =
      prismAct (φ.comp (opPrism (SimplexCategory.δ i))) v :=
  (map_eq_prismAct _ _).trans (prismAct_prismAct _ _ _)

/-- The map out of a prism of a simplex of `E` and a monotone map to its vertices. -/
def prismSimplexHom (f : Fin 2 × Fin (b + 1) →o Fin (c + 1)) (σ : E _⦋c⦌) :
    nerve (Fin 2) ⊗ Δ[b] ⟶ E where
  app n := ↾fun x =>
    E.map (Quiver.Hom.op (X := n.unop) (Y := ⦋c⦌) (SimplexCategory.Hom.mk (f.comp (prismChain x)))) σ
  naturality n m θ := by
    ext x
    change E.map _ σ = E.map θ (E.map _ σ)
    rw [← Functor.map_comp_apply]
    rfl

/-- The simplex of `Fun(N{0 < 1}, E)` of a simplex of `E` and a monotone map to its
vertices. -/
def arrowPrismSimplex (f : Fin 2 × Fin (b + 1) →o Fin (c + 1)) (σ : E _⦋c⦌) :
    ((ihom (nerve (Fin 2))).obj E) _⦋b⦌ :=
  mapSimplex (prismSimplexHom f σ)

theorem prismAct_arrowPrismSimplex (φ : Fin 2 × Fin (b' + 1) →o Fin 2 × Fin (b + 1))
    (f : Fin 2 × Fin (b + 1) →o Fin (c + 1)) (σ : E _⦋c⦌) :
    prismAct φ (arrowPrismSimplex f σ) = arrowPrismSimplex (f.comp φ) σ := by
  rw [arrowPrismSimplex, prismAct_mapSimplex]
  rfl

theorem map_arrowPrismSimplex (θ : ⦋b'⦌ ⟶ ⦋b⦌) (f : Fin 2 × Fin (b + 1) →o Fin (c + 1))
    (σ : E _⦋c⦌) :
    ((ihom (nerve (Fin 2))).obj E).map θ.op (arrowPrismSimplex f σ) =
      arrowPrismSimplex (f.comp (opPrism θ)) σ :=
  (map_eq_prismAct _ _).trans (prismAct_arrowPrismSimplex _ _ _)

/-- A simplicial operator on the simplex moves to the monotone map. -/
theorem arrowPrismSimplex_factor (f : Fin 2 × Fin (b + 1) →o Fin (c + 1)) (θ : ⦋c⦌ ⟶ ⦋c'⦌)
    (σ : E _⦋c'⦌) : arrowPrismSimplex (θ.toOrderHom.comp f) σ = arrowPrismSimplex f (E.map θ.op σ) := by
  refine congrArg mapSimplex ?_
  ext n x
  exact Functor.map_comp_apply E θ.op
    (Quiver.Hom.op (X := n.unop) (Y := ⦋c⦌) (SimplexCategory.Hom.mk (f.comp (prismChain x)))) σ

theorem δ_arrowPrismSimplex (i : Fin (b + 2)) (f : Fin 2 × Fin (b + 2) →o Fin (c + 1))
    (σ : E _⦋c⦌) :
    ((ihom (nerve (Fin 2))).obj E).δ i (arrowPrismSimplex f σ) =
      arrowPrismSimplex (f.comp (opPrism (SimplexCategory.δ i))) σ :=
  map_arrowPrismSimplex _ _ _

/-- The arrow `0 ⟶ 1` as an edge of `N{0 < 1}`. -/
abbrev walkingArrow : (nerve (Fin 2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)

/-- Every simplex of `N{0 < 1}` is an image of the arrow. -/
theorem map_walkingArrow {n : SimplexCategoryᵒᵖ} (x : (nerve (Fin 2)).obj n) :
    (nerve (Fin 2)).map
      (Quiver.Hom.op (X := n.unop) (Y := ⦋1⦌) (SimplexCategory.Hom.mk ⟨fun i => x.obj i, x.monotone⟩))
      walkingArrow = x := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  show walkingArrow.obj (x.obj i) = x.obj i
  generalize x.obj i = a
  fin_cases a <;> rfl

/-- The vertex of a map out of `N{0 < 1}` is the simplex of the image of the arrow. -/
theorem diagramVertex_eq_arrowPrismSimplex (F : nerve (Fin 2) ⟶ E) :
    diagramVertex F = arrowPrismSimplex (b := 0) (c := 1) OrderHom.fst (F.app _ walkingArrow) := by
  refine congrArg mapSimplex ?_
  ext n x
  exact ((NatTrans.naturality_apply F _ _).symm.trans
    (congrArg (F.app n) (map_walkingArrow x.1))).symm

end SSet
