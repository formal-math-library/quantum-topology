import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherFusion.Condensation.ChainObjects
import Canon.Lemmas.HigherFusion.Condensation.EnvelopeObjects

/-!
# Monads and bimodules in an order, in every dimension

An order `P`, constant in all directions but the first, is an (n+1)-category in which every monad
is an identity. In every dimension a string of bimodules in it is the chain of the objects under
its monads: bimodules lead upwards, so the chain is monotone, and the composite of a string of
bimodules leads from its first monad to its last. So the space of monads and bimodules is the
order itself, and it is a complete (n+1)-fold Segal space when the order is one.

## Main definitions

* `HigherFusion.Condensation.orderDiagram n P`: the chains of `P` in the first direction.
* `HigherFusion.Condensation.orderChain n P`: the chain of the objects under a string of
  bimodules.

## Main results

* `HigherFusion.Condensation.exists_edge_strings`: a bimodule leads from `X_a` to `X_b` for
  `a ≤ b`.
* `HigherFusion.Condensation.isIso_orderChain`
* `HigherFusion.Condensation.isCompleteNFoldSegal_monadsAndBimodules_order`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- Every vertex of `(a, 0, …, 0)` is one of those of its first entry. -/
theorem exists_firstVertex_eq {a : SimplexCategory} (v : zeroIndex (n + 1) ⟶ firstIndex n a) :
    ∃ i, v = firstVertex n i := by
  refine ⟨(v 0).toOrderHom 0, funext fun j => ?_⟩
  induction j using Fin.cases with
  | zero => exact SimplexCategory.eq_const_of_zero _
  | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The end `v` of an arrow in the first direction. -/
abbrev firstEdgeEnd {R : NUpleSimplicialSpace.{u} (n + 1)} (v : Fin 2)
    (a : (R.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌) : R.Obj :=
  (R.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌) a

/-- The vertices of a face are vertices of the simplex. -/
theorem π₀_mk_map_firstVertex {R : NUpleSimplicialSpace.{u} (n + 1)} {a b : SimplexCategory}
    (f : a ⟶ b) (v : Fin (a.len + 1)) (t : (R.obj (op (firstIndex n b))) _⦋0⦌) :
    SSet.π₀.mk ((R.map (firstVertex n v).op).app (op ⦋0⦌)
        ((R.map (firstHom n f).op).app (op ⦋0⦌) t)) =
      SSet.π₀.mk ((R.map (firstVertex n (f.toOrderHom v)).op).app (op ⦋0⦌) t) := by
  rw [← firstVertex_comp_firstHom n f v, op_comp, R.map_comp]
  rfl

/-- In a Segal space two arrows in the first direction that meet up to paths have a composite. -/
theorem exists_edge_composite {R : NUpleSimplicialSpace.{u} (n + 1)} (hR : IsNFoldSegal R)
    (a b : (R.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌)
    (h : SSet.π₀.mk (firstEdgeEnd 1 a) = SSet.π₀.mk (firstEdgeEnd 0 b)) :
    ∃ c, SSet.π₀.mk (firstEdgeEnd 0 c) = SSet.π₀.mk (firstEdgeEnd 0 a) ∧
      SSet.π₀.mk (firstEdgeEnd 1 c) = SSet.π₀.mk (firstEdgeEnd 1 b) := by
  let S : SimplicialObject SSet.{u} := R.curry ⋙ (evaluation _ _).obj (op (zeroIndex n))
  have hS : IsSegalSpace S := hR.1.isSegalSpace_curry_comp_evaluation (zeroIndex n)
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  have face : ∀ v : Fin 2, firstHom n (SimplexCategory.δ v) =
      toZero (firstIndex n ⦋0⦌) ≫ firstVertex n (a := ⦋1⦌) v.rev := fun v => by
    funext j
    induction j using Fin.cases with
    | zero =>
      apply SimplexCategory.Hom.ext
      ext x
      fin_cases v <;> fin_cases x <;> rfl
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  have h' : SSet.π₀.mk (X := S _⦋0⦌) ((S.δ (0 : Fin 2)).app (op ⦋0⦌) a) =
      SSet.π₀.mk (X := S _⦋0⦌) ((S.δ (1 : Fin 2)).app (op ⦋0⦌) b) := by
    change SSet.π₀.mk ((R.map (firstHom n (SimplexCategory.δ (0 : Fin 2))).op).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((R.map (firstHom n (SimplexCategory.δ (1 : Fin 2))).op).app (op ⦋0⦌) b)
    rw [face, face, op_comp, R.map_comp, op_comp, R.map_comp]
    exact congrArg (SSet.mapπ₀ (R.map (toZero (firstIndex n ⦋0⦌)).op)) h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h'
  obtain ⟨p, hp₀, hp₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  let q := SSet.yonedaEquiv (hoPullback.mk (f := S.δ (0 : Fin 2)) (g := S.δ (1 : Fin 2))
    (SSet.const a : Δ[0] ⟶ S _⦋1⦌) (SSet.const b : Δ[0] ⟶ S _⦋1⦌) p
    ((SSet.const_comp _ _).trans hp₀.symm) ((SSet.const_comp _ _).trans hp₁.symm))
  obtain ⟨τ, hτ⟩ :=
    (SegalComposition.isHomotopyPullback_face hS).isWeakEquivalence_lift.bijective_mapπ₀.2
      (SSet.π₀.mk q)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective τ
  have ha : SSet.π₀.mk ((S.δ (2 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk (X := S _⦋1⦌) a := by
    have h₁ := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hτ
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      hoPullback.lift_fst, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
      at h₁
    exact h₁
  have hb : SSet.π₀.mk ((S.δ (0 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk (X := S _⦋1⦌) b := by
    have h₁ := congrArg (SSet.mapπ₀ (hoPullback.snd _ _)) hτ
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      hoPullback.lift_snd, ← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
      at h₁
    exact h₁
  refine ⟨(R.map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) t, ?_, ?_⟩
  · refine (π₀_mk_map_firstVertex _ 0 t).trans (Eq.trans ?_
      (congrArg (SSet.mapπ₀ (R.map (firstVertex n (a := ⦋1⦌) 0).op)) ha))
    exact (π₀_mk_map_firstVertex (SimplexCategory.δ (2 : Fin 3)) 0 t).symm
  · refine (π₀_mk_map_firstVertex _ 1 t).trans (Eq.trans ?_
      (congrArg (SSet.mapπ₀ (R.map (firstVertex n (a := ⦋1⦌) 1).op)) hb))
    exact (π₀_mk_map_firstVertex (SimplexCategory.δ (0 : Fin 3)) 1 t).symm

variable {k : Fin (n + 1) → SimplexCategory}

/-- Two objects of the strings in one component of the objects of the chain are in one component
of the objects of the strings. -/
theorem π₀_mk_strings_eq {x y : ((walkingBimoduleStrings.{u} n).obj k).Obj}
    (h : SSet.π₀.mk (objMap ((walkingBimoduleStringsι.{u} n).app k) x) =
      SSet.π₀.mk (objMap ((walkingBimoduleStringsι.{u} n).app k) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_fullSubι ((walkingChains.{u} n).obj k)
    (walkingChainsComponents k) (op (zeroIndex (n + 1)))).exists_retraction x
  have e := congrArg (SSet.mapπ₀ r) h
  erw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hr,
    SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at e
  exact e

/-- **A bimodule leads from `X_a` to `X_b`.** For `a ≤ b` the strings have an arrow in the first
direction between their objects at `a` and `b`: the composite through `Y_a` and `Y_b`. -/
theorem exists_edge_strings (k : Fin (n + 1) → SimplexCategory) {a b : Fin ((k 0).len + 1)}
    (hab : a ≤ b) :
    ∃ z : (((walkingBimoduleStrings.{u} n).obj k).obj (op (firstIndex n ⦋1⦌))) _⦋0⦌,
      SSet.π₀.mk (firstEdgeEnd 0 z) = SSet.π₀.mk (stringsObj k ⟨a⟩) ∧
        SSet.π₀.mk (firstEdgeEnd 1 z) = SSet.π₀.mk (stringsObj k ⟨b⟩) := by
  let R := (walkingChains.{u} n).obj k
  let unit : (bimoduleShape.{u} n).obj k ⟶ R := (walkingChainsUnit.{u} n).app k
  let copy : Fin ((k 0).len + 1) → (condensationPresentation.{u} (n + 1) ⟶ R) := fun j =>
    lift (𝟙 _) (constantAt (P := (vertexPoints.{u} n).obj k) ⟨j⟩ _) ≫
      (pushout.inr (vertexFacesι.{u} n)
        (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k ≫ unit
  -- the side of the copy at `j` from the vertex `s` to the vertex `t` of its triangle
  let side : Fin ((k 0).len + 1) → (⦋1⦌ ⟶ ⦋2⦌) → (R.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌ :=
    fun j δ => (R.map (firstHom n δ).op).app (op ⦋0⦌)
      (((copy j).app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (shapeTriangle n))
  have hside : ∀ j δ (v : Fin 2),
      SSet.π₀.mk (firstEdgeEnd v (side j δ)) = SSet.π₀.mk (objMap (copy j)
      (((condensationPresentation.{u} (n + 1)).map (firstVertex n (δ.toOrderHom v)).op).app (op ⦋0⦌)
        (shapeTriangle n))) := fun j δ v =>
    (π₀_mk_map_firstVertex δ v _).trans (congrArg SSet.π₀.mk
      (congrArg (fun t => t.app (op ⦋0⦌) (shapeTriangle n))
        ((copy j).naturality (firstVertex n (δ.toOrderHom v)).op)).symm)
  -- the arrow from `Y_a` to `Y_b` in the cell
  let pick : Fin 2 → Fin ((k 0).len + 1) := fun v => if v = 0 then a else b
  let w : firstIndex n ⦋1⦌ ⟶ k := Fin.cases
    (motive := fun i => firstIndex n ⦋1⦌ i ⟶ k i)
    (SimplexCategory.mkHom ⟨pick, fun p q hpq => by
      fin_cases p <;> fin_cases q
      exacts [le_rfl, hab, absurd hpq (by decide), le_rfl]⟩)
    (fun i => SimplexCategory.const ⦋0⦌ (k i.succ) 0)
  let cell : representable.{u} k ⟶ R :=
    (pushout.inl (vertexFacesι.{u} n)
      (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k ≫ unit
  let μ : (R.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌ :=
    (R.map w.op).app (op ⦋0⦌) (generatorValue cell)
  have hμ : ∀ v : Fin 2,
      firstEdgeEnd v μ = objMap (copy (pick v)) (condensationPresentationY (n + 1)) := by
    intro v
    let u₀ := firstVertex n (a := ⦋1⦌) v ≫ w
    let g : ((vertexFaces.{u} n).obj k).Obj := ⟨⟨u₀⟩, fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩
    have hg : objMap ((vertexFacesCollapse.{u} n).app k) g = ⟨pick v⟩ :=
      ULift.ext _ _ rfl
    have hsq := NatTrans.congr_app (pushout.condition (f := vertexFacesι.{u} n)
      (g := vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) k
    refine Eq.trans (b := objMap cell ⟨u₀⟩) ?_ ?_
    · refine Eq.trans ?_ (objMap_representable cell u₀).symm
      rw [generatorValue_representableMap_comp, op_comp, R.map_comp]
      rfl
    · refine (congrArg (fun t => objMap (t ≫ unit) g) hsq).trans ?_
      exact congrArg (objMap unit)
        ((congrArg (objMap (((pointsAt n (condensationPresentationY (n + 1))).app k) ≫
          (pushout.inr (vertexFacesι.{u} n)
            (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k))
                hg).trans
          (objMap_copies_Y k ⟨pick v⟩).symm)
  have hR := (isFreeOn_walkingChainsUnit.{u} (n := n) k).1.1
  -- `X_a ⟶ Y_a ⟶ Y_b ⟶ X_b`
  obtain ⟨c, hc₀, hc₁⟩ := exists_edge_composite hR (side a (SimplexCategory.δ (0 : Fin 3))) μ (by
    rw [hside, hμ]
    exact congrArg (fun x => SSet.π₀.mk (objMap (copy a) x))
      (map_firstVertex_two_shapeTriangle n))
  obtain ⟨d, hd₀, hd₁⟩ := exists_edge_composite hR c (side b (SimplexCategory.δ (2 : Fin 3))) (by
    rw [hc₁, hside, hμ]
    exact congrArg (fun x => SSet.π₀.mk (objMap (copy b) x))
      (map_firstVertex_zero_shapeTriangle n).symm)
  have hX : ∀ j, objMap (copy j) (condensationPresentationX (n + 1)) =
      objMap ((walkingBimoduleStringsι.{u} n).app k) (stringsObj k ⟨j⟩) := fun j =>
    congrArg (objMap unit) (objMap_copies_X k ⟨j⟩)
  have h₀ : SSet.π₀.mk (firstEdgeEnd 0 d) =
      SSet.π₀.mk (objMap ((walkingBimoduleStringsι.{u} n).app k) (stringsObj k ⟨a⟩)) :=
    hd₀.trans (hc₀.trans ((hside _ _ _).trans (congrArg SSet.π₀.mk
      ((congrArg (objMap (copy a)) (map_firstVertex_one_shapeTriangle n)).trans (hX a)))))
  have h₁ : SSet.π₀.mk (firstEdgeEnd 1 d) =
      SSet.π₀.mk (objMap ((walkingBimoduleStringsι.{u} n).app k) (stringsObj k ⟨b⟩)) :=
    hd₁.trans ((hside _ _ _).trans (congrArg SSet.π₀.mk
      ((congrArg (objMap (copy b)) (map_firstVertex_one_shapeTriangle n)).trans (hX b))))
  refine ⟨⟨d, fun v => ?_⟩, π₀_mk_strings_eq h₀, π₀_mk_strings_eq h₁⟩
  obtain ⟨i, rfl⟩ := exists_firstVertex_eq v
  refine mem_componentsSubcomplex_zero.2 ?_
  fin_cases i
  exacts [⟨⟨a⟩, h₀.symm⟩, ⟨⟨b⟩, h₁.symm⟩]

/-- The chains of the order `P` in the first direction, constant in the others. -/
abbrev orderDiagram (n : ℕ) (P : Type u) [Preorder P] :
    (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve P

variable {P : Type u} [PartialOrder P]

/-- The value of a functor from the strings into an order at an object. -/
abbrev orderValue (α : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete)
    (x : ((walkingBimoduleStrings.{u} n).obj k).Obj) : P :=
  (show ComposableArrows P 0 from objMap α x).obj 0

/-- The value of a functor into an order depends only on the component of the object. -/
theorem orderValue_eq (α : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete)
    {x y : ((walkingBimoduleStrings.{u} n).obj k).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    orderValue α x = orderValue α y := by
  have e := congrArg (discreteHomEquiv (α.app (op (zeroIndex (n + 1))))) h
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at e
  exact congrArg (fun c : ComposableArrows P 0 => c.obj 0) e

/-- **Bimodules lead upwards**, in every dimension. -/
theorem orderValue_mono (α : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete)
    {a b : Fin ((k 0).len + 1)} (hab : a ≤ b) :
    orderValue α (stringsObj k ⟨a⟩) ≤ orderValue α (stringsObj k ⟨b⟩) := by
  obtain ⟨z, hz₀, hz₁⟩ := exists_edge_strings.{u} k hab
  let c : ComposableArrows P 1 := (α.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) z
  have hc : ∀ v : Fin 2, orderValue α (firstEdgeEnd v z) = c.obj v := fun v =>
    congrArg (fun s : ComposableArrows P 0 => s.obj 0)
      (congrArg (fun t => t.app (op ⦋0⦌) z) (α.naturality (firstVertex n (a := ⦋1⦌) v).op))
  rw [← orderValue_eq α hz₀, ← orderValue_eq α hz₁, hc, hc]
  exact leOfHom (c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- Functors from the strings into an order agree as soon as they do on the objects `X_j`. -/
theorem hom_ext_stringsObj {α β : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙
    discrete}
    (h : ∀ j, orderValue α (stringsObj k j) = orderValue β (stringsObj k j)) : α = β := by
  ext1
  funext J
  refine discrete_hom_ext fun x => ?_
  let c : ((walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete) →
      ComposableArrows P (J.unop 0).len := fun γ => (γ.app J).app (op ⦋0⦌) x
  have hobj : ∀ i, (c α).obj i = (c β).obj i := fun i => by
    let v : zeroIndex (n + 1) ⟶ J.unop := fun l => SimplexCategory.const ⦋0⦌ (J.unop l)
      (Fin.cases (motive := fun l => Fin ((J.unop l).len + 1)) i (fun _ => 0) l)
    let y : ((walkingBimoduleStrings.{u} n).obj k).Obj :=
      (((walkingBimoduleStrings.{u} n).obj k).map v.op).app (op ⦋0⦌) x
    have e : ∀ γ : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete,
        orderValue γ y = (c γ).obj i := fun γ =>
      congrArg (fun s : ComposableArrows P 0 => s.obj 0)
        (congrArg (fun t => t.app (op ⦋0⦌) x) (γ.naturality v.op))
    have hy := mem_componentsSubcomplex_zero.1 (y.2 (𝟙 _))
    erw [CategoryTheory.Functor.map_id] at hy
    obtain ⟨j, hj⟩ := hy
    have hy' : SSet.π₀.mk (stringsObj k j) = SSet.π₀.mk y := π₀_mk_strings_eq hj
    rw [← e α, ← e β, ← orderValue_eq α hy', ← orderValue_eq β hy', h]
  exact CategoryTheory.Functor.ext hobj fun _ _ _ => Subsingleton.elim _ _

/-- A monotone chain in an order is the chain of the objects under a string of identity
bimodules. -/
theorem exists_hom_orderValue (hP : IsCompleteNFoldSegal (orderDiagram n P ⋙ discrete))
    (f : Fin ((k 0).len + 1) →o P) :
    ∃ α : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙ discrete,
      ∀ j, orderValue α (stringsObj k ⟨j⟩) = f j := by
  let V := orderDiagram n P
  let cell : (representableFunctor.{u} (n + 1)).obj k ⟶ V ⋙ discrete :=
    Functor.whiskerRight
      ({ app := fun m => ↾fun g => (show ComposableArrows P (m.unop 0).len from
          Monotone.functor (f := fun i => f (((ULift.down (α := m.unop ⟶ k) g) 0).toOrderHom i))
            fun _ _ h => f.monotone (((ULift.down (α := m.unop ⟶ k) g) 0).toOrderHom.monotone h))
         naturality := fun _ _ _ => by
          ext g
          exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) } :
        representablePresheaf.{u} k ⟶ V) discrete
  let points : (vertexPoints.{u} n).obj k ⟶ V ⋙ discrete :=
    Functor.whiskerRight
      ({ app := fun m => ↾fun j => (show ComposableArrows P (m.unop 0).len from
          (Functor.const _).obj (f j.down))
         naturality := fun _ _ _ => by
          ext j
          exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) } :
        firstVerticesPresheaf.{u} k ⟶ V) discrete
  have w : (vertexFacesι.{u} n).app k ≫ cell = (vertexFacesCollapse n).app k ≫ points := by
    ext m L g
    exact CategoryTheory.Functor.ext (fun i => congrArg f (g.2 i))
      (fun _ _ _ => Subsingleton.elim _ _)
  have hc : IsPushout ((vertexFacesι.{u} n).app k) ((vertexFacesCollapse n).app k)
      ((pushout.inl _ _ : representableFunctor.{u} (n + 1) ⟶ cellShape.{u} n).app k)
      ((pushout.inr _ _ : vertexPoints.{u} n ⟶ cellShape.{u} n).app k) :=
    (IsPushout.of_hasPushout (vertexFacesι.{u} n) (vertexFacesCollapse n)).map
      ((evaluation (Fin (n + 1) → SimplexCategory) (NUpleSimplicialSpace.{u} (n + 1))).obj k)
  obtain ⟨γ, hγ⟩ := ((isFreeOn_walkingCellsUnit k).2 _ hP).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans (hc.desc cell points w)))
  obtain ⟨γ, rfl⟩ := SSet.π₀.mk_surjective γ
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete (V := V) γ
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hγ
  have hG := natTrans_eq_of_π₀_mk_eq (V := V) hγ
  refine ⟨(walkingBimoduleStringsι.{u} n).app k ≫ (walkingChainsCollapse.{u} n).app k ≫ G, fun j =>
      ?_⟩
  have e := NatTrans.congr_app (bimoduleShapeX_walkingChainsUnit_collapse.{u} (n := n)) k
  refine Eq.trans ?_ (show (show ComposableArrows P 0 from objMap points
    (⟨j⟩ : ((vertexPoints.{u} n).obj k).Obj)).obj 0 = f j from rfl)
  refine congrArg (fun c : ComposableArrows P 0 => c.obj 0) (Eq.trans (b := objMap
    (((bimoduleShapeX.{u} n).app k ≫ (walkingChainsUnit.{u} n).app k ≫
      (walkingChainsCollapse.{u} n).app k) ≫ G) (⟨j⟩ : ((vertexPoints.{u} n).obj k).Obj)) rfl ?_)
  refine (congrArg (fun t => objMap (t ≫ G) (⟨j⟩ : ((vertexPoints.{u} n).obj k).Obj)) e).trans ?_
  refine Eq.trans (b := objMap ((pushout.inr _ _ : vertexPoints.{u} n ⟶ cellShape.{u} n).app k ≫
    (walkingCellsUnit.{u} n).app k ≫ G) ⟨j⟩) rfl ?_
  exact congrArg (fun t : (vertexPoints.{u} n).obj k ⟶ V ⋙ discrete =>
      objMap t (⟨j⟩ : ((vertexPoints.{u} n).obj k).Obj))
    ((congrArg (((pushout.inr _ _ : vertexPoints.{u} n ⟶ cellShape.{u} n).app k) ≫ ·) hG).trans
      (hc.inr_desc cell points w))

/-- The value of a simplex of maps out of the strings at the object `X_j`. -/
def chainValue (n : ℕ) (P : Type u) [PartialOrder P] (k : Fin (n + 1) → SimplexCategory)
    (L : SimplexCategoryᵒᵖ)
    (φ : (coherentNat ((walkingBimoduleStrings.{u} n).obj k) (orderDiagram n P ⋙ discrete)).obj L)
    (j : Fin ((k 0).len + 1)) : P :=
  let v : ComposableArrows P 0 :=
    (coherentNat.evalAt (F := (walkingBimoduleStrings.{u} n).obj k) (G := orderDiagram n P ⋙
        discrete)
      (op (zeroIndex (n + 1))) (stringsObj k ⟨j⟩)).app L φ
  v.obj 0

/-- The value of the point of a natural transformation is its value at `X_j`. -/
theorem chainValue_ofNatTrans (α : (walkingBimoduleStrings.{u} n).obj k ⟶ orderDiagram n P ⋙
    discrete)
    (j : Fin ((k 0).len + 1)) :
    chainValue n P k (op ⦋0⦌) (coherentNat.ofNatTrans α) j = orderValue α (stringsObj k ⟨j⟩) :=
  congrArg (fun s : ComposableArrows P 0 => s.obj 0) (coherentNat.evalAt_ofNatTrans α _ _)

/-- The values at the objects `X_j` do not change along the maps of simplices. -/
theorem chainValue_map {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    (φ : (coherentNat ((walkingBimoduleStrings.{u} n).obj k) (orderDiagram n P ⋙ discrete)).obj L)
    (j : Fin ((k 0).len + 1)) :
    chainValue n P k L' ((coherentNat _ _).map θ φ) j = chainValue n P k L φ j :=
  congrArg (fun s : ComposableArrows P 0 => s.obj 0)
    (discrete_app_map (coherentNat.evalAt (F := (walkingBimoduleStrings.{u} n).obj k)
      (G := orderDiagram n P ⋙ discrete) (op (zeroIndex (n + 1))) (stringsObj k ⟨j⟩)) θ φ)

/-- The values of a simplex of maps out of the strings at the objects `X_j`, a monotone chain. -/
def orderChainAt (n : ℕ) (P : Type u) [PartialOrder P] (k : Fin (n + 1) → SimplexCategory)
    (L : SimplexCategoryᵒᵖ)
    (φ : (coherentNat ((walkingBimoduleStrings.{u} n).obj k) (orderDiagram n P ⋙ discrete)).obj L) :
    Fin ((k 0).len + 1) →o P where
  toFun := chainValue n P k L φ
  monotone' a b hab := by
    obtain ⟨α, rfl⟩ := (bijective_coherentNat_of_natTrans L).2 φ
    rw [chainValue_map, chainValue_map, chainValue_ofNatTrans, chainValue_ofNatTrans]
    exact orderValue_mono α hab

/-- The object `X_j` of the strings goes to that at the image of `j`. -/
theorem map_stringsObj {k k' : Fin (n + 1) → SimplexCategory} (φ : k ⟶ k')
    (j : Fin ((k 0).len + 1)) :
    objMap ((walkingBimoduleStrings.{u} n).map φ) (stringsObj k ⟨j⟩) =
      stringsObj k' ⟨(φ 0).toOrderHom j⟩ :=
  Subtype.ext ((congrArg (fun t : (vertexPoints.{u} n).obj k ⟶ (walkingChains.{u} n).obj k' =>
      objMap t (⟨j⟩ : ((vertexPoints.{u} n).obj k).Obj))
    ((bimoduleShapeX.{u} n ≫ walkingChainsUnit n).naturality φ)).symm)

/-- **The chain of the objects under a string of bimodules** in an order. -/
def orderChain (n : ℕ) (P : Type u) [PartialOrder P] :
    monadsAndBimodules (orderDiagram n P ⋙ discrete) ⟶ orderDiagram n P ⋙ discrete where
  app K :=
    { app := fun L => ↾fun φ =>
        (show ComposableArrows P (K.unop 0).len from (orderChainAt n P K.unop L φ).monotone.functor)
      naturality := fun L L' θ => by
        refine ConcreteCategory.hom_ext _ _ fun φ => CategoryTheory.Functor.ext (fun j => ?_)
          fun _ _ _ => Subsingleton.elim _ _
        exact chainValue_map θ φ j }
  naturality K K' f := by
    ext L φ
    refine CategoryTheory.Functor.ext (fun j => ?_) fun _ _ _ => Subsingleton.elim _ _
    have e := congrArg (fun t => t.app L φ) (coherentNat.precomp_evalAt
      (G := orderDiagram n P ⋙ discrete) ((walkingBimoduleStrings.{u} n).map f.unop)
      (op (zeroIndex (n + 1))) (stringsObj K'.unop ⟨j⟩))
    refine congrArg (fun s : ComposableArrows P 0 => s.obj 0) (e.trans ?_)
    exact congrArg (fun x => (coherentNat.evalAt (G := orderDiagram n P ⋙ discrete)
      (op (zeroIndex (n + 1))) x).app L φ) (map_stringsObj f.unop j)

/-- **The monads and bimodules of an order are the order**, in every dimension. -/
theorem isIso_orderChain (hP : IsCompleteNFoldSegal (orderDiagram n P ⋙ discrete)) :
    IsIso (orderChain n P) := by
  have : ∀ K, IsIso ((orderChain n P).app K) := fun K => by
    refine isIso_of_bijective_ofNatTrans (S := (orderDiagram n P).obj K) _ ⟨fun α β h => ?_,
      fun c => ?_⟩
    · refine hom_ext_stringsObj fun j => ?_
      have hj := congrArg (fun s : ComposableArrows P (K.unop 0).len => s.obj j.down) h
      exact (chainValue_ofNatTrans α j.down).symm.trans (hj.trans (chainValue_ofNatTrans β j.down))
    · let d : ComposableArrows P (K.unop 0).len := c
      obtain ⟨α, hα⟩ := exists_hom_orderValue (k := K.unop) hP
        ⟨d.obj, fun _ _ h => leOfHom (d.map (homOfLE h))⟩
      refine ⟨α, CategoryTheory.Functor.ext (fun j => ?_) fun _ _ _ => Subsingleton.elim _ _⟩
      exact (chainValue_ofNatTrans α j).trans (hα j)
  exact NatIso.isIso_of_isIso_app _

/-- **The monads and bimodules of an order form a complete (n+1)-fold Segal space**, when the
order is one. -/
theorem isCompleteNFoldSegal_monadsAndBimodules_order
    (hP : IsCompleteNFoldSegal (orderDiagram n P ⋙ discrete)) :
    IsCompleteNFoldSegal (monadsAndBimodules (orderDiagram n P ⋙ discrete)) :=
  have := isIso_orderChain hP
  IsCompleteNFoldSegal.of_iso (asIso (orderChain n P)).symm hP

end HigherFusion.Condensation

end
