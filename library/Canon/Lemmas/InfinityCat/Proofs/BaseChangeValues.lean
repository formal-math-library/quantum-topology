import Canon.Lemmas.InfinityCat.CommutativeModules.InertPushforward
import Canon.Lemmas.InfinityCat.Proofs.PairLabels

/-!
# Values of a change of algebras at labelled maps

Module simplices are read off from maps on the nerves of the semi-inert maps over their chains.
Along the inert maps `⟨2⟩ ⟶ ⟨1⟩` the labelled maps of a pair become those of a module, for the
second point, and those of the start of a restricted algebra, for the first; at pure maps an
admissible extension has the values of the family it extends.

## Main results

* `InfinityCat.LabelledSemiInert.pairLeg_zero`
* `InfinityCat.LabelledSemiInert.pairLeg_one`
* `InfinityCat.LabelledSemiInert.app_eq_of_isPure`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPointed

noncomputable section

namespace InfinityCat

namespace SemiInertOver

/-- At maps of one position the algebras' part is the algebra there, at the targets. -/
theorem algebraPart_app_of_lev {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n : ℕ}
    {σ : ComposableArrows FinPtd.{u} n}
    (alg : (Δ[n] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (l : Fin (n + 1))
    {B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    (hB : alg.app _ (SSet.stdSimplex.obj₀Equiv.symm l) = B) {m : SimplexCategoryᵒᵖ}
    (z : (nerve (SemiInertOver σ)).obj m)
    (hz : ∀ i, ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj i).obj.left = l) :
    (algebraPart (σ := σ) alg).app m z = (algebraSection q B).app m ((target σ).app m z) := by
  subst hB
  have e : (toSimplex σ).app m z = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l) :
      NFin.{u} ⟶ Δ[n]).app m ((target σ).app m z) := by
    induction m using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ r =>
    exact SSet.stdSimplex.ext _ _ fun t ↦ hz t
  change (algebraEval q).app m (alg.app m ((toSimplex σ).app m z), (target σ).app m z) = _
  rw [e, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, SSet.const_comp]
  rfl

variable {k : ℕ}

/-- The semi-inert maps out of `⟨1⟩` at a position of the chain that stays there. -/
def atPosition (l : Fin (1 + 1)) :
    SemiInertOver (pointChain.{u} 0) ⥤ SemiInertOver (pointChain.{u} 1) where
  obj a := ⟨{ left := l, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map g := ObjectProperty.homMk { left := 𝟙 _, right := g.hom.right, w := g.hom.w }

/-- They are the same semi-inert maps. -/
theorem atPosition_toArrows (l : Fin (1 + 1)) :
    atPosition.{u} l ⋙ toArrows (pointChain.{u} 1) = toArrows (pointChain.{u} 0) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl))

/-- The semi-inert maps out of `⟨1⟩` at the end of a step into it. -/
def atStepEnd (φ : FinPtd.of.{u} k ⟶ FinPtd.of 1) :
    SemiInertOver (pointChain.{u} 0) ⥤ SemiInertOver (ComposableArrows.mk₁ φ) where
  obj a := ⟨{ left := 1, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map {a b} g := ObjectProperty.homMk
    { left := 𝟙 _
      right := g.hom.right
      w := (congrArg (· ≫ b.obj.hom) ((ComposableArrows.mk₁ φ).map_id 1)).trans g.hom.w }

/-- They are the same semi-inert maps. -/
theorem atStepEnd_toArrows (φ : FinPtd.of.{u} k ⟶ FinPtd.of 1) :
    atStepEnd φ ⋙ toArrows (ComposableArrows.mk₁ φ) = toArrows (pointChain.{u} 0) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ ((ComposableArrows.mk₁ φ).map_id 1) rfl))

end SemiInertOver

namespace CommutativeModuleSimplex

open SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n m : ℕ} {σ : ComposableArrows FinPtd.{u} n}
  {σ' : ComposableArrows FinPtd.{u} m}

/-- A face or degeneracy over any chain restricts along a functor that lifts the positions. -/
theorem toNerve_map_eq (x : CommutativeModuleSimplex q ⦋n⦌) (h : x.chain = SSet.yonedaEquiv.symm σ)
    (τ : ⦋m⦌ ⟶ ⦋n⦌)
    (h' : CommutativeModuleSimplex.chain ((commutativeModules q).map τ.op x) =
      SSet.yonedaEquiv.symm σ')
    (Φ : SemiInertOver σ' ⥤ SemiInertOver σ)
    (hl : ∀ a, (Φ.obj a).obj.left = τ.toOrderHom a.obj.left)
    (hΦ : Φ ⋙ toArrows σ = toArrows σ') :
    CommutativeModuleSimplex.toNerve ((commutativeModules q).map τ.op x) h' =
      nerveMap Φ ≫ x.toNerve h := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine congrArg (x.map.app k) (Subtype.ext (Prod.ext ?_ ?_))
  · induction k using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ r =>
    exact SSet.stdSimplex.ext _ _ fun t ↦ (hl _).symm
  · exact congrArg (fun Ψ ↦ (nerveMap Ψ).app k z) hΦ.symm

end CommutativeModuleSimplex

namespace LabelledSemiInert

open SemiInertOver

/-- Where all maps are pure an extension has the values of what it extends. -/
theorem app_eq_of_isPure {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {C : SSet.{u}}
    {F : nerve (LabelledSemiInert σ) ⟶ C} {G : nerve (SemiInertOver σ) ⟶ C}
    (hFG : nerveMap (ofSemiInert σ) ≫ F = G) {m : SimplexCategoryᵒᵖ}
    (z : (nerve (LabelledSemiInert σ)).obj m)
    (hz : ∀ i, IsPure ((z : ComposableArrows (LabelledSemiInert σ) m.unop.len).obj i)) :
    F.app m z = G.app m ((nerveMap (forget σ)).app m z) :=
  (congrArg (F.app m) (comp_forget_ofSemiInert _ hz).symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hFG m) _)

/-- Labelled maps with the same position, target, map and labels agree. -/
theorem obj_ext {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {a b : LabelledSemiInert σ}
    (hl : a.base.obj.left = b.base.obj.left) (hr : a.base.obj.right = b.base.obj.right)
    (hh : HEq a.base.obj.hom b.base.obj.hom) (hlab : HEq a.label b.label) : a = b := by
  obtain ⟨⟨⟨l, T, f⟩, hf⟩, lb, h₁, h₂⟩ := a
  obtain ⟨⟨⟨l', T', f'⟩, hf'⟩, lb', h₁', h₂'⟩ := b
  change l = l' at hl
  change T = T' at hr
  subst hl hr
  cases hh
  cases hlab
  rfl

/-- Functors to labelled maps agree when they do on objects and on targets. -/
theorem functor_ext {J : Type*} [Category J] {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    {Φ Ψ : J ⥤ LabelledSemiInert σ} (ho : ∀ j, Φ.obj j = Ψ.obj j)
    (hm : ∀ {i j : J} (g : i ⟶ j), HEq (Φ.map g).toHom.hom.right (Ψ.map g).toHom.hom.right) :
    Φ = Ψ := by
  refine CategoryTheory.Functor.hext ho fun i j g ↦ ?_
  have key : ∀ {a b a' b' : LabelledSemiInert σ} (f : a ⟶ b) (f' : a' ⟶ b'),
      a = a' → b = b' → HEq f.toHom.hom.right f'.toHom.hom.right → HEq f f' := by
    rintro a b a' b' f f' rfl rfl h
    exact heq_of_eq (hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (eq_of_heq h))))
  exact key _ _ (ho i) (ho j) (hm g)

/-- The maps `ρ^i` out of `⟨2⟩` are inert, as steps. -/
theorem isInert_mk₁_rho (i : Fin 2) : FinPtd.IsInert
    ((ComposableArrows.mk₁ (FinPtd.rho.{u} 2 i)).map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))) :=
  fun j ↦ ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
    fun y hy ↦ by
      by_contra hne
      exact nomatch hy.symm.trans (if_neg hne)⟩

/-- The labelled maps of a pair over `ρ^i`. -/
abbrev pairLeg (i : Fin 2) : SemiInertOver (pointChain.{u} 0) ⥤ LabelledSemiInert (pointChain 1) :=
  atStepEnd (FinPtd.rho.{u} 2 i) ⋙
    toStart (ComposableArrows.mk₁ (FinPtd.rho 2 i)) (isInert_mk₁_rho i) ⋙ pairLabel

/-- Over `ρ^2` a pair is its module. -/
theorem pairLeg_one :
    pairLeg.{u} 1 = atPosition 0 ⋙ ofSemiInert (pointChain.{u} 1) := by
  refine functor_ext (fun a ↦ obj_ext rfl rfl ?_ ?_) fun _ ↦ HEq.rfl
  · refine heq_of_eq (funext fun i : Fin 1 ↦ ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · refine heq_of_eq (funext fun p ↦ ?_)
    change markLabel ((FinPtd.rho.{u} 2 1 ≫ a.obj.hom) (0 : Fin 2)) 0 p = 0
    exact markLabel_of_ne fun h ↦ Option.some_ne_none p h.symm

/-- Over `ρ^1` a pair is the start of the restricted algebra. -/
theorem pairLeg_zero : pairLeg.{u} 0 = atPosition 0 ⋙ levelLabel := by
  refine functor_ext (fun a ↦ obj_ext rfl rfl ?_ ?_) fun _ ↦ HEq.rfl
  · refine heq_of_eq (funext fun i : Fin 1 ↦ ?_)
    rfl
  · refine heq_of_eq (funext fun p ↦ ?_)
    rfl

end LabelledSemiInert

end InfinityCat
