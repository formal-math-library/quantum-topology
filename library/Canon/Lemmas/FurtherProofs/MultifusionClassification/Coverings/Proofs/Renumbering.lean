/-
Spaces over the nerve of the groupoid of finite sets with a strict action of bijections.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.ContextMap
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.Transport

/-!
# Renumbering

Let the simplices of a space over the nerve of the groupoid of finite sets be renumbered along
isomorphisms of strings of finite sets, strictly functorially. Then the space is sharp over the
nerve, and a Kan fibration if the fibres are Kan complexes.

## Main definitions

* `Renumbering`: the action of isomorphisms of strings of finite sets.

## Main results

* `Renumbering.isSharp`, `Renumbering.fibration`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion HomotopicalAlgebra CobordismProgram.Descent
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)

namespace FurtherProofs.MultifusionClassification

theorem Numbers.carry_comp_carry {n : ℕ} (t : ComposableArrows Numbers n) (i j l : Fin (n + 1)) :
    Numbers.carry t i j ≫ Numbers.carry t j l = Numbers.carry t i l := by
  rw [← inv_carry_comp_carry t i j l, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem Numbers.carry_self {n : ℕ} (t : ComposableArrows Numbers n) (i : Fin (n + 1)) :
    Numbers.carry t i i = 𝟙 (t.obj i) :=
  Groupoid.inv_comp _

/-- The bijections between two strings of members of a string of finite sets. -/
def Numbers.carryTrans {m n : ℕ} (t : ComposableArrows Numbers n)
    (φ ψ : Fin (m + 1) ⥤ Fin (n + 1)) : φ ⋙ t ⟶ ψ ⋙ t where
  app i := Numbers.carry t (φ.obj i) (ψ.obj i)
  naturality _ _ f := (congrArg (· ≫ _) (Numbers.map_eq_carry t (φ.map f))).trans
    ((Numbers.carry_comp_carry t _ _ _).trans (Numbers.carry_comp_map t _ (ψ.map f)).symm)

/-- A strict action of isomorphisms of strings of finite sets on the simplices of a space over
their nerve. -/
structure Renumbering {X : SSet.{w}} (q : X ⟶ numbersSpace.{w}.X) where
  /-- Simplices are renumbered. -/
  act {m : SimplexCategory} (x : X.obj (op m)) {s s' : ComposableArrows Numbers m.len}
    (hx : q.app (op m) x = ⟨s⟩) (r : s' ⟶ s) : X.obj (op m)
  /-- The string below. -/
  app_act {m : SimplexCategory} (x : X.obj (op m)) {s s' : ComposableArrows Numbers m.len}
    (hx : q.app (op m) x = ⟨s⟩) (r : s' ⟶ s) : q.app (op m) (act x hx r) = ⟨s'⟩
  /-- The identity acts trivially. -/
  act_id {m : SimplexCategory} (x : X.obj (op m)) {s : ComposableArrows Numbers m.len}
    (hx : q.app (op m) x = ⟨s⟩) : act x hx (𝟙 s) = x
  /-- Composites act one after the other. -/
  act_act {m : SimplexCategory} (x : X.obj (op m)) {s s' s'' : ComposableArrows Numbers m.len}
    (hx : q.app (op m) x = ⟨s⟩) (r : s' ⟶ s) (r' : s'' ⟶ s') :
    act (act x hx r) (app_act x hx r) r' = act x hx (r' ≫ r)
  /-- The action is compatible with simplicial operators. -/
  map_act {m m' : SimplexCategory} (θ : m' ⟶ m) (x : X.obj (op m))
    {s s' : ComposableArrows Numbers m.len} (hx : q.app (op m) x = ⟨s⟩) (r : s' ⟶ s)
    (hx' : q.app (op m') (X.map θ.op x) = ⟨θ.toOrderHom.monotone.functor ⋙ s⟩) :
    X.map θ.op (act x hx r) =
      act (X.map θ.op x) hx' (Functor.whiskerLeft θ.toOrderHom.monotone.functor r)

namespace Renumbering

variable {X : SSet.{w}} {q : X ⟶ numbersSpace.{w}.X} (R : Renumbering q)

/-- The string below a simplex of a simplex. -/
theorem app_eq {n : ℕ} (σ : Δ[n] ⟶ numbersSpace.{w}.X) {m : SimplexCategory}
    (φ : (Δ[n] : SSet.{w}).obj (op m)) : σ.app (op m) φ =
      ⟨(SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ (SSet.yonedaEquiv σ).down⟩ := by
  have h : φ = (Δ[n] : SSet.{w}).map (SSet.stdSimplex.objEquiv φ).op
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{w}))) :=
    SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
  exact (congrArg (σ.app (op m)) h).trans
    (NatTrans.naturality_apply σ (SSet.stdSimplex.objEquiv φ).op _)

/-- The transport over a simplex. -/
def transport {n : ℕ} (σ : Δ[n] ⟶ numbersSpace.{w}.X) :
    (baseChange.complex σ q : SSet.{w}) ⊗ Δ[n] ⟶ baseChange.complex σ q where
  app m := ↾fun z => ⟨(R.act (m := m.unop) z.1.1.1 (z.1.2.trans (app_eq σ z.1.1.2))
    (Numbers.carryTrans _ (SSet.stdSimplex.asOrderHom z.2).monotone.functor _), z.2),
      (R.app_act _ _ _).trans (app_eq σ z.2).symm⟩
  naturality m m' θ := by
    ext z
    have h := z.1.2.trans (app_eq σ z.1.1.2)
    exact Subtype.ext (Prod.ext (R.map_act θ.unop z.1.1.1 h
      (Numbers.carryTrans _ (SSet.stdSimplex.asOrderHom z.2).monotone.functor _)
      ((NatTrans.naturality_apply q θ z.1.1.1).trans
        (congrArg (numbersSpace.{w}.X.map θ) h))).symm rfl)

theorem transport_toBase {n : ℕ} (σ : Δ[n] ⟶ numbersSpace.{w}.X) :
    R.transport σ ≫ toBase σ q = snd _ _ := rfl

theorem lift_transport {n : ℕ} (σ : Δ[n] ⟶ numbersSpace.{w}.X) :
    lift (𝟙 _) (toBase σ q) ≫ R.transport σ = 𝟙 _ := by
  ext m z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h : Numbers.carryTrans (SSet.yonedaEquiv σ).down
      (SSet.stdSimplex.asOrderHom z.1.2).monotone.functor
        (SSet.stdSimplex.asOrderHom z.1.2).monotone.functor = 𝟙 _ :=
    NatTrans.ext (funext fun i => Numbers.carry_self _ _)
  exact (congrArg (R.act (m := m.unop) z.1.1 (z.2.trans (app_eq σ z.1.2))) h).trans (R.act_id _ _)

theorem transport_transport {n : ℕ} (σ : Δ[n] ⟶ numbersSpace.{w}.X) :
    R.transport σ ▷ Δ[n] ≫ R.transport σ = fst _ _ ▷ Δ[n] ≫ R.transport σ := by
  ext m z
  refine Subtype.ext (Prod.ext ?_ rfl)
  refine (R.act_act (m := m.unop) z.1.1.1.1 (z.1.1.2.trans (app_eq σ z.1.1.1.2)) _ _).trans
    (congrArg (R.act _ _) (NatTrans.ext (funext fun i => ?_)))
  exact Numbers.carry_comp_carry _ _ _ _

include R in
/-- A space with renumbering is sharp. -/
theorem isSharp : IsSharp q :=
  isSharp_of_transport fun _ σ => ⟨R.transport σ, R.transport_toBase σ, R.lift_transport σ⟩

include R in
/-- A space with renumbering whose fibres are Kan complexes is a Kan fibration. -/
theorem fibration (hq : ∀ b : Δ[0] ⟶ numbersSpace.{w}.X,
    SSet.KanComplex (baseChange.complex b q : SSet.{w})) : Fibration q :=
  fibration_of_transport (fun _ σ => ⟨R.transport σ, R.transport_toBase σ, R.lift_transport σ,
    R.transport_transport σ⟩) hq

end Renumbering

end FurtherProofs.MultifusionClassification
