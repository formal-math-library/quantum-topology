/-
Chains of simplices of a simplex with values of a presheaf at the last one.
-/
import Canon.Lemmas.HigherCat.PartContraction
import Canon.Lemmas.Links2.SharpMap
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Chains of simplices

Let `W` and `Z` be presheaves of simplicial sets on the simplices of `Δ[n]`, with maps from `W` and
`Δ[n]` to `Z`. The chains of simplices with a simplex of the first one and one of `W` at the last
one, over the same simplex of `Z`, form a bisimplicial set. In one direction it is a coproduct of
fibre products, and in the other one it is the nerve of a category, which contracts to the starts of
the chains.

## Main definitions and results

* `FurtherProofs.SimplicialSpaces.Simplices.bar`: the bisimplicial set.
* `FurtherProofs.SimplicialSpaces.Simplices.isWeakEquivalence_diag_barChange`: maps that are weak
  equivalences on the fibre products.
* `FurtherProofs.SimplicialSpaces.Simplices.isWeakEquivalence_diag_of_fibres`: the contraction.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismProgram.Bisimplicial SatakeTheory.AnimatedEquivalence
open Published2.SharpMap (fibreProduct)

namespace FurtherProofs.SimplicialSpaces

/-- The simplices of a standard simplex. -/
abbrev Simplices (n : ℕ) : Type := ULiftHom.{u} (Over ⦋n⦌)

namespace Simplices

variable {n : ℕ}

/-- The dimension of a simplex. -/
abbrev dim (a : Simplices.{u} n) : SimplexCategory := (ULiftHom.objDown a).left

/-- The vertices of a simplex. -/
abbrev hom (a : Simplices.{u} n) : a.dim ⟶ ⦋n⦌ := (ULiftHom.objDown a).hom

/-- The simplicial sets of the simplices. -/
abbrev toSSet (n : ℕ) : Simplices.{u} n ⥤ SSet.{u} :=
  ULiftHom.down ⋙ Over.forget _ ⋙ SSet.stdSimplex

variable {W Z : (Simplices.{u} n)ᵒᵖ ⥤ SSet.{u}} (q : W ⟶ Z)
  (x : (Functor.const _).obj (Δ[n] : SSet.{u}) ⟶ Z)

/-- The simplices of `W b` with a simplex of `a` over the same simplex of `Z b`. -/
abbrev pairs (a b : Simplices.{u} n) : SSet.{u} :=
  (fibreProduct (q.app (op b)) (SSet.stdSimplex.map a.hom ≫ x.app (op b)) : SSet.{u})

/-- The action of morphisms on pairs. -/
def pairsMap {a a' b b' : Simplices.{u} n} (f : a ⟶ a') (g : b' ⟶ b) :
    pairs q x a b ⟶ pairs q x a' b' :=
  SSet.Subcomplex.lift ((fibreProduct _ _).ι ≫ (W.map g.op ⊗ₘ (toSSet n).map f)) (by
    rintro l - ⟨⟨⟨w, t⟩, h⟩, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality g.op) l) w).trans ?_
    refine (congrArg ((Z.map g.op).app l) h).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (x.naturality g.op) l) _).symm.trans ?_
    refine congrArg ((x.app (op b')).app l) ?_
    refine SSet.stdSimplex.objEquiv.injective ?_
    exact (congrArg (SSet.stdSimplex.objEquiv t ≫ ·) (Over.w f.down).symm).trans
      (Category.assoc _ _ _).symm)

/-- The chains of simplices with a pair for the first and the last one. -/
def bar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj j := sigmaSSet fun c : ComposableArrows (Simplices.{u} n) j.unop.len =>
    pairs q x (c.obj 0) (c.obj (Fin.last _))
  map {j j'} θ := sigmaDesc fun c => pairsMap q x (firstMap θ c) (lastMap θ c) ≫
    sigmaInj (fun c : ComposableArrows (Simplices.{u} n) j'.unop.len =>
      pairs q x (c.obj 0) (c.obj (Fin.last _))) (pullChain θ c)
  map_id j := by
    ext l ⟨c, ⟨w, t⟩, h⟩
    refine congrArg (Sigma.mk c) (Subtype.ext (Prod.ext ?_ ?_))
    · exact presheafMap_id_app W w (c.map_id _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c ⋙ toSSet n).map_id 0) l) t
  map_comp {j j' j''} θ θ' := by
    ext l ⟨c, ⟨w, t⟩, h⟩
    refine congrArg (Sigma.mk (pullChain (θ ≫ θ') c)) (Subtype.ext (Prod.ext ?_ ?_))
    · exact presheafMap_comp_app W (lastMap θ' (pullChain θ c)) (lastMap θ c)
        (c.map_comp (homOfLE _) (homOfLE _)) w
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((c ⋙ toSSet n).map_comp (homOfLE _) (homOfLE _)) l) t

variable {q x} {W' Z' : (Simplices.{u} n)ᵒᵖ ⥤ SSet.{u}} {q' : W' ⟶ Z'}
  {x' : (Functor.const _).obj (Δ[n] : SSet.{u}) ⟶ Z'} {α : W ⟶ W'} {β : Z ⟶ Z'}
  (h : q ≫ β = α ≫ q') (h' : x ≫ β = x')

/-- The action of maps on pairs. -/
def pairsChange (a b : Simplices.{u} n) : pairs q x a b ⟶ pairs q' x' a b :=
  SSet.Subcomplex.lift ((fibreProduct _ _).ι ≫ (α.app (op b) ▷ _)) (by
    rintro l - ⟨⟨⟨w, t⟩, e⟩, rfl⟩
    subst h'
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h (op b)) l)
      w).symm.trans (congrArg ((β.app (op b)).app l)
        (show (q.app (op b)).app l w = (x.app (op b)).app l _ from e)))

/-- The action of maps on chains with pairs. -/
def barChange : bar q x ⟶ bar q' x' where
  app j := sigmaMap fun c : ComposableArrows (Simplices.{u} n) j.unop.len =>
    pairsChange h h' (c.obj 0) (c.obj (Fin.last _))
  naturality j j' θ := by
    ext l ⟨c, ⟨w, t⟩, e⟩
    refine congrArg (Sigma.mk (pullChain θ c)) (Subtype.ext (Prod.ext ?_ rfl))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (lastMap θ c).op) l) w

/-- A map that is a weak equivalence on all pairs is one on the chains. -/
theorem isWeakEquivalence_diag_barChange
    (hα : ∀ a b, IsWeakEquivalence (pairsChange h h' a b)) :
    IsWeakEquivalence (diag.map (barChange h h')) :=
  isWeakEquivalence_diag_map _ fun j => isWeakEquivalence_sigmaMap
    (fun c : ComposableArrows (Simplices.{u} n) j.unop.len =>
      pairsChange h h' (c.obj 0) (c.obj (Fin.last _))) fun _ => hα _ _

/-- A map to `⦋n⦌` as a simplex. -/
abbrev simplex {l : SimplexCategory} (ψ : l ⟶ ⦋n⦌) : Simplices.{u} n := ULiftHom.objUp (Over.mk ψ)

/-- A map from a simplex to another one. -/
abbrev homMk {l : SimplexCategory} {ψ : l ⟶ ⦋n⦌} {a : Simplices.{u} n} (t : l ⟶ a.dim)
    (e : t ≫ a.hom = ψ) : simplex ψ ⟶ a := ⟨Over.homMk t e⟩

/-- The map from the first to the last object of a chain. -/
abbrev total {j : ℕ} (c : ComposableArrows (Simplices.{u} n) j) : c.obj 0 ⟶ c.obj (Fin.last _) :=
  c.map (homOfLE (Fin.zero_le (Fin.last _)))

/-- **A map from the chains with pairs is a weak equivalence if its fibres are starts of chains**:
the chains that start over a given simplex `ψ` and restrict to a given `w₀` over it. They are those
of a category with an initial object. -/
theorem isWeakEquivalence_diag_of_fibres {R : SSet.{u}} (γ : bar q x ⟶ (Functor.const _).obj R)
    (h : ∀ (l : SimplexCategoryᵒᵖ) (y : R.obj l), ∃ (ψ : l.unop ⟶ ⦋n⦌)
      (w₀ : (W.obj (op (simplex ψ))).obj l),
      (q.app _).app l w₀ = (x.app (op (simplex ψ))).app l (SSet.stdSimplex.objEquiv.symm ψ) ∧
      ∀ (j : SimplexCategoryᵒᵖ) (c : ComposableArrows (Simplices.{u} n) j.unop.len)
        (z : (pairs q x (c.obj 0) (c.obj (Fin.last _))).obj l),
        (γ.app j).app l ⟨c, z⟩ = y ↔ ∃ e : SSet.stdSimplex.objEquiv z.1.2 ≫ (c.obj 0).hom = ψ,
          (W.map (homMk _ e ≫ total c).op).app l z.1.1 = w₀) :
    IsWeakEquivalence (diag.map γ) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun l => ?_
  refine isWeakEquivalence_of_contractsToPoint_fibres (I := R.obj l) _ fun y => ?_
  obtain ⟨ψ, w₀, hw, hy⟩ := h l y
  let Φ : Simplices.{u} n ⥤ Type u := coyoneda.obj (op (simplex ψ))
  let Q : ObjectProperty (TwistedElement W Φ l) := fun z =>
    (q.app (op z.base)).app l z.simplex =
      (x.app (op z.base)).app l (SSet.stdSimplex.objEquiv.symm ψ) ∧
    (W.map (Quiver.Hom.op (z.coefficient : simplex ψ ⟶ z.base))).app l z.simplex = w₀
  have hQ : ContractsToPoint (nervePart Q : SSet.{u}) :=
    contractsToPoint_nervePart Q (z := ⟨simplex ψ, w₀, 𝟙 _⟩)
      ⟨hw, presheafMap_id_app W w₀ rfl⟩ fun c hc =>
      ⟨⟨c.coefficient, hc.2, Category.id_comp (show simplex ψ ⟶ c.base from c.coefficient)⟩,
        fun g => TwistedElement.hom_ext ((Category.id_comp _).symm.trans g.map_coefficient)⟩
  have hQ' {z z' : TwistedElement W Φ l} (f : z ⟶ z') (hz : Q z') : Q z := by
    refine ⟨(congrArg ((q.app (op z.base)).app l) f.map_simplex).symm.trans ?_,
      (congrArg ((W.map (Quiver.Hom.op (z.coefficient : simplex ψ ⟶ z.base))).app l)
        f.map_simplex).symm.trans ((presheafMap_comp_app W _ f.base
          f.map_coefficient.symm z'.simplex).symm.trans hz.2)⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality f.base.op) l) _).trans
      ((congrArg ((Z.map f.base.op).app l) hz.1).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (x.naturality f.base.op) l) _).symm)
  let D (j : SimplexCategoryᵒᵖ) (b : BarSimplex W Φ j.unop.len l) : Prop :=
    (q.app (op (b.1.1.obj (Fin.last _)))).app l b.2 =
      (x.app (op (b.1.1.obj (Fin.last _)))).app l (SSet.stdSimplex.objEquiv.symm ψ) ∧
    (W.map (Quiver.Hom.op ((b.1.2 : simplex ψ ⟶ b.1.1.obj 0) ≫ total b.1.1))).app l b.2 = w₀
  have hom_eq {a : Simplices.{u} n} {g g' : simplex ψ ⟶ a} (h : g.down.left = g'.down.left) :
      g = g' := ULift.ext _ _ (Over.OverMorphism.ext h)
  let π : (bar q x).flip.obj l ⟶ discrete.obj (R.obj l) := ((flipFunctor _ _ _).map γ).app l
  let F := SSet.DiscreteBase.fibre π y
  let κ : (F : SSet.{u}) ⟶ (coefficientBar W Φ).flip.obj l :=
    { app := fun j => ↾fun v => (⟨⟨v.1.1, homMk _ ((hy j v.1.1 v.1.2).1 v.2).choose⟩, v.1.2.1.1⟩ :
        BarSimplex W Φ j.unop.len l)
      naturality := fun j j' θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => ?_
        exact barSimplex_ext (P := W) (Φ := Φ) (c := pullChain θ v.1.1) (hom_eq rfl) rfl }
  have hκ (j) (v : F.obj j) : D j (κ.app j v) := by
    have h := (hy j v.1.1 v.1.2).1 v.2
    refine ⟨v.1.2.2.trans (congrArg ((x.app _).app l) ?_), h.choose_spec⟩
    exact SSet.stdSimplex.objEquiv.injective h.choose
  let r (j : SimplexCategoryᵒᵖ) (b : BarSimplex W Φ j.unop.len l) (hb : D j b) : F.obj j :=
    ⟨⟨b.1.1, ⟨(b.2, SSet.stdSimplex.objEquiv.symm (b.1.2 : simplex ψ ⟶ b.1.1.obj 0).down.left),
      hb.1.trans (congrArg ((x.app _).app l) (SSet.stdSimplex.objEquiv.injective
        (Over.w (b.1.2 : simplex ψ ⟶ b.1.1.obj 0).down).symm))⟩⟩,
      (hy j _ _).2 ⟨Over.w (b.1.2 : simplex ψ ⟶ b.1.1.obj 0).down, (congrArg
        (fun g : simplex ψ ⟶ b.1.1.obj 0 => (W.map (Quiver.Hom.op (g ≫ total b.1.1))).app l b.2)
          (hom_eq rfl)).trans hb.2⟩⟩
  have hs (j) (s : (nervePart Q).obj j) : D j ((TwistedElement.chains W Φ l).app j s.1) := by
    let t : ComposableArrows (TwistedElement W Φ l) j.unop.len := s.1
    refine ⟨(s.2 (Fin.last _)).1, .trans ?_ (s.2 (Fin.last _)).2⟩
    exact congrArg (fun g : simplex ψ ⟶ (t.obj (Fin.last _)).base =>
      (W.map g.op).app l (t.obj (Fin.last _)).simplex)
        (t.map (homOfLE (Fin.zero_le (Fin.last _)))).map_coefficient
  have he (j) (v : F.obj j) : (TwistedElement.chains W Φ l).app j
      ((κ ≫ inv (TwistedElement.chains W Φ l)).app j v) = κ.app j v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show (κ ≫ inv (TwistedElement.chains W Φ l)) ≫ TwistedElement.chains W Φ l = κ by simp) j) v
  let i : (F : SSet.{u}) ⟶ (nervePart Q : SSet.{u}) :=
    SSet.Subcomplex.lift (κ ≫ inv (TwistedElement.chains W Φ l)) (by
      rintro j - ⟨v, rfl⟩ i
      let s : ComposableArrows (TwistedElement W Φ l) j.unop.len :=
        (κ ≫ inv (TwistedElement.chains W Φ l)).app j v
      have e : (TwistedElement.chains W Φ l).app j s = κ.app j v := he j v
      have d : D j ((TwistedElement.chains W Φ l).app j s) := by
        rw [e]
        exact hκ j v
      exact hQ' (s.map (homOfLE (Fin.le_last i))) ⟨d.1, .trans (congrArg
        (fun g : simplex ψ ⟶ (s.obj (Fin.last _)).base =>
          (W.map g.op).app l (s.obj (Fin.last _)).simplex)
            (s.map (homOfLE (Fin.zero_le (Fin.last _)))).map_coefficient.symm) d.2⟩)
  refine hQ.of_retract i
    { app := fun j => ↾fun s => r j _ (hs j s)
      naturality := fun j j' θ => ?_ } ?_
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have key : ∀ b (hb : D j b) b' (hb' : D j' b'),
        b' = ((coefficientBar W Φ).flip.obj l).map θ b →
          r j' b' hb' = (F : SSet.{u}).map θ (r j b hb) := by
      rintro b hb b' hb' rfl
      rfl
    exact key _ (hs j s) _ (hs j' ((nervePart Q : SSet.{u}).map θ s))
      (NatTrans.naturality_apply (TwistedElement.chains W Φ l) θ s.1)
  · ext j v
    have key : ∀ b (hb : D j b), b = κ.app j v → r j b hb = v := by
      rintro b hb rfl
      exact Subtype.ext (congrArg (Sigma.mk _) (Subtype.ext rfl))
    exact key _ (hs j (i.app j v)) (he j v)

end Simplices

end FurtherProofs.SimplicialSpaces
