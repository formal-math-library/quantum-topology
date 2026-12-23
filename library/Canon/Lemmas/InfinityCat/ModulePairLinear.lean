import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleActions
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps
import Canon.Lemmas.InfinityCat.ModulePairValues
import Canon.Lemmas.InfinityCat.ModuleTensorUnit

/-!
# Edges over the fold are linear

An edge of `Mod_A(C)^⊗` from a pair of modules `M` and `N` to a module `Y` over the active map
`⟨2⟩ ⟶ ⟨1⟩` has values at the squares of semi-inert maps out of `⟨2⟩` and `⟨1⟩`.  The value at the
fold is a map from `M` and `N` to `Y`, and the value at the fold beside a third point shows that
this map carries the product of a scalar with an element of `M` to the product of the scalar with
the image.

## Main results

* `InfinityCat.PairLinear.carries_of_fold`
* `InfinityCat.PairLinear.modulePairCocone_app_pair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.FurtherTheory InfinityCat.SemiInertOver

namespace InfinityCat

namespace TwoPointed

/-- The pair with a third point. -/
def triple : TwoPointed.{u} :=
  MorphismProperty.Under.mk active
    (show FinPtd.of.{u} 2 ⟶ FinPtd.of 3 from fun i => some (Fin.castSucc (n := 2) i))
    ⟨fun _ => Option.some_ne_none _, fun _ _ h => Fin.castSucc_injective _ (Option.some.inj h)⟩

/-- The map that sends the third point to a point of the pair. -/
def absorb (a : Fin 2) : triple.{u} ⟶ pair :=
  MorphismProperty.Under.homMk (fun j => some (Fin.lastCases (n := 2) a id j))
    (funext fun _ => congrArg some (Fin.lastCases_castSucc _)) fun _ => Option.some_ne_none _

/-- Forgetting the third point. -/
def tripleToPair : toUnder.obj triple.{u} ⟶ toUnder.obj pair :=
  Under.homMk (show FinPtd.of.{u} 3 ⟶ FinPtd.of 2 from ![some (0 : Fin 2), some (1 : Fin 2), none])
    (funext fun (i : Fin 2) => by fin_cases i <;> rfl)

/-- Forgetting the pair. -/
def tripleToScalar :
    toUnder.obj triple.{u} ⟶ Under.mk (fun _ => none : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) :=
  Under.homMk (FinPtd.rho.{u} 3 2) (funext fun (i : Fin 2) => by fin_cases i <;> rfl)

end TwoPointed

namespace PairLinear

/-- The fold of two points, as a chain. -/
abbrev foldChain : ComposableArrows FinPtd.{u} 1 :=
  ComposableArrows.mk₁ (FinPtd.fold.{u} 2)

/-- A semi-inert map out of the pair. -/
abbrev atPair (x : Under (FinPtd.of.{u} 2)) (hx : FinPtd.IsSemiInert x.hom) :
    SemiInertOver foldChain.{u} :=
  ⟨{ left := (0 : Fin 2), right := x.right, hom := x.hom }, hx⟩

/-- A map out of the point. -/
abbrev atPoint (x : MarkedPointed.{u}) : SemiInertOver foldChain.{u} :=
  ⟨{ left := (1 : Fin 2), right := x.right, hom := x.hom }, MarkedPointed.isSemiInert_hom x⟩

/-- Maps under the pair. -/
def pairHom {x y : Under (FinPtd.of.{u} 2)} (g : x ⟶ y) (hx : FinPtd.IsSemiInert x.hom)
    (hy : FinPtd.IsSemiInert y.hom) : atPair x hx ⟶ atPair y hy :=
  ObjectProperty.homMk
    { left := 𝟙 _, right := g.right, w := (Category.id_comp _).trans (Under.w g).symm }

/-- Maps under the point. -/
def pointHom {x y : MarkedPointed.{u}} (g : x ⟶ y) : atPoint x ⟶ atPoint y :=
  ObjectProperty.homMk
    { left := 𝟙 _, right := g.right, w := (Category.id_comp _).trans (Under.w g).symm }

/-- Maps over the fold. -/
def foldHom {x : Under (FinPtd.of.{u} 2)} {y : MarkedPointed.{u}} (hx : FinPtd.IsSemiInert x.hom)
    (f : x.right ⟶ y.right) (w : x.hom ≫ f = FinPtd.fold 2 ≫ y.hom) : atPair x hx ⟶ atPoint y :=
  ObjectProperty.homMk
    { left := homOfLE (by decide : (0 : Fin 2) ≤ 1), right := f, w := w.symm }

/-- The fold as a map from the identity of the pair to that of the point. -/
def foldPair : atPair (TwoPointed.toUnder.obj TwoPointed.pair.{u}) (FinPtd.isSemiInert_id _) ⟶
    atPoint (Under.mk (𝟙 (FinPtd.of.{u} 1))) :=
  foldHom _ (FinPtd.fold 2) ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The values of an edge over the fold at one end are those of its source or target. -/
theorem toNerve_app_of_end {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} {f : Edge X Y}
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u})
    (i : Fin 2) {Δ : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertOver foldChain.{u})).obj Δ)
    {t : (Δ[0] : SSet.{u}).obj Δ}
    (hz : (toSimplex foldChain.{u}).app Δ z = (stdSimplex.δ i).app Δ t) :
    ∃ hp : (t, (nerveMap (toArrows foldChain.{u})).app Δ z) ∈
        (matchedPairs (CommutativeModuleSimplex.chain (![Y, X] i).1)
          semiInertArrows.source).obj Δ, (CommutativeModuleSimplex.toNerve f.edge.1 h).app Δ z =
      (CommutativeModuleSimplex.map (![Y, X] i).1).app Δ ⟨_, hp⟩ := by
  have key : ∀ p : (matchedPairs (CommutativeModuleSimplex.chain f.edge.1)
      semiInertArrows.source : SSet.{u}).obj Δ, p.1.1 = (stdSimplex.δ i).app Δ t →
      ∃ hp : (t, p.1.2) ∈ (matchedPairs (CommutativeModuleSimplex.chain (![Y, X] i).1)
        semiInertArrows.source).obj Δ, (CommutativeModuleSimplex.map f.edge.1).app Δ p =
          (CommutativeModuleSimplex.map (![Y, X] i).1).app Δ ⟨(t, p.1.2), hp⟩ := by
    clear h
    obtain ⟨e, rfl, rfl⟩ := f
    rintro ⟨⟨_, s⟩, hp⟩ rfl
    match i with
    | 0 => exact ⟨hp, rfl⟩
    | 1 => exact ⟨hp, rfl⟩
  exact key ((Subcomplex.homOfLE (le_of_eq (congrArg (matchedPairs · semiInertArrows.source)
    h.symm))).app Δ ((toDomain foldChain).app Δ z)) hz

/-- The value of an edge over the fold at a map under the point. -/
theorem toNerve_pointHom {X : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    {Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌} {f : Edge X Y.1}
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u})
    {x y : MarkedPointed.{u}} (g : x ⟶ y) :
    (CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointHom g)) =
      valueEdge Y g := by
  obtain ⟨hp, e⟩ := toNerve_app_of_end h 0 (Δ := op ⦋1⦌) (ComposableArrows.mk₁ (pointHom g))
    (t := (stdSimplex.{u}.obj ⦋0⦌).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  refine e.trans (congrArg (Y.1.1.map.app (op ⦋1⦌)) (Subtype.ext (Prod.ext rfl ?_)))
  exact (nerveMap_app_mk₁ (toArrows foldChain) _).trans
    (Eq.trans rfl (nerveMap_app_mk₁ MarkedPointed.toArrows g).symm)

/-- At null maps the values of an edge over the fold are those of the algebra. -/
theorem toNerve_app_of_isNull {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌} {f : Edge X Y}
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u})
    {a b : SemiInertOver foldChain.{u}} (k : a ⟶ b) (ha : IsNull a) (hb : IsNull b) :
    (CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌) (ComposableArrows.mk₁ k) =
      (algebraSection q A).app (op ⦋1⦌) (ComposableArrows.mk₁ k.hom.right) := by
  refine (CommutativeModuleSimplex.toNerve_of_isNull _ h (m := op ⦋1⦌) (ComposableArrows.mk₁ k)
    (Fin.forall_fin_two.2 ⟨ha, hb⟩)).trans ?_
  rw [MarkedPointed.algebra_eq]
  exact congrArg ((algebraSection q A).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ k)

/-- The cocone of an edge over the fold at the identity of the pair. -/
theorem modulePairCocone_app_pair {X Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    {f : Edge X Y} (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge)
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u}) :
    (modulePairCocone q A f hf).app (op ⦋1⦌)
      ((nerve TwoPointed.{u}).σ 0 (nerveEquiv.symm TwoPointed.pair),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      (CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌)
        (ComposableArrows.mk₁ foldPair) := by
  refine congrArg (f.edge.1.map.app (op ⦋1⦌)) (Subtype.ext (Prod.ext ?_ ?_))
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  · exact ComposableArrows.ext₁ rfl rfl rfl

section

variable {V : nerve (Under (FinPtd.of.{u} 2)) ⟶ C}
  {F : nerve (Under (FinPtd.of.{u} 2)) ⟶ (commutativeModulesOver q A : SSet.{u})}
  (hF : HasPushedValues q A V F)

include hF

/-- The value of an edge over the fold at a map under the pair. -/
theorem toNerve_pairHom {Y : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌}
    {f : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.of.{u} 2))))) Y}
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u})
    {x y : Under (FinPtd.of.{u} 2)} (g : x ⟶ y) (hx : FinPtd.IsSemiInert x.hom)
    (hy : FinPtd.IsSemiInert y.hom) :
    (CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (pairHom g hx hy)) = V.app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨hp, e⟩ := toNerve_app_of_end h 1 (Δ := op ⦋1⦌) (ComposableArrows.mk₁ (pairHom g hx hy))
    (t := (stdSimplex.{u}.obj ⦋0⦌).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  refine e.trans ((hF.map_eq _ _).trans (congrArg (V.app (op ⦋1⦌)) ?_))
  exact ComposableArrows.ext₁ rfl rfl (Under.UnderMorphism.ext (congrArg Under.Hom.right
    ((Category.id_comp _).trans (Category.comp_id g)).symm))

/-- **An edge over the fold is linear in the first module.**  Let `z` be an element of the pair with
a scalar.  If the edge carries the pair to `m` and the pair with the product of the scalar and its
first member to `m'`, then the scalar carries `m` to `m'`. -/
theorem carries_of_fold [Quasicategory C]
    {Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    {f : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.of.{u} 2))))) Y.1}
    (h : CommutativeModuleSimplex.chain f.edge.1 = SSet.yonedaEquiv.symm foldChain.{u})
    {z m₀ m₁ a m m' a' : C _⦋1⦌}
    (h₀ : IsComposite z (V.app (op ⦋1⦌) (ComposableArrows.mk₁ TwoPointed.tripleToPair)) m₀)
    (h₁ : IsComposite z (V.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (TwoPointed.toUnder.map (TwoPointed.absorb 0)))) m₁)
    (h₂ : IsComposite z (V.app (op ⦋1⦌) (ComposableArrows.mk₁ TwoPointed.tripleToScalar)) a)
    (hm : IsComposite m₀ ((CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌)
      (ComposableArrows.mk₁ foldPair)) m)
    (hm' : IsComposite m₁ ((CommutativeModuleSimplex.toNerve f.edge.1 h).app (op ⦋1⦌)
      (ComposableArrows.mk₁ foldPair)) m')
    (ha : IsComposite a ((algebraSection q A).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)))) a') :
    Carries Y a' m m' := by
  let G := CommutativeModuleSimplex.toNerve f.edge.1 h
  have comp : ∀ {a b c : SemiInertOver foldChain.{u}} (k : a ⟶ b) (l : b ⟶ c),
      IsComposite (G.app (op ⦋1⦌) (ComposableArrows.mk₁ k))
        (G.app (op ⦋1⦌) (ComposableArrows.mk₁ l))
          (G.app (op ⦋1⦌) (ComposableArrows.mk₁ (k ≫ l))) := fun k l =>
    IsComposite.map (isComposite_mk₁_iff.2 ⟨k, rfl, rfl⟩) G
  have heq : ∀ {b c : SemiInertOver foldChain.{u}} {k l : b ⟶ c},
      k.hom.right = l.hom.right → k = l := fun e =>
    ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) e)
  have hs : FinPtd.IsSemiInert (TwoPointed.toUnder.obj TwoPointed.triple.{u}).hom := fun _ _ h _ =>
    Fin.castSucc_injective _ (Option.some.inj h)
  let l : atPair (TwoPointed.toUnder.obj TwoPointed.triple.{u}) hs ⟶ atPoint twoPoints.{u} :=
    foldHom hs (show FinPtd.of.{u} 3 ⟶ FinPtd.of 2 from
      ![some (0 : Fin 2), some (0 : Fin 2), some (1 : Fin 2)])
      (funext fun (i : Fin 2) => by fin_cases i <;> rfl)
  have e₀ : pairHom TwoPointed.tripleToPair hs _ ≫ foldPair = l ≫ pointHom toModule :=
    heq (funext fun (i : Fin 3) => by fin_cases i <;> rfl)
  have hk₀ := toNerve_pairHom hF h TwoPointed.tripleToPair hs (FinPtd.isSemiInert_id _)
  obtain ⟨w, hw⟩ := IsComposite.exists_of_eq z (G.app (op ⦋1⦌) (ComposableArrows.mk₁ l))
    (h₀.middle_eq.trans ((congrArg _ hk₀.symm).trans ((comp _ foldPair).source_eq.trans
      ((congrArg (fun k => C.δ 1 (G.app (op ⦋1⦌) (ComposableArrows.mk₁ k))) e₀).trans
        (comp l _).source_eq.symm))))
  have key : ∀ {b c : SemiInertOver foldChain.{u}} {k : _ ⟶ b} {v : b ⟶ c} {v' : _ ⟶ c}
      (_ : k ≫ v = l ≫ v') {c₀ c₁ : C _⦋1⦌},
      IsComposite z (G.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) c₀ →
        IsComposite c₀ (G.app (op ⦋1⦌) (ComposableArrows.mk₁ v)) c₁ →
          IsComposite w (G.app (op ⦋1⦌) (ComposableArrows.mk₁ v')) c₁ := fun e _ _ hc hc' =>
    hw.assoc_left (comp _ _) (e ▸ hc.assoc_right (comp _ _) hc')
  refine ⟨w, toNerve_pointHom h toModule ▸ key e₀ (hk₀.symm ▸ h₀) hm, ?_, ?_⟩
  · have hn : FinPtd.IsNull (fun _ => none : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) := fun _ => rfl
    let v : atPair (Under.mk fun _ => none) hn.isSemiInert ⟶ atPoint (Under.mk fun _ => none) :=
      foldHom _ (𝟙 (FinPtd.of.{u} 1)) rfl
    exact toNerve_pointHom h toScalar ▸
      key (k := pairHom TwoPointed.tripleToScalar hs hn.isSemiInert) (v := v)
        (heq (funext fun (i : Fin 3) => by fin_cases i <;> rfl))
        ((toNerve_pairHom hF h TwoPointed.tripleToScalar hs hn.isSemiInert).symm ▸ h₂)
        ((toNerve_app_of_isNull h v hn fun _ => rfl).symm ▸ ha)
  · exact toNerve_pointHom h multiply ▸
      key (k := pairHom (TwoPointed.toUnder.map (TwoPointed.absorb 0)) hs _)
        (heq (funext fun (i : Fin 3) => by fin_cases i <;> rfl))
        ((toNerve_pairHom hF h (TwoPointed.toUnder.map (TwoPointed.absorb 0)) hs _).symm ▸ h₁) hm'

end

end PairLinear

end InfinityCat
