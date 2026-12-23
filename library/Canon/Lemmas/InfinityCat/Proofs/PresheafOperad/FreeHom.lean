import Canon.Lemmas.InfinityCat.CatInftyTimes.Operations
import Canon.Lemmas.InfinityCat.Multilinear.Free
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.HomotopyCoCartesian

/-!
# Free morphisms of families

A morphism from a family of infinity-categories to a family of presentable ones is free when each of
its operations is a free cocompletion.  Composition with it is then, up to homotopy, a bijection
from the multilinear morphisms out of its target to all morphisms out of its source.

## Main definition and result

* `InfinityCat.PresentableFamily.IsFreeHom e`
* `InfinityCat.PresentableFamily.IsFreeHom.exists_extension`
-/

universe w u x

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite
open SSet hiding fullSubcomplex core coreMap kanComplex_core

noncomputable section

namespace InfinityCat

namespace CatFamily

variable {X Y : CatFamily.{u}}

/-- A map to the mapping object over a map of pointed finite sets factors through the product of
the spaces of operations. -/
theorem exists_lift_operationSpace {K : SSet.{u}} (α : Fin X.card → Option (Fin Y.card))
    (a : K ⟶ sHom X Y) (ha : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), (a.app d k).1 = α) :
    ∃ a', a' ≫ operationSpaceIncl α = a := by
  have key : ∀ (d : SimplexCategoryᵒᵖ) (x : (mapObj X Y).obj d), x.1 = α →
      ∃ s, (operationSpaceIncl α).app d s = x := by
    rintro d ⟨β, s⟩ (rfl : β = α)
    exact ⟨s, rfl⟩
  choose s hs using fun d (k : K.obj d) => key d (a.app d k) (ha d k)
  refine ⟨{ app := fun d => ↾fun k => s d k, naturality := fun d d' g => ?_ }, ?_⟩
  · ext k
    refine operationSpaceIncl_app_injective α d' ?_
    exact (hs d' (K.map g k)).trans ((NatTrans.naturality_apply a g k).trans
      ((congrArg ((sHom X Y).map g) (hs d k)).symm.trans
        (NatTrans.naturality_apply (operationSpaceIncl α) g (s d k)).symm))
  · ext d k
    exact hs d k

/-- The map of inputs by which a morphism composes with operations out of its target. -/
abbrev substitution (e : X ⟶ Y) {n : ℕ} (β : Fin Y.card → Option (Fin n)) (k : Fin n) :
    X.inputs (compIndex (index e) β) k ⟶ Y.inputs β k :=
  piSSetLift fun p : {j // β j = some k} => restrictInputs X (index e) β k p ≫ operation e p.1

end CatFamily

namespace PresentableFamily

open CatFamily

variable {X : CatFamily.{u}} {Y : PresentableFamily.{w, u}}

/-- Every operation of `e` is a free cocompletion. -/
def IsFreeHom (e : X ⟶ toCatFamily Y) : Prop :=
  ∀ j, Supplements.IsFreeCocompletion.{w} (operation e j)

/-- Substitution of free cocompletions is free. -/
theorem IsFreeHom.isFreeMultilinear_substitution {e : X ⟶ toCatFamily Y}
    (he : IsFreeHom.{w} e) {n : ℕ} (β : Fin (toCatFamily Y).card → Option (Fin n)) (k : Fin n) :
    IsFreeMultilinear.{w} (X := fun i : {j // β j = some k} => (toCatFamily Y).member i.1)
      (CatFamily.substitution e β k) := by
  let r : X.inputs (compIndex (index e) β) k ⟶
      piSSet fun p : {j // β j = some k} => X.inputs (index e) p.1 :=
    piSSetLift fun p => restrictInputs X (index e) β k p
  have : IsIso r := ⟨X.scatter (index e) β k, rfl, by
    ext d y
    refine funext fun ⟨j, hj⟩ => funext fun ⟨i, hi⟩ => ?_
    have key : ∀ (j' : Fin (toCatFamily Y).card) (hb : β j' = some k) (hi' : index e i = some j'),
        y ⟨j', hb⟩ ⟨i, hi'⟩ = y ⟨j, hj⟩ ⟨i, hi⟩ := by
      intro j' hb hi'
      obtain rfl : j' = j := Option.some.inj (hi'.symm.trans hi)
      rfl
    exact key _ _ _⟩
  refine fun E _ hE => isEquivalence_restrictionOn_comp (isFreeMultilinear_pi
    (A := fun p : {j // β j = some k} => X.inputs (index e) p.1)
    (fun p : {j // β j = some k} => operation e p.1) (fun p => he p.1) E hE) r


/-- **A free morphism is homotopy coCartesian for presentable targets.** -/
theorem IsFreeHom.exists_extension {e : X ⟶ toCatFamily Y} (he : IsFreeHom.{w} e)
    (Z : PresentableFamily.{w, u})
    (β : Fin (toCatFamily Y).card → Option (Fin (toCatFamily Z).card)) {K : SSet.{u}}
    (S : K.Subcomplex) (a : (S : SSet.{u}) ⟶ (subcategory.{w, u}.hom Y Z : SSet.{u}))
    (b₀ : K ⟶ sHom X (toCatFamily Z)) (bS : (S : SSet.{u}) ⊗ Δ[1] ⟶ sHom X (toCatFamily Z))
    (ha : ∀ d s, (a.app d s).1.1 = β) (hb₀ : ∀ d k, (b₀.app d k).1 = compIndex (index e) β)
    (hbS : ∀ d s, (bS.app d s).1 = compIndex (index e) β) (h0 : ι₀ ≫ bS = S.ι ≫ b₀)
    (h1 : ∀ d s, (ι₁ ≫ bS).app d s =
      CoherentNerve.sComp (CoherentNerve.constSimplex e d) (a.app d s).1) :
    ∃ (y : K ⟶ (subcategory.{w, u}.hom Y Z : SSet.{u})) (b : K ⊗ Δ[1] ⟶ sHom X (toCatFamily Z)),
      (∀ d k, (y.app d k).1.1 = β) ∧ S.ι ≫ y = a ∧ ι₀ ≫ b = b₀ ∧ S.ι ▷ Δ[1] ≫ b = bS ∧
        ∀ d k, (ι₁ ≫ b).app d k =
          CoherentNerve.sComp (CoherentNerve.constSimplex e d) (y.app d k).1 := by
  let γ : Fin X.card → Option (Fin (toCatFamily Z).card) := compIndex (index e) β
  let R (k : Fin (toCatFamily Z).card) : (operations (X := Y) (Y := Z) β k : SSet.{u}) ⟶
      sHom (X.inputs γ k) ((toCatFamily Z).member k) :=
    restrictionOn (CatFamily.substitution e β k) _
  have hR (k) : IsEquivalence (R k) := he.isFreeMultilinear_substitution β k
    ((toCatFamily Z).member k) fun _ hL => (Z.2 k).isPresentable.hasColimitsOfShape hL
  choose ψ H L hH₀ hH₁ hL₀ hL₁ using fun k => (hR k).exists_homotopy_inverse_coreMap
  have : ∀ k, KanComplex (core (operations (X := Y) (Y := Z) β k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core _
  have : ∀ k, KanComplex (core (sHom (X.inputs γ k) ((toCatFamily Z).member k)) : SSet.{u}) :=
    fun k => kanComplex_core_of_innerHorns _
  have : KanComplex (overSpace (X := Y) (Y := Z) β) := kanComplex_piSSet _
  have : KanComplex (operationSpace X (toCatFamily Z) γ) := kanComplex_piSSet _
  let φ : overSpace (X := Y) (Y := Z) β ⟶ operationSpace X (toCatFamily Z) γ :=
    piSSetLift fun k => piSSetProj k ≫ coreMap (R k)
  have hφ : ∀ (d : SimplexCategoryᵒᵖ) (s : (overSpace (X := Y) (Y := Z) β).obj d),
      (operationSpaceIncl γ).app d (φ.app d s) = CoherentNerve.sComp
        (CoherentNerve.constSimplex e d) ((overSpaceIncl (X := Y) (Y := Z) β).app d s).1 := by
    intro d s
    refine CatFamily.mapObj_ext rfl fun j c f x => ?_
    refine (CatFamily.evalSimplex_pre (CatFamily.substitution e β j) (s j).1.1 c f x).trans ?_
    exact congrArg (CatFamily.evalSimplex (s j).1.1 c f) (funext fun p =>
      operation_app e p.1 ((d.unop.const ⦋0⦌ 0).op ≫ f) _)
  obtain ⟨a', rfl⟩ := exists_lift_overSpace (X := Y) (Y := Z) β a fun d s _ => ha d s
  obtain ⟨b₀', rfl⟩ := exists_lift_operationSpace γ b₀ hb₀
  obtain ⟨bS', rfl⟩ := exists_lift_operationSpace γ bS hbS
  have : ∀ d, Mono ((operationSpaceIncl (X := X) (Y := toCatFamily Z) γ).app d) := fun d =>
    (mono_iff_injective _).2 (operationSpaceIncl_app_injective γ d)
  have : Mono (operationSpaceIncl (X := X) (Y := toCatFamily Z) γ) := NatTrans.mono_of_mono_app _
  have h0' : ι₀ ≫ bS' = S.ι ≫ b₀' := by
    rw [← cancel_mono (operationSpaceIncl γ), Category.assoc, h0, Category.assoc]
  have h1' : ι₁ ≫ bS' = a' ≫ φ := by
    rw [← cancel_mono (operationSpaceIncl γ), Category.assoc, Category.assoc]
    ext d s
    exact (h1 d s).trans (hφ d (a'.app d s)).symm
  obtain ⟨y, b, hy, hb₀', hbS', hb₁'⟩ := exists_extension_of_homotopyEquiv φ
    (piSSetLift fun k => piSSetProj k ≫ ψ k)
    (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ H k)
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₀ k))
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₁ k))
    (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ L k)
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₀ k))
    (piSSet_hom_ext fun k => by
      ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₁ k))
    S a' b₀' bS' h0' h1'
  refine ⟨y ≫ overSpaceIncl (X := Y) (Y := Z) β, b ≫ operationSpaceIncl γ, fun d k => rfl,
    ?_, ?_, ?_, fun d k => ?_⟩
  · rw [reassoc_of% hy]
  · rw [reassoc_of% hb₀']
  · rw [reassoc_of% hbS']
  · exact (congrArg (fun g => (operationSpaceIncl γ).app d (g.app d k)) hb₁').trans
      (hφ d (y.app d k))

end PresentableFamily

end InfinityCat
