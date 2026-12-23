/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LimitsAlong.CommaEvaluation
import Canon.Lemmas.InfinityCat.LimitsAlong.Segal

/-!
# The Segal condition for right Kan extensions

Let `G : K ⥤ S` be a functor and `P` a coCartesian fibration over the nerve of `K`.  The limits of
`P` over the arrows from the objects of `S` to the values of `G` form a coCartesian fibration over
the nerve of `S`.  Arrows `s ⟶ G (k i)` split its fibre over `s` if coCartesian sections of `P` over
all arrows out of `s` are given by their values at these arrows, and those over all arrows out of
`G (k i)` by their value at the identity.

## Main results

* `InfinityCat.commaSource.splitsFibreOver`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat.commaSource

variable {S K : Type u} [SmallCategory S] [SmallCategory K] {G : K ⥤ S} {X : SSet.{u}}
  {P : X ⟶ nerve K}

/-- An arrow out of `s` as a point of the fibre over `s`. -/
def point {s : S} {k : K} (f : s ⟶ G.obj k) :
    (fibre (commaSource G) (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌ :=
  (fibreIso G s).hom.app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk f))

/-- An arrow to a value of `G` maps to the identity of this value. -/
def toId {s : S} {k : K} (f : s ⟶ G.obj k) :
    Edge ((fibre (commaSource G) (nerveEquiv.symm s)).ι.app _ (point f))
      ((fibre (commaSource G) (nerveEquiv.symm (G.obj k))).ι.app _ (point (𝟙 (G.obj k)))) :=
  nerve.edgeMk (x := (arrowsFrom G s).obj (StructuredArrow.mk f))
    (y := (arrowsFrom G (G.obj k)).obj (StructuredArrow.mk (𝟙 (G.obj k))))
    { left := f, right := 𝟙 k, w := congrArg (f ≫ ·) (G.map_id k).symm }

variable (hP : IsCoCartesianFibration P)

include hP

/-- Transport along the map from an arrow to the identity is an equivalence. -/
theorem exists_isAssociatedFunctor_toId {s : S} {k : K} (f : s ⟶ G.obj k) :
    ∃ H, IsAssociatedFunctor (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G))) (toId f) H ∧
      IsEquivalence H := by
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 S) G))
  have e : (toId f).map (nerveMap (Comma.snd (𝟭 S) G)) = nerve.edgeMk (𝟙 k) :=
    Edge.ext (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (𝟙 k)) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨F, hF, hE⟩ : ∃ F, IsAssociatedFunctor P
      ((toId f).map (nerveMap (Comma.snd (𝟭 S) G))) F ∧ IsEquivalence F := by
    have := hP.1
    have := quasicategory_fibre P (nerveEquiv.symm k)
    rw [e, nerve.edgeMk_id]
    exact ⟨_, isAssociatedFunctor_id hP (nerveEquiv.symm k), isEquivalence_of_isIso
      (𝟙 (fibre P (nerveEquiv.symm k) : SSet.{u}))⟩
  exact ⟨_, hF.of_isPullback sq (toId f), hE.iso_comp_iso (fibreIsoOfIsPullback sq _)
    (fibreIsoOfIsPullback sq _).symm⟩

/-- The limits over the arrows out of `s` are products of values if coCartesian sections descend to
finitely many arrows. -/
theorem isEquivalence_lift_valueAt {I : Type} {s : S} {k : I → K} (f : ∀ i, s ⟶ G.obj (k i))
    (h : MarkedPair.Descends P (nerveMap (StructuredArrow.proj s G))
      (nerveMap (Discrete.functor fun i : ULift.{u} I => StructuredArrow.mk (f i.down)))) :
    IsEquivalence (Pi.lift fun i => limitsAlong.valueAt
      (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G))) (point (f i))) := by
  let v {s : S} (a : (fibre (commaSource G) (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌) :=
    limitsAlong.valueAt (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G))) a
  have key (b : I → _) (hb : b = fun i => point (f i))
      (h : IsEquivalence (Pi.lift fun i => v (b i))) :
      IsEquivalence (Pi.lift fun i => v (point (f i))) := by
    subst hb
    exact h
  refine key _ (funext fun i => ?_) (limitsAlong.isEquivalence_lift_valueAt
    (hP.of_isPullback (IsPullback.of_hasPullback P _)) (descends_fibre hP h))
  exact congrArg ((fibreIso G s).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **The Segal condition for a right Kan extension**: arrows `s ⟶ G (k i)` split the fibre over `s`
of the limits if coCartesian sections descend to these arrows and to the identities of `G (k i)`. -/
theorem splitsFibreOver {I : Type} [Fintype I] {s : S} {k : I → K} (f : ∀ i, s ⟶ G.obj (k i))
    (hs : MarkedPair.Descends P (nerveMap (StructuredArrow.proj s G))
      (nerveMap (Discrete.functor fun i : ULift.{u} I => StructuredArrow.mk (f i.down))))
    (hs' : ∀ i, MarkedPair.Descends P (nerveMap (StructuredArrow.proj (G.obj (k i)) G))
      (SSet.const (nerveEquiv.symm (StructuredArrow.mk (𝟙 (G.obj (k i))))) : Δ[0] ⟶ _)) :
    SplitsFibreOver (limitsAlong.proj (commaSource G)
      (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G)))) fun i => nerve.edgeMk (f i) :=
  limitsAlong.splitsFibreOver_proj (isCartesianFibration G)
    (hP.of_isPullback (IsPullback.of_hasPullback P _)) (fun i => toId (f i))
    (fun _ => ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (fun i => exists_isAssociatedFunctor_toId hP (f i)) (isEquivalence_lift_valueAt hP f hs)
    fun i => isEquivalence_valueAt_identity hP (hs' i) rfl (ComposableArrows.ext₀ rfl)

end InfinityCat.commaSource
