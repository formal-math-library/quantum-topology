import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRestriction

/-!
# The restriction along the class of moved classes is bijective

When classes moved along a family restrict injectively and moving is injective, the restriction of
the classes of the parameters along the class `g` that carries the restrictions is injective.  It is
then bijective as soon as some class of the fibre restricts bijectively and the classes of the
fibre have finite dimension.

## Main results

* `LanglandsSatake.injective_fibreRestrict_of_moved`
* `LanglandsSatake.bijective_fibreRestrict_of_injective`
-/

universe w t v v₀ v' v₀' u u₀ u' u₀'

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

variable (k : Type t) [Field k] {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀]
  [HasExt.{w} C₀] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
  (i : C₀ ⥤ C) [i.Additive] [i.Linear k] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  {O L : C} {O₀ N : C₀} {c : ℕ} {γ : Ext.{w} O (i.obj O₀) c}
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := N) (m := n) rfl))

section Moved

variable {D₀ : Type u₀'} [Category.{v₀'} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [EnoughInjectives C₀]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C₀ ⥤ D₀) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : i ⋙ F ⟶ G ⋙ j) {K : D} {K₀ : D₀}
  (hγ' : ∀ n, Function.Bijective (gysinClass j
    ((γ.mapExactFunctor F).comp (Ext.mk₀ (θ.app O₀)) (add_zero c)) (N := K₀) (m := n) rfl))
  (Ψ : ∀ n, Ext.{w} (F.obj L) K n) (ψ : ∀ n, Ext.{w} (G.obj N) K₀ n)
  (e : Ext.{w} K (j.obj K₀) c) (g : Ext.{w} L (i.obj N) c)
  (hg : ∀ n, (Ψ n).comp e (add_comm n c) =
    ((g.mapExactFunctor F).comp (Ext.mk₀ (θ.app N)) (add_zero c)).comp
      ((ψ n).mapExactFunctor j) rfl)
  (he : ∀ n, Function.Injective fun x : Ext.{w} (F.obj O) K n => x.comp e (add_comm n c))

include hγ' hg he in
/-- **Injective restriction** along the class that carries moved classes to moved classes. -/
theorem injective_fibreRestrict_of_moved
    (hΨ : Function.Injective fun x : ∀ n, Ext.{w} O L n => gradedComp (gradedMap F x) Ψ) :
    Function.Injective (fibreRestrict k i hγ g) := fun x y hxy =>
  hΨ (injective_fibreRestrict k j hγ' e he (by
    rw [fibreRestrict_gradedMap_comp k j i F G θ hγ hγ' rfl Ψ ψ e g hg x,
      fibreRestrict_gradedMap_comp k j i F G θ hγ hγ' rfl Ψ ψ e g hg y, hxy]))

end Moved

/-- **An injective restriction is bijective** when some class restricts bijectively to classes of
finite dimension. -/
theorem bijective_fibreRestrict_of_injective [FiniteDimensional k (∀ n, Ext.{w} O₀ N n)]
    (g e : Ext.{w} L (i.obj N) c)
    (he : ∀ n, Function.Bijective fun x : Ext.{w} O L n => x.comp e (add_comm n c))
    (hg : Function.Injective (fibreRestrict k i hγ g)) :
    Function.Bijective (fibreRestrict k i hγ g) := by
  let E := LinearEquiv.ofBijective (fibreRestrict k i hγ e)
    ⟨injective_fibreRestrict k i hγ e fun n => (he n).1,
      surjective_fibreRestrict k i hγ e fun n => (he n).2⟩
  have h : Function.Surjective (fibreRestrict k i hγ g ∘ₗ E.symm.toLinearMap) :=
    LinearMap.injective_iff_surjective.1 (hg.comp E.symm.injective)
  exact ⟨hg, Function.Surjective.of_comp h⟩

end LanglandsSatake

end
