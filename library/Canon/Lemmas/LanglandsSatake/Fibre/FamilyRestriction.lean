import Canon.Lemmas.LanglandsSatake.Fibre.FibreProduct

/-!
# Restriction of classes moved along a family

Let a family of classes `Ψ` move the classes of a module `L` of the parameters to those of a module
`K` over them, and `ψ` those of a module `N` of a fibre to those of the fibre of `K`.  When one
class `g` from `L` to the fibre followed by `ψ` is `Ψ` followed by the class of the fibre of `K`,
in all degrees together, restrictions commute with moving classes: the restriction of the moved
class is the moved restriction along `g`.  So classes of the family moved restrict into the moved
classes of each fibre.

## Main results

* `LanglandsSatake.fibreRestrict_gradedMap_comp`: restriction of moved classes.
* `LanglandsSatake.fibreRestrict_gradedPre`: change of the source of the classes.
-/

universe w t v v₀ v' v₀' u u₀ u' u₀'

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

variable (k : Type t) [Field k] {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀]
  [HasExt.{w} C₀] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasExt.{w} C]
  {D₀ : Type u₀'} [Category.{v₀'} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]

section Moved

variable (i : C₀ ⥤ C) [i.Additive] [i.Linear k] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] [EnoughInjectives C₀]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C₀ ⥤ D₀) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : i ⋙ F ⟶ G ⋙ j) {O L : C} {O₀ N : C₀} {K : D} {K₀ : D₀} {c : ℕ}
  {γ : Ext.{w} O (i.obj O₀) c}
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := N) (m := n) rfl))
  {γ' : Ext.{w} (F.obj O) (j.obj (G.obj O₀)) c}
  (hγ' : ∀ n, Function.Bijective (gysinClass j γ' (N := K₀) (m := n) rfl))
  (hγeq : γ' = (γ.mapExactFunctor F).comp (Ext.mk₀ (θ.app O₀)) (add_zero c))
  (Ψ : ∀ n, Ext.{w} (F.obj L) K n) (ψ : ∀ n, Ext.{w} (G.obj N) K₀ n)
  (e : Ext.{w} K (j.obj K₀) c) (g : Ext.{w} L (i.obj N) c)
  (hg : ∀ n, (Ψ n).comp e (add_comm n c) =
    ((g.mapExactFunctor F).comp (Ext.mk₀ (θ.app N)) (add_zero c)).comp
      ((ψ n).mapExactFunctor j) rfl)

include hγeq hg in
/-- **Restriction of moved classes.** The restriction of a class moved along `Ψ` is the restriction
along `g` moved along `ψ`. -/
theorem fibreRestrict_gradedMap_comp (x : ∀ n, Ext.{w} O L n) :
    fibreRestrict k j hγ' e (gradedComp (gradedMap F x) Ψ) =
      gradedComp (gradedMap G (fibreRestrict k i hγ g x)) ψ := by
  refine injective_gradedGysin k j hγ' ?_
  have h₁ : gradedComp Ψ (gradedSingle e) =
      gradedComp (gradedPost (gradedMap F (gradedSingle g)) (θ.app N)) (gradedMap j ψ) := by
    rw [gradedMap_gradedSingle]
    have hs : gradedPost (gradedSingle (g.mapExactFunctor F)) (θ.app N) =
        gradedSingle ((g.mapExactFunctor F).comp (Ext.mk₀ (θ.app N)) (add_zero c)) := by
      funext n
      by_cases h : c = n
      · subst h
        simp [gradedPost, gradedSingle_self]
      · simp [gradedPost, gradedSingle, h]
    rw [hs]
    funext m
    rcases Nat.lt_or_ge m c with hm | hm
    · rw [gradedComp_gradedSingle_eq_zero _ _ hm, gradedSingle_gradedComp_eq_zero _ _ hm]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [gradedSingle_gradedComp]
      refine Eq.trans ?_ (hg n)
      suffices ∀ (l : ℕ) (hl : n + c = l),
          gradedComp Ψ (gradedSingle e) l = (Ψ n).comp e hl from this _ (add_comm n c)
      rintro _ rfl
      exact gradedComp_gradedSingle Ψ e n
  have h₂ : gradedPost (gradedMap F (gradedSingle γ)) (θ.app O₀) = gradedSingle γ' := by
    rw [gradedMap_gradedSingle, hγeq]
    funext n
    by_cases h : c = n
    · subst h
      simp [gradedPost, gradedSingle_self]
    · simp [gradedPost, gradedSingle, h]
  rw [gradedGysin_fibreRestrict, gradedComp_assoc, h₁, ← gradedComp_assoc,
    gradedComp_gradedPost, ← gradedMap_gradedComp, ← gradedGysin_fibreRestrict k i hγ g x,
    gradedGysin_apply, gradedGysin_apply, gradedMap_gradedComp, ← gradedComp_gradedPost,
    gradedMap_square i F G j θ, ← gradedPost_gradedComp, h₂, gradedComp_assoc,
    gradedMap_gradedComp]

end Moved

variable {O O' : D} {O₀ O₀' : D₀} {c : ℕ} {γ : Ext.{w} O (j.obj O₀) c}
  {K : D} {K₀ : D₀}
  (hγ : ∀ n, Function.Bijective (gysinClass j γ (N := K₀) (m := n) rfl))
  {γ' : Ext.{w} O' (j.obj O₀') c}
  (hγ' : ∀ n, Function.Bijective (gysinClass j γ' (N := K₀) (m := n) rfl))
  (u : O' ⟶ O) (v : O₀' ⟶ O₀)
  (huv : γ'.comp (Ext.mk₀ (j.map v)) (add_zero c) = (Ext.mk₀ u).comp γ (zero_add c))
  (e : Ext.{w} K (j.obj K₀) c)

include huv in
/-- **Change of the source**: restriction commutes with maps into the sources which carry one class
of the fibre to the other. -/
theorem fibreRestrict_gradedPre (x : ∀ n, Ext.{w} O K n) :
    fibreRestrict k j hγ' e (gradedPre u x) = gradedPre v (fibreRestrict k j hγ e x) := by
  refine injective_gradedGysin k j hγ' ?_
  rw [gradedGysin_fibreRestrict, gradedPre_gradedComp, ← gradedGysin_fibreRestrict k j hγ e x,
    gradedGysin_apply, gradedGysin_apply, ← gradedPre_gradedComp, gradedMap_gradedPre,
    ← gradedPost_gradedComp]
  refine congrArg (fun z => gradedComp z _) (funext fun n => ?_)
  by_cases h : c = n
  · subst h
    simp [gradedPre, gradedPost, gradedSingle_self, huv]
  · simp [gradedPre, gradedPost, gradedSingle, h]

end LanglandsSatake

end
