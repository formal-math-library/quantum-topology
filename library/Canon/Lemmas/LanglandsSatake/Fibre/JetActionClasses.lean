import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction

/-!
# Maps between inverse images, pulled back

A map `a^* M → p^* M` pulls back along `g` to one between the inverse images along the composites,
functorially and compatibly with composites of maps.  Classes moved along a map and followed by a
map of modules are moved by the composite.

## Main definitions

* `LanglandsSatake.PullbackSystem.pulledHom`: a map of two inverse images, pulled back.

## Main results

* `LanglandsSatake.PullbackSystem.pulledHom_pulledHom`
* `LanglandsSatake.PullbackSystem.gradedPost_actClasses`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

namespace PullbackSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] (Φ : PullbackSystem M)
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]

variable {Z Z₂ R X : V} {a p : Z ⟶ X} {A B : Z₂ ⟶ X} {K K' : M X}

/-- A map between two inverse images of modules, pulled back along `g`. -/
def pulledHom (g : Z₂ ⟶ Z) (hA : g ≫ a = A) (hB : g ≫ p = B)
    (i : (Φ.pull a).obj K ⟶ (Φ.pull p).obj K') : (Φ.pull A).obj K ⟶ (Φ.pull B).obj K' :=
  (Φ.compMap g a A hA).app K ≫ (Φ.pull g).map i ≫ inv ((Φ.compMap g p B hB).app K')

include hc

variable {g : Z₂ ⟶ Z} {hA : g ≫ a = A} {hB : g ≫ p = B}

/-- An inverse image of a map pulls back to its inverse image. -/
theorem pulledHom_map {hA' : g ≫ p = B} (f : K ⟶ K') :
    Φ.pulledHom g hA' hA' ((Φ.pull p).map f) = (Φ.pull B).map f := by
  rw [pulledHom, ← Category.assoc, IsIso.comp_inv_eq]
  exact ((Φ.compMap g p B hA').naturality f).symm

/-- Pulling back a composite. -/
theorem pulledHom_comp {q : Z ⟶ X} {C : Z₂ ⟶ X} (hC : g ≫ q = C) {K'' : M X}
    (i : (Φ.pull a).obj K ⟶ (Φ.pull p).obj K') (j : (Φ.pull p).obj K' ⟶ (Φ.pull q).obj K'') :
    Φ.pulledHom g hA hC (i ≫ j) = Φ.pulledHom g hA hB i ≫ Φ.pulledHom g hB hC j := by
  simp [pulledHom]

/-- Pulling back twice is pulling back along the composite. -/
theorem pulledHom_pulledHom {A' B' : R ⟶ X} (r : R ⟶ Z₂) (rg : R ⟶ Z) (e : r ≫ g = rg)
    (hA' : r ≫ A = A') (hB' : r ≫ B = B') (i : (Φ.pull a).obj K ⟶ (Φ.pull p).obj K') :
    Φ.pulledHom r hA' hB' (Φ.pulledHom g hA hB i) =
      Φ.pulledHom rg (by rw [← e, Category.assoc, hA, hA']) (by rw [← e, Category.assoc, hB, hB'])
        i := by
  have ha := Φ.compMap_assoc r g a e hA (by rw [← e, Category.assoc, hA, hA']) hA' K
  have hp := Φ.compMap_assoc r g p e hB (by rw [← e, Category.assoc, hB, hB']) hB' K'
  have hn := (Φ.compMap r g rg e).naturality i
  simp only [Functor.comp_map] at hn
  simp only [pulledHom, Functor.map_comp, Functor.map_inv, Category.assoc]
  rw [← reassoc_of% ha, ← reassoc_of% hn]
  refine congrArg (_ ≫ _ ≫ ·) ?_
  rw [← cancel_epi ((Φ.compMap rg p B' (by rw [← e, Category.assoc, hB, hB'])).app K'),
    reassoc_of% hp]
  simp

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {pt : V} {O : M pt}
  {t₂ : Z₂ ⟶ pt}

omit hc [∀ P, EnoughInjectives (M P)] in
/-- Following moved classes by a map. -/
theorem gradedPost_actClasses {W : V} {μ : Z₂ ⟶ W} {u : W ⟶ pt} (h : μ ≫ u = t₂) {L : M W}
    {N N' : M Z₂} (c : ∀ n, Ext.{w} ((Φ.pull μ).obj L) N n) (f : N ⟶ N')
    (y : ∀ n, Ext.{w} ((Φ.pull u).obj O) L n) :
    gradedPost (Φ.actClasses O μ u t₂ h c y) f =
      Φ.actClasses O μ u t₂ h (gradedPost c f) y := by
  change gradedPost (gradedComp _ c) f = gradedComp _ (gradedPost c f)
  rw [← gradedComp_gradedOf, gradedComp_assoc, gradedComp_gradedOf]

end PullbackSystem

end LanglandsSatake

end
