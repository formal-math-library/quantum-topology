/-
Isomorphisms with inverse images and isomorphic complexes.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedShift
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedCone

/-!
# Replacing the complexes of a gluing by isomorphic ones

A complex of sheaves is glued from the members of a family of complexes if and only if it is glued
from isomorphic ones.

## Main results

* `FurtherTheory.LagrangianFloer.InverseImageIso.isCompatible_iff`
* `FurtherTheory.LagrangianFloer.isCompatible_twisted_iff`
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section InverseImage

variable {k : Type} [Ring k] {X S S' : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X}
  {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {V W : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' W' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}

namespace InverseImageIso

/-- Composition with an isomorphism of the derived category. -/
def trans (θ : InverseImageIso k x K V) (a : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj W) :
    InverseImageIso k x K W :=
  Iso.trans θ a

theorem trans_trans (θ : InverseImageIso k x K V)
    {Z : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
    (a : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj W)
    (b : DerivedCategory.Q.obj W ≅ DerivedCategory.Q.obj Z) :
    (θ.trans a).trans b = θ.trans (a ≪≫ b) :=
  Iso.trans_assoc _ a b

theorem trans_symm_trans (θ : InverseImageIso k x K W)
    (a : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj W) : (θ.trans a.symm).trans a = θ := by
  rw [trans_trans, Iso.symm_self_id]
  exact Iso.trans_refl _

/-- Compatibility does not change under isomorphisms of the complexes. -/
theorem isCompatible_iff (θ : InverseImageIso k x K V) (θ' : InverseImageIso k x' K V')
    (c : S' ⟶ S) (hc : c ≫ x = x') {p : inverseImage k c V ⟶ V'}
    (a : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj W)
    (a' : DerivedCategory.Q.obj V' ≅ DerivedCategory.Q.obj W') {q : inverseImage k c W ⟶ W'}
    (h : DerivedCategory.Q.map p ≫ a'.hom =
      derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) a.hom ≫ DerivedCategory.Q.map q) :
    θ.IsCompatible θ' c hc p ↔ (θ.trans a).IsCompatible (θ'.trans a') c hc q := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) c
  have e : (derivedMap F (Iso.hom θ) ≫ DerivedCategory.Q.map p) ≫ a'.hom =
      derivedMap F (Iso.hom θ ≫ a.hom) ≫ DerivedCategory.Q.map q :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (derivedMap_comp F (Iso.hom θ) a.hom).symm)))
  exact isCompatible_iff_derivedMap.trans (((cancel_mono a'.hom).symm.trans
    (Eq.congr (Category.assoc _ _ _) e)).trans (isCompatible_iff_derivedMap (θ := θ.trans a)
      (θ' := θ'.trans a') (c := c) (hc := hc) (p := q)).symm)

/-- Compatibility for shifted complexes does not change under isomorphisms of the complexes. -/
theorem isCompatible_shift_iff (a : ℤ) (θ : InverseImageIso k x K (V⟦a⟧))
    (θ' : InverseImageIso k x' K (V'⟦a⟧)) (c : S' ⟶ S) (hc : c ≫ x = x')
    {p : inverseImage k c V ⟶ V'} {q : inverseImage k c W ⟶ W'}
    (α : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj W)
    (α' : DerivedCategory.Q.obj V' ≅ DerivedCategory.Q.obj W')
    (h : derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) α.hom ≫ DerivedCategory.Q.map q =
      DerivedCategory.Q.map p ≫ α'.hom) :
    θ.IsCompatible θ' c hc (inverseImageShift p a) ↔
      (θ.trans (derivedShiftIso α a)).IsCompatible (θ'.trans (derivedShiftIso α' a)) c hc
        (inverseImageShift q a) :=
  θ.isCompatible_iff θ' c hc _ _ (map_comp_derivedShift _ h.symm a)

end InverseImageIso

end InverseImage

section Twisted

open FarTopology.SkeinFloer (sqrtCover sqrtDeck sqrtCoverMap twistedVanishingCycles
  twistedVanishingCyclesPullback)

variable (k : Type) [Field k] {X U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f φ : U → ℂ} {f' φ' : U' → ℂ} (hf : ∀ u, f' u = f (G u))
  (hφ : ∀ u, φ' u = φ (G u)) {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ) (u : q ⟶ sqrtCover φ)
  (hu : τ ≫ u = u ≫ sqrtDeck φ) (u' : q' ⟶ sqrtCover φ') (hu' : τ' ≫ u' = u' ≫ sqrtDeck φ')
  (hmu : (Over.map G).map u' ≫ sqrtCoverMap G hφ = m ≫ u)

include hmu in
/-- Compatibility for vanishing cycles twisted by square roots and by isomorphic double covers. -/
theorem isCompatible_twisted_iff [IsIso u] [IsIso u'] (n : ℕ) {x : P ⟶ X} {x' : P' ⟶ X}
    {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ} (hc : j ≫ x = x')
    (θ : InverseImageIso k x K (twistedVanishingCycles k f φ i n))
    (θ' : InverseImageIso k x' K (twistedVanishingCycles k f' φ' i' n)) :
    θ.IsCompatible θ' j hc (twistedVanishingCyclesPullback k h hf hφ n) ↔
      (θ.trans (DerivedCategory.Q.mapIso (twistedVanishingCyclesIso k i u hu n))).IsCompatible
        (θ'.trans (DerivedCategory.Q.mapIso (twistedVanishingCyclesIso k i' u' hu' n))) j hc
          (inverseImageShift (oddVanishingCyclesPullback k h hf m hm) ((n : ℤ) - 1)) :=
  θ.isCompatible_iff θ' j hc _ _ (map_of_comp_eq (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)
    (twistedVanishingCyclesIso_naturality k h hf hφ m hm u hu u' hu' hmu n))

end Twisted

end FurtherTheory.LagrangianFloer

end
