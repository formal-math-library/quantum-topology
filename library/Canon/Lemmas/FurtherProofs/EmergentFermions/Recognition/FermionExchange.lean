import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Fermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.CentralExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.FactorAction

/-!
# Fermions of two factors anticommute

In a linear monoidal 2-category whose unit has a fermion with the sign as self-interchange, this
fermion acts on every object `X` as the fermion `p` of `X`. So `p ⊗ 𝟙` commutes naturally with every
endomorphism of `X ⊗ Y`, and with itself by the sign. Hence the interchange of `p ⊗ 𝟙` with `𝟙 ⊗ q`
is the sign, read through any isomorphism of the two.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_orbit_iso`: the fermion of the unit gives the fermion
  of every object.
* `FurtherProofs.EmergentFermions.exchange_eq_neg`: fermions of two factors anticommute.
-/

universe w w₂ v₂ u₂ w₁ v₁ u₁

open CategoryTheory MonoidalCategory Bicategory HigherFusion HigherFusion.Reduction
open BraidedDualizability.ThreeCells Functor.LaxMonoidal
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
  (θ : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
  {Ψ : EndMonoidal MD.tensorUnit.unit} (hs : (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ))

section Module

variable {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]
  [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N] (A : ModuleTwoCategory MD N) [A.IsLinear k]

include k θ hs in
/-- A fermion of the unit has the sign as its half-braiding with itself in the endomorphisms of
every object. -/
theorem centralSwap_orbit (F : N) :
    (centralSwap (unitAct A F) (orbitFunctor A F) (unitActIso A F) (unitOrbitIso A F) Ψ
      ((orbitFunctor A F).obj Ψ)).hom = -𝟙 _ := by
  have := orbitFunctor_additive (k := k) A F
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  have h := μ_map_braiding (unitAct A F) (orbitFunctor A F) (unitActIso A F)
    (unitActIso_naturality A F) (UnitBraiding.mulFunctor MD.tensorUnit)
    (UnitBraiding.mulLeftIso MD.tensorUnit) (UnitBraiding.mulRightIso MD.tensorUnit θ)
    (UnitBraiding.mulLeftIso_naturality MD.tensorUnit) (actOrbitIso A F)
    (actOrbitIso_naturality A F) (actOrbitIso_comp A F)
    (UnitBraiding.mulUnit_endSwap MD.tensorUnit θ) Ψ Ψ
  have hβ : (β_ Ψ Ψ).hom = -𝟙 (Ψ ⊗ Ψ) := hs
  rw [hβ, (orbitFunctor A F).map_neg, (orbitFunctor A F).map_id] at h
  rw [← cancel_mono (μ (orbitFunctor A F) Ψ Ψ)]
  exact h.symm.trans (by simp)

include k θ hs in
/-- Endomorphisms of two factors anticommute if the first is the action of a fermion of the unit and
they are isomorphic on the product. -/
theorem commutation_pairAct {X : D} {Y : N} {p : EndMonoidal X} {q : EndMonoidal Y}
    (e : (orbitFunctor (ModuleTwoCategory.regular MD) X).obj Ψ ≅ p)
    (v : (pairAct A X Y).obj (p, 𝟙_ _) ≅ (pairAct A X Y).obj (𝟙_ _, q)) :
    (mappedCommutation (pairAct A X Y) (crossCommutation p q)).hom = -(v.hom ⊗ₘ v.inv) := by
  let i : (pairAct A X Y).obj (_, 𝟙_ (EndMonoidal Y)) ≅
      (pairAct A X Y).obj (p, 𝟙_ (EndMonoidal Y)) :=
    (pairAct A X Y).mapIso (Iso.prod e (Iso.refl _))
  have h := commutation_eq_neg (unitAct A (A.actObj X Y)) (orbitFunctor A (A.actObj X Y))
    (unitActIso A (A.actObj X Y)) (unitOrbitIso A (A.actObj X Y)) (pairAct A X Y)
    (orbitFunctor (ModuleTwoCategory.regular MD) X) (rightAct A X Y) (orbitActIso A X Y)
    (orbitActIso_naturality A X Y) (orbitActIso_tensor A X Y)
    (unitActIso_naturality A (A.actObj X Y)) (unitOrbitIso_naturality A (A.actObj X Y))
    (centralSwap_orbit (k := k) θ hs A (A.actObj X Y)) (i ≪≫ v)
  have hn := mappedCommutation_naturality (pairAct A X Y)
    (Prod.mkHom e.hom (𝟙 (𝟙_ (EndMonoidal Y))))
    (𝟙 ((𝟙_ (EndMonoidal X), q) : EndMonoidal X × EndMonoidal Y))
    (s := crossCommutation _ q) (s' := crossCommutation p q)
    (by ext <;> simp [crossCommutation])
  rw [h, (pairAct A X Y).map_id] at hn
  rw [← cancel_epi (i.hom ⊗ₘ 𝟙 _)]
  refine hn.trans ?_
  change (-((i ≪≫ v).hom ⊗ₘ (i ≪≫ v).inv)) ≫ (𝟙 _ ⊗ₘ i.hom) = _
  rw [Preadditive.neg_comp, Preadditive.comp_neg, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]
  simp

end Module

include θ hs in
/-- **The fermion of the unit acts on every object as its fermion.** -/
theorem nonempty_orbit_iso [CharZero k] (hD : MD.IsLinear k)
    (hΨ : Nonempty (Ψ ⊗ Ψ ≅ 𝟙_ _)) {X : D} {p : EndMonoidal X} (hp : IsFermion p) :
    Nonempty ((orbitFunctor (ModuleTwoCategory.regular MD) X).obj Ψ ≅ p) := by
  have := hD.toLocallyLinear
  have := isLinear_regular k hD
  let A := ModuleTwoCategory.regular MD
  have : Simple (𝟙_ (EndMonoidal X)) := hp.simple_id
  obtain ⟨e⟩ := hΨ
  let i₁ := Functor.Monoidal.μIso (orbitFunctor A X) Ψ Ψ ≪≫ (orbitFunctor A X).mapIso e ≪≫
    (Functor.Monoidal.εIso (orbitFunctor A X)).symm
  refine (hp.iso_of_simple _ (simple_of_tensorIso_unit i₁ i₁)).resolve_left fun ⟨i⟩ => ?_
  refine (isEmpty_iso_unit_of_centralSwap (unitAct A X) (orbitFunctor A X) (unitActIso A X) _
    (unitActIso_naturality A X) (unitOrbitIso_naturality A X) (unitActIso_comp A X)
    (centralSwap_orbit (k := k) θ hs A X) fun h => ?_).false i
  refine id_nonzero (𝟙 X) ((smul_eq_zero.1 (?_ : (2 : k) • 𝟙 (𝟙 X) = 0)).resolve_left two_ne_zero)
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.2 h

/-- **Fermions of two factors anticommute.** -/
theorem exchange_eq_neg [CharZero k] (hD : MD.IsLinear k)
    {Ψ : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} (hΨ : IsFermion Ψ)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ)) {X Y : D} {p : X ⟶ X}
    {q : Y ⟶ Y} (hp : IsFermion p) (v : MD.tensorHom p (𝟙 Y) ≅ MD.tensorHom (𝟙 X) q) :
    ((MD.tensor.mapComp (p ×ₘ 𝟙 Y) (𝟙 X ×ₘ q)).symm ≪≫
        MD.tensor.map₂Iso (Iso.prod (idNat p) (idNat q).symm) ≪≫
          MD.tensor.mapComp (𝟙 X ×ₘ q) (p ×ₘ 𝟙 Y)).hom =
      -(Bicategory.whiskerRight v.hom (MD.tensorHom (𝟙 X) q) ≫
        Bicategory.whiskerLeft (MD.tensorHom (𝟙 X) q) v.inv) := by
  have := hD.toLocallyLinear
  have := isLinear_regular k hD
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  obtain ⟨e⟩ := nonempty_orbit_iso θ (hs θ) hD hΨ.square hp
  have h := commutation_pairAct (k := k) θ (hs θ) (ModuleTwoCategory.regular MD) (X := X) (Y := Y)
    (q := q) e v
  rw [MonoidalCategory.tensorHom_def] at h
  refine Eq.trans ?_ h
  have hμ (a b : EndMonoidal X × EndMonoidal Y) :
      Functor.Monoidal.μIso (pairAct (ModuleTwoCategory.regular MD) X Y) a b =
        (MD.tensor.mapComp (a.1 ×ₘ a.2) (b.1 ×ₘ b.2)).symm :=
    Iso.ext ((congrArg (CategoryStruct.comp _) (MD.tensor.map₂_id _)).trans (Category.comp_id _))
  rw [mappedCommutation, hμ, hμ]
  rfl

end FurtherProofs.EmergentFermions
