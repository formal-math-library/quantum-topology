import Canon.Lemmas.FoundationalLemmas.FixedPoints.DerivedAdjunction
import Canon.Lemmas.StableHomotopy.EquivariantProducts
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.StableHopf
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Homotopy fixed points of coinduced spectra

For a finite discrete group `G` the coinduced spectrum of `X` has the levels `X_n^G`, the group
translating the argument.  It is right adjoint to forgetting the action, also on the homotopy
categories, so that the homotopy fixed points of a coinduced spectrum are the spectrum one started
from.  For a non-trivial group its underlying spectrum is a product of copies, which differs from
that: homotopy fixed points are not the functor that forgets the action.

## Main results

* `coinduced_forget_adjunction`: forgetting the action is left adjoint to coinduction on `ho`.
* `nonempty_iso_homotopyFixedPoints_coinduced`: `(Coind X)^{hG} ≅ X` in `ho S`.
* `isEmpty_iso_homotopyFixedPoints_forget`: for a non-trivial `G` homotopy fixed points are not
  naturally isomorphic to forgetting the action.
-/

universe u

open CategoryTheory SequentialSpectrum

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The coinduced `G`-spectrum of `X`: the functions `G → X_n`, `G` translating the argument. -/
def coinducedObj (X : SequentialSpectrum.{u}) : GSpectrum.{u} G where
  space n := G → X.space n
  base n := fun _ => X.base n
  structMap n := ⟨fun p h => X.structMap n (p.1, p.2 h), continuous_pi fun h =>
    (X.structMap n).continuous.comp
      (continuous_fst.prodMk ((continuous_apply h).comp continuous_snd))⟩
  structMap_zero n f := funext fun h => X.structMap_zero n (f h)
  structMap_one n f := funext fun h => X.structMap_one n (f h)
  structMap_base n t := funext fun _ => X.structMap_base n t
  act _ g f := fun h => f (h * g)
  act_one _ f := funext fun h => congrArg f (mul_one h)
  act_mul _ g k f := funext fun h => congrArg f (mul_assoc h g k).symm
  continuous_act _ := continuous_pi fun h => continuous_prod_of_discrete_left.2 fun g =>
    continuous_apply (h * g)
  act_base _ _ := rfl
  act_structMap _ _ _ _ := rfl

/-- Coinduction `S ⥤ Sh_G`, applying a map in every coordinate. -/
def coinduced : SequentialSpectrum.{u} ⥤ GSpectrum.{u} G where
  obj X := coinducedObj G X
  map f :=
    { hom :=
        { app := fun n => ⟨fun a h => Hom.app f n (a h), continuous_pi fun h =>
            (Hom.app f n).continuous.comp (continuous_apply h)⟩
          app_base := fun n => funext fun _ => f.app_base n
          app_structMap := fun n t a => funext fun h => f.app_structMap n t (a h) }
      hom_act := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the action is left adjoint to coinduction. -/
def forgetCoinducedAdjunction : GSpectrum.forget G ⊣ coinduced G :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { hom :=
                { app := fun n => ⟨fun y h => Y.act n h y, continuous_pi fun h =>
                    (Y.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
                  app_base := fun n => funext fun h => Y.act_base n h
                  app_structMap := fun n t y => funext fun h => Y.act_structMap n h t y }
              hom_act := fun n g y => funext fun h => (Y.act_mul n h g y).symm }
          naturality := fun _ _ f => GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n y =>
            funext fun h => (f.hom_act n h y).symm) }
      counit :=
        { app := fun X =>
            { app := fun _ => ⟨fun a => a 1, continuous_apply (1 : G)⟩
              app_base := fun _ => rfl
              app_structMap := fun _ _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      left_triangle := by
        ext Y : 2
        exact SequentialSpectrum.hom_ext fun n y => Y.act_one n y
      right_triangle := by
        ext X : 2
        exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n a =>
          funext fun h => congrArg a (one_mul h)) }

/-- The value of a coinduced spectrum at an element of the group. -/
def coinducedProj (X : SequentialSpectrum.{u}) (h : G) :
    (GSpectrum.forget G).obj ((coinduced G).obj X) ⟶ X where
  app _ := ⟨fun a => a h, continuous_apply h⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable [Finite G]

/-- The product of the finitely many copies indexed by `G`, as the underlying spectrum of a
coinduced one. -/
def coinducedPiIso (X : SequentialSpectrum.{u}) :
    (GSpectrum.forget G).obj ((coinduced G).obj X) ≅
      SequentialSpectrum.pi fun _ : Fin (Nat.card G) => X where
  hom := SequentialSpectrum.piLift fun j => coinducedProj G X ((Finite.equivFin G).symm j)
  inv :=
    { app := fun _ => ⟨fun a h => a (Finite.equivFin G h), continuous_pi fun h =>
        continuous_apply (Finite.equivFin G h)⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ a =>
    funext fun h => congrArg a ((Finite.equivFin G).symm_apply_apply h)
  inv_hom_id := SequentialSpectrum.hom_ext fun _ a =>
    funext fun j => congrArg a ((Finite.equivFin G).apply_symm_apply j)

/-- Coinduction takes weak equivalences to Borel weak equivalences: finite products keep them. -/
theorem borelWeakEquivalences_coinduced {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)
    (hf : weakEquivalences f) :
    GSpectrum.borelWeakEquivalences G ((coinduced G).map f) := by
  have h : (GSpectrum.forget G).map ((coinduced G).map f) =
      (coinducedPiIso G X).hom ≫ SequentialSpectrum.piMap _ (fun _ => f) ≫
        (coinducedPiIso G Y).inv :=
    SequentialSpectrum.hom_ext fun n a => funext fun h =>
      congrArg (Hom.app f n) (congrArg a ((Finite.equivFin G).symm_apply_apply h)).symm
  show weakEquivalences ((GSpectrum.forget G).map ((coinduced G).map f))
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ (weakEquivalences_of_isIso _)
    (MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_piMap _ fun _ => hf)
      (weakEquivalences_of_isIso _))

/-- Coinduction on the homotopy categories, `ho S ⥤ ho Sh_G`. -/
def hoCoinduced : HomotopyCategory.{u} ⥤ GSpectrum.BorelHomotopyCategory.{u} G :=
  Localization.Construction.lift (coinduced G ⋙ GSpectrum.toBorelHomotopyCategory G)
    fun _ _ f hf => MorphismProperty.Q_inverts _ _ (borelWeakEquivalences_coinduced G f hf)

omit [DiscreteTopology G] [Finite G] in
/-- Forgetting the action on the homotopy categories, `ho Sh_G ⥤ ho S`. -/
def hoUnderlying : GSpectrum.BorelHomotopyCategory.{u} G ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (GSpectrum.forget G ⋙ toHomotopyCategory)
    fun _ _ f hf => MorphismProperty.Q_inverts weakEquivalences ((GSpectrum.forget G).map f) hf

/-- On the homotopy categories forgetting the action is left adjoint to coinduction. -/
def coinduced_forget_adjunction : hoUnderlying G ⊣ hoCoinduced G :=
  letI : CatCommSq (GSpectrum.forget G) (GSpectrum.toBorelHomotopyCategory G)
      toHomotopyCategory (hoUnderlying G) := ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
  letI : CatCommSq (coinduced G) toHomotopyCategory (GSpectrum.toBorelHomotopyCategory G)
      (hoCoinduced G) := ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
  (forgetCoinducedAdjunction G).localization (GSpectrum.toBorelHomotopyCategory G)
    (GSpectrum.borelWeakEquivalences G) toHomotopyCategory weakEquivalences (hoUnderlying G)
    (hoCoinduced G)

omit [DiscreteTopology G] [Finite G] in
/-- Giving the trivial action and then forgetting it is the identity of `ho S`. -/
theorem trivial_comp_hoUnderlying :
    Action.trivialHomotopyFunctor G ⋙ hoUnderlying G = 𝟭 HomotopyCategory.{u} :=
  Localization.Construction.uniq _ _ rfl

/-- The homotopy fixed points of coinduced spectra are the spectra one started from. -/
theorem nonempty_iso_homotopyFixedPoints_coinduced [IsTopologicalGroup G] (R : Replacement G) :
    Nonempty (hoCoinduced G ⋙ R.homotopyFixedPoints ≅ 𝟭 HomotopyCategory.{u}) := by
  have adj : 𝟭 HomotopyCategory.{u} ⊣ hoCoinduced G ⋙ R.homotopyFixedPoints :=
    ((R.trivialAdjunction).comp (coinduced_forget_adjunction G)).ofNatIsoLeft
      (eqToIso (trivial_comp_hoUnderlying G))
  exact ⟨Adjunction.rightAdjointUniq adj Adjunction.id⟩

/-- For a non-trivial group the underlying spectrum of the coinduced sphere is not the sphere:
its `π_0` is not cyclic. -/
theorem isEmpty_iso_coinduced_sphereSpectrum [Nontrivial G] :
    IsEmpty (toHomotopyCategory.obj
        ((GSpectrum.forget G).obj ((coinduced G).obj sphereSpectrum.{u})) ≅
      toHomotopyCategory.obj sphereSpectrum.{u}) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  let N := Nat.card G
  let i : Fin N := Finite.equivFin G a
  let j : Fin N := Finite.equivFin G b
  have hij : i ≠ j := fun h => hab ((Finite.equivFin G).injective h)
  let P := SequentialSpectrum.pi fun _ : Fin N => sphereSpectrum.{u}
  let Φ : P.homotopyGroup 0 ≃* sphereSpectrum.{u}.homotopyGroup 0 :=
    (homotopyGroupMulEquivOfIso (toHomotopyCategory.mapIso (coinducedPiIso G _).symm) 0).trans
      (homotopyGroupMulEquivOfIso e 0)
  have gen (z : P.homotopyGroup 0) : ∃ k : ℤ, z = Φ.symm sphereUnit ^ k := by
    obtain ⟨k, hk⟩ := exists_zpow_sphereUnit (Φ z)
    exact ⟨k, Φ.injective (by rw [hk, map_zpow, Φ.apply_symm_apply])⟩
  classical
  obtain ⟨x, hx⟩ := exists_homotopyGroupMap_piProj_eq (fun _ : Fin N => sphereSpectrum.{u}) 0
    fun l => if l = i then sphereUnit else 1
  obtain ⟨y, hy⟩ := exists_homotopyGroupMap_piProj_eq (fun _ : Fin N => sphereSpectrum.{u}) 0
    fun l => if l = j then sphereUnit else 1
  obtain ⟨m, rfl⟩ := gen x
  obtain ⟨k, rfl⟩ := gen y
  have h₁ := hx i
  have h₂ := hx j
  have h₃ := hy j
  simp only [map_zpow, if_pos, if_neg hij.symm] at h₁ h₂ h₃
  obtain ⟨c, hc⟩ := exists_zpow_sphereUnit
    ((piProj (fun _ : Fin N => sphereSpectrum.{u}) j).homotopyGroupMap 0 (Φ.symm sphereUnit))
  rw [hc, ← zpow_mul] at h₂ h₃
  have hcm : c * m = 0 := injective_zpow_sphereUnit (h₂.trans (zpow_zero _).symm)
  have hck : c * k = 1 := injective_zpow_sphereUnit (h₃.trans (zpow_one _).symm)
  have hm : m = 0 := (mul_eq_zero.1 hcm).resolve_left (by rintro rfl; simp at hck)
  rw [hm, zpow_zero] at h₁
  exact sphereUnit_ne_one h₁.symm

/-- For a non-trivial group the homotopy fixed point functor is not the functor that forgets the
action. -/
theorem isEmpty_iso_homotopyFixedPoints_forget [IsTopologicalGroup G] [Nontrivial G]
    (R : Replacement G) : IsEmpty (R.homotopyFixedPoints ≅ hoUnderlying G) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨ψ⟩ := nonempty_iso_homotopyFixedPoints_coinduced G R
  exact (isEmpty_iso_coinduced_sphereSpectrum G).false
    ((φ.symm.app ((hoCoinduced G).obj (toHomotopyCategory.obj sphereSpectrum.{u}))).trans
      (ψ.app (toHomotopyCategory.obj sphereSpectrum.{u})))

end FoundationalLemmas.FixedPoints
