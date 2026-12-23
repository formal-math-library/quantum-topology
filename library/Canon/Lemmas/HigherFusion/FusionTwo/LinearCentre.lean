/-
A Drinfeld centre of a linear monoidal bicategory is linear.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Linear Drinfeld centres

Let a central homomorphism `K : Z ⟶ C` that is linear on 2-morphisms exhibit `Z` as a Drinfeld
centre of a linear monoidal bicategory `C`. Since `K` is injective on 2-morphisms, `Z` is linear
too (`isLinear_of_isDrinfeldCentre`), so `Z` is the linear Drinfeld centre of `C`
(`isLinearDrinfeldCentre_of_isDrinfeldCentre`).
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {k : Type w} [Field k] {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂}
  [Bicategory.{w₂, v₂} M] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br C}

/-- Let 2-morphisms `s`, `s'` and `t`, `t'` be matched by squares whose first end is an equivalence.
Then only `t + c t'` matches `s + c s'`. -/
theorem eq_add_smul_of_squares [LocallyLinear k M] {a b a' b' : M} {x : a ⟶ b} {y : b ⟶ a}
    (i : 𝟙 a ≅ x ≫ y) (j : y ≫ x ≅ 𝟙 b) {x' : a' ⟶ b'} {u u' : a ⟶ a'} {v v' : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u' ≫ x' ≅ x ≫ v'} {s s' : u ⟶ u'} {t t' r : v ⟶ v'} (c : k)
    (h : s ▷ x' ≫ m.hom = n.hom ≫ x ◁ t) (h' : s' ▷ x' ≫ m.hom = n.hom ≫ x ◁ t')
    (hr : (s + c • s') ▷ x' ≫ m.hom = n.hom ≫ x ◁ r) : r = t + c • t' := by
  refine (precompEquivalenceOfIso i j b').functor.map_injective
    ((cancel_epi n.hom).1 (hr.symm.trans ?_))
  change _ = n.hom ≫ x ◁ (t + c • t')
  rw [LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
    LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, h, h']

/-- A monoidal bicategory is linear when a monoidal homomorphism to a linear one is linear and
injective on 2-morphisms. -/
theorem isLinear_of_injective (U : MonoidalHomomorphism MZ C) (hC : C.IsLinear k)
    (hl : U.toPseudofunctor.IsLinear k)
    (hU : ∀ {a b : Z} {f g : a ⟶ b} {η θ : f ⟶ g}, U.map₂ η = U.map₂ θ → η = θ) :
    MZ.IsLinear k := by
  have := hC.toLocallyLinear
  have hadd : ∀ {a b : Z} {f g : a ⟶ b} (η θ : f ⟶ g), U.map₂ (η + θ) = U.map₂ η + U.map₂ θ :=
    fun {a b} _ _ _ _ => have := hl.additive a b; (U.mapFunctor a b).map_add
  have hsmul : ∀ {a b : Z} {f g : a ⟶ b} (c : k) (η : f ⟶ g), U.map₂ (c • η) = c • U.map₂ η :=
    fun {a b} _ _ c η => have := hl.linear a b; (U.mapFunctor a b).map_smul c η
  have hnat : ∀ {a b a' b' : Z} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (θ : f' ⟶ g'),
      C.tensorHom₂ (U.map₂ η) (U.map₂ θ) ▷ U.χApp b b' ≫ (tensorComparisonNat U.χ.hom g g').hom =
        (tensorComparisonNat U.χ.hom f f').hom ≫ U.χApp a a' ◁ U.map₂ (MZ.tensorHom₂ η θ) :=
    fun {a b a' b' f g f' g'} η θ =>
      U.χ.hom.naturality_naturality (show (f ×ₘ f' : (a, a') ⟶ (b, b')) ⟶ g ×ₘ g' from η ×ₘ θ)
  have hχ : ∀ a a' : Z, ∃ y, Nonempty (𝟙 _ ≅ U.χApp a a' ≫ y) ∧ Nonempty (y ≫ U.χApp a a' ≅ 𝟙 _) :=
    fun a a' => ⟨U.χ.inv.app (a, a'),
      ⟨U.χ.unit.hom.as.app (a, a'), U.χ.unit.inv.as.app (a, a'),
        congrArg (fun m => m.as.app (a, a')) U.χ.unit.hom_inv_id,
        congrArg (fun m => m.as.app (a, a')) U.χ.unit.inv_hom_id⟩,
      ⟨U.χ.counit.hom.as.app (a, a'), U.χ.counit.inv.as.app (a, a'),
        congrArg (fun m => m.as.app (a, a')) U.χ.counit.hom_inv_id,
        congrArg (fun m => m.as.app (a, a')) U.χ.counit.inv_hom_id⟩⟩
  exact
    { homFinite := fun a b => ⟨fun f g => by
        have := (LocallyLinear.homFinite (k := k) (U.obj a) (U.obj b)).finiteDimensional_hom
          (U.map f) (U.map g)
        exact Module.Finite.of_injective
          (⟨⟨U.map₂, hadd⟩, hsmul⟩ : (f ⟶ g) →ₗ[k] (U.map f ⟶ U.map g)) fun _ _ => hU⟩
      whiskerLeft_add := fun f _ _ η θ => hU (by
        simp [hadd, LocallyLinear.whiskerLeft_add (k := k)])
      whiskerLeft_smul := fun f _ _ c η => hU (by
        simp [hsmul, LocallyLinear.whiskerLeft_smul])
      add_whiskerRight := fun η θ h => hU (by
        simp [hadd, LocallyLinear.add_whiskerRight (k := k)])
      smul_whiskerRight := fun c η h => hU (by
        simp [hsmul, LocallyLinear.smul_whiskerRight])
      map₂_add_smul_right := fun {a _ a' _ _ _ _ _} η θ θ' c => hU (by
        obtain ⟨y, ⟨i⟩, ⟨j⟩⟩ := hχ a a'
        rw [hadd, hsmul]
        refine eq_add_smul_of_squares i j c (hnat η θ) (hnat η θ') ?_
        rw [← hC.map₂_add_smul_right, ← hsmul, ← hadd]
        exact hnat η _)
      map₂_add_smul_left := fun {a _ a' _ _ _ _ _} η η' θ c => hU (by
        obtain ⟨y, ⟨i⟩, ⟨j⟩⟩ := hχ a a'
        rw [hadd, hsmul]
        refine eq_add_smul_of_squares i j c (hnat η θ) (hnat η' θ) ?_
        rw [← hC.map₂_add_smul_left, ← hsmul, ← hadd]
        exact hnat _ θ) }

omit [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)] in
/-- The 2-morphisms of a monoidal bicategory are determined by their images under a central
homomorphism that exhibits it as a Drinfeld centre. -/
theorem CentralHomomorphism.IsDrinfeldCentre.map₂_injective (hK : K.IsDrinfeldCentre) {a b : Z}
    {f g : a ⟶ b} {η θ : f ⟶ g} (h : K.map₂ η = K.map₂ θ) : η = θ :=
  have := hK.isEquivalence_lift a b
  (K.lift a b).map_injective (Subtype.ext h)

/-- **A Drinfeld centre of a linear monoidal bicategory is linear.** -/
theorem isLinear_of_isDrinfeldCentre (hC : C.IsLinear k) (hK : K.IsDrinfeldCentre)
    (hl : K.toPseudofunctor.IsLinear k) : MZ.IsLinear k :=
  isLinear_of_injective K.toMonoidalHomomorphism hC hl hK.map₂_injective

/-- A linear central homomorphism that exhibits a Drinfeld centre of a linear monoidal bicategory
exhibits the linear Drinfeld centre. -/
theorem isLinearDrinfeldCentre_of_isDrinfeldCentre (hC : C.IsLinear k) (hK : K.IsDrinfeldCentre)
    (hl : K.toPseudofunctor.IsLinear k) : IsLinearDrinfeldCentre Br k C :=
  ⟨isLinear_of_isDrinfeldCentre hC hK hl, hC, K, hK, hl⟩

end HigherFusion
