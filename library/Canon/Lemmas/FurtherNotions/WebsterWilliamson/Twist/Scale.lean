import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.LocalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Weights
import Canon.StatementNotions.WebsterWilliamson.Pages

/-!
# Twists

To twist a complex of sheaves with Frobenius maps is to multiply these maps by an invertible number
and to shift the complex. Twists commute with the derived sections supported in closed subsets, with
the restrictions to them and with the complexes of the weight pieces. They shift the hypercohomology
and multiply its operator by the number. So a number of absolute value `2 ^ (-m / 2)` lowers the
weights by `m`.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.twistPlus φ c m`: the twist.
* `FurtherNotions.WebsterWilliamson.nonempty_localComplex_twist_iso`: the weight pieces.
* `FurtherNotions.WebsterWilliamson.twistHypercohomologyIso`: the hypercohomology.
* `FurtherNotions.WebsterWilliamson.scaleWeightPartIso`: the weights.
-/

open CategoryTheory Limits TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson FrobeniusSheaf

section Coalgebra

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (F : C ⥤ C)

instance (c : ℂ) : (scale F c).Faithful where
  map_injective {_ _ f g} h := Endofunctor.Coalgebra.ext
    (show ((scale F c).map f).f = ((scale F c).map g).f by rw [h])

instance (c : ℂˣ) : (scale F c).Full where
  map_surjective {V W} g := by
    let f : V.V ⟶ W.V := g.f
    have h : (V.str ≫ ((c : ℂ) • 𝟙 (F.obj V.V))) ≫ F.map f = f ≫ W.str ≫ ((c : ℂ) • 𝟙 _) := g.h
    have h' : (c : ℂ) • (V.str ≫ F.map f) = (c : ℂ) • (f ≫ W.str) := by simpa using h
    exact ⟨⟨f, smul_right_injective _ c.ne_zero h'⟩, rfl⟩

instance (c : ℂˣ) : (scale F c).EssSurj where
  mem_essImage V := ⟨⟨V.V, (c : ℂ)⁻¹ • V.str⟩, ⟨Endofunctor.Coalgebra.isoMk (Iso.refl V.V) (by
    change (((c : ℂ)⁻¹ • V.str) ≫ ((c : ℂ) • 𝟙 (F.obj V.V))) ≫ F.map (𝟙 V.V) = 𝟙 V.V ≫ V.str
    simp)⟩⟩

instance (c : ℂˣ) : (scale F c).IsEquivalence where

end Coalgebra

section Weight

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) {c : ℂ}

/-- The multiples of the eigenvalues of an operator are eigenvalues of its multiple. -/
theorem iSup_maxGenEigenspace_le_smul {i j : ℤ} (hc : ‖c‖ ^ 2 * 2 ^ i = 2 ^ j) :
    ⨆ α : {α : ℂ // ‖α‖ ^ 2 = 2 ^ i}, f.maxGenEigenspace α.1 ≤
      ⨆ α : {α : ℂ // ‖α‖ ^ 2 = 2 ^ j}, (c • f).maxGenEigenspace α.1 := by
  refine iSup_le fun α v hv ↦ ?_
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  refine Submodule.mem_iSup_of_mem ⟨c * α, by rw [Complex.norm_mul, mul_pow, α.2, hc]⟩
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
  rw [mul_smul, ← smul_sub, smul_pow, LinearMap.smul_apply, hk, smul_zero]

variable {m : ℤ} (hc : ‖c‖ ^ 2 = 2 ^ (-m)) (i : ℤ)

include hc in
/-- The part of weight `i` of a multiple of an operator, for a number of absolute value
`2 ^ (-m / 2)`, is the part of weight `i + m` of the operator. -/
theorem iSup_maxGenEigenspace_smul :
    ⨆ α : {α : ℂ // ‖α‖ ^ 2 = 2 ^ i}, (c • f).maxGenEigenspace α.1 =
      ⨆ α : {α : ℂ // ‖α‖ ^ 2 = 2 ^ (i + m)}, f.maxGenEigenspace α.1 := by
  have h₀ : c ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow two_ne_zero] at hc
    exact (zpow_pos (two_pos : (0 : ℝ) < 2) (-m)).ne hc
  have h₁ : ‖c⁻¹‖ ^ 2 * 2 ^ i = (2 : ℝ) ^ (i + m) := by
    rw [← zpow_neg_one, Complex.norm_zpow, zpow_neg_one, inv_pow, hc, ← zpow_neg, neg_neg, add_comm,
      zpow_add₀ two_ne_zero]
  have h₂ : ‖c‖ ^ 2 * 2 ^ (i + m) = (2 : ℝ) ^ i := by
    rw [hc, ← zpow_add₀ two_ne_zero, neg_add_cancel_comm_assoc]
  refine le_antisymm ?_ (iSup_maxGenEigenspace_le_smul f h₂)
  exact (iSup_maxGenEigenspace_le_smul (c • f) h₁).trans_eq (by rw [inv_smul_smul₀ h₀])

/-- Scaling the operator by a number of absolute value `2 ^ (-m / 2)` lowers the weights by `m`. -/
def scaleWeightPartIso : scale (𝟭 (ModuleCat.{0} ℂ)) c ⋙ weightPart i ≅ weightPart (i + m) :=
  NatIso.ofComponents (fun V ↦ (LinearEquiv.ofEq (weightSpace i ((scale _ c).obj V))
    (weightSpace (i + m) V) (iSup_maxGenEigenspace_smul (operator V) hc i)).toModuleIso)
      fun _ ↦ rfl

end Weight

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X : TopCat.{0}} {φ : X ⟶ X}

instance (c : ℂ) : (scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

instance (c : ℂ) : (scale (𝟭 (ModuleCat.{0} ℂ)) c).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

variable (φ) in
/-- To multiply the Frobenius map of a complex by an invertible number and to shift the complex. -/
abbrev twistPlus (c : ℂˣ) (m : ℤ) :
    DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ DerivedCategory.Plus (FrobeniusSheaf φ) :=
  (scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c).mapDerivedPlus ⋙ shiftFunctor _ m

section Forget

variable (c : ℂˣ) (m : ℤ)

variable (φ) in
/-- Without Frobenius maps, a twist is a shift. -/
def forgetTwistIso : twistPlus φ c m ⋙ forgetPlus φ ≅ forgetPlus φ ⋙ shiftFunctor _ m :=
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  let T := scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c
  have := comp_preservesFiniteLimits T U
  have := comp_preservesFiniteColimits T U
  let e : T ⋙ U ≅ U := Iso.refl _
  Functor.isoWhiskerLeft T.mapDerivedPlus ((forgetPlus φ).commShiftIso m) ≪≫
    Functor.isoWhiskerRight ((T.mapDerivedPlusComp U).symm ≪≫ NatIso.mapDerivedPlus e)
      (shiftFunctor _ m)

variable (Z : InvariantClosed φ)

/-- The shift of a complex supported in a closed subset is supported there. -/
theorem hasStalksIn_shift (E : DPlus ℂ X) (hE : HasStalksInPlus (Z.1 : Set X) E) :
    HasStalksInPlus (Z.1 : Set X) (E⟦m⟧) := fun x hx ↦
  ((shiftFunctor _ m).map_isZero (hE x hx)).of_iso (((stalkPlus ℂ x).commShiftIso m).app E)

attribute [local instance] Functor.rightDerivedPlusCommShift in
/-- The shifted map from the sections supported in a closed subset is invertible on
such sections. -/
theorem isIso_supportPlus_map_shift (E : DPlus ℂ X) :
    IsIso ((supportPlus ℂ Z.1).map ((shiftFunctor _ m).map ((supportPlusMap ℂ Z.1).app E))) :=
  (NatIso.isIso_map_iff ((supportPlus ℂ Z.1).commShiftIso m) _).2
    (@Functor.map_isIso _ _ _ _ _ _ (shiftFunctor _ m) _ (isIso_map_supportPlusMap _ E))

/-- The shifted map to the restriction to a closed subset is invertible after this restriction. -/
theorem isIso_cutClosedPlus_map_shift (E : DPlus ℂ X) :
    IsIso ((cutClosedPlus ℂ Z.1).map ((shiftFunctor _ m).map ((cutClosedPlusMap ℂ Z.1).app E))) :=
  (NatIso.isIso_map_iff ((cutClosedPlus ℂ Z.1).commShiftIso m) _).2
    (@Functor.map_isIso _ _ _ _ _ _ (shiftFunctor _ m) _
      (isIso_cutClosedPlus_map Z.1 _ fun _ h ↦ isIso_stalk_cutClosedPlusMap Z.1 h E))

/-- Twists commute with the derived sections supported in a closed subset. -/
theorem nonempty_support_twist_iso (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    Nonempty ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj ((twistPlus φ c m).obj E) ≅
      (twistPlus φ c m).obj ((kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj E)) :=
  (exists_support_comparison (forgetTwistIso φ c m) (hasStalksIn_shift m Z)
    (isIso_supportPlus_map_shift m Z)).elim fun b hb ↦ ⟨@asIso _ _ _ _ (b.app E) (hb.2 E)⟩

/-- Twists commute with the restriction to a closed subset. -/
theorem nonempty_restrict_twist_iso (E : DerivedCategory.Plus (FrobeniusSheaf φ)) :
    Nonempty ((restrict Z.toSet).rightDerivedFunctorPlus.obj ((twistPlus φ c m).obj E) ≅
      (twistPlus φ c m).obj ((restrict Z.toSet).rightDerivedFunctorPlus.obj E)) :=
  (exists_restrict_comparison (forgetTwistIso φ c m) (hasStalksIn_shift m Z)).elim fun b hb ↦
    ⟨@asIso _ _ _ _ (b.app E) (hb.2 E (isIso_cutClosedPlus_map_shift m Z _))⟩

/-- Twists commute with the complexes of the weight pieces. -/
theorem nonempty_localComplex_twist_iso (L : List (InvariantClosed φ × Bool)) :
    Nonempty (twistPlus φ c m ⋙ localComplex L ≅
      localComplex L ⋙ (twistPlus φ c m).mapHomologicalComplex _) := by
  have h := exists_localComplex_comparison (forgetTwistIso φ c m) (g := id) (hasStalksIn_shift m)
    (isIso_supportPlus_map_shift m) (S := fun _ ↦ True) (fun _ _ ↦ id) (fun _ _ ↦ id)
    (fun Z _ _ ↦ isIso_cutClosedPlus_map_shift m Z _) L
  rw [show (L.map fun Z ↦ (id Z.1, Z.2)) = L from L.map_id] at h
  obtain ⟨l, hl⟩ := h
  have := fun E ↦ hl E trivial
  exact ⟨@asIso _ _ _ _ l (NatIso.isIso_of_isIso_app l)⟩

end Forget

/-- Scaling commutes with the global sections. -/
def scaleSectionsIso (c : ℂ) : globalSections φ ⋙ scale (𝟭 (ModuleCat.{0} ℂ)) c ≅
    scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c ⋙ globalSections φ :=
  NatIso.ofComponents (fun V ↦ Endofunctor.Coalgebra.isoMk (Iso.refl _) (by
    ext v
    rfl)) fun _ ↦ rfl

attribute [local instance] Functor.rightDerivedPlusCommShift in
/-- Hypercohomology of a twisted complex. -/
def twistHypercohomologyIso (c : ℂˣ) (m r : ℤ) : twistPlus φ c m ⋙ hypercohomology φ r ≅
    hypercohomology φ (r + m) ⋙ scale (𝟭 (ModuleCat.{0} ℂ)) c :=
  let T := scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c
  let Γ := (globalSections φ).rightDerivedFunctorPlus
  Functor.isoWhiskerLeft T.mapDerivedPlus (Functor.isoWhiskerRight (Γ.commShiftIso m)
      (DerivedCategory.Plus.homologyFunctor _ r) ≪≫ Functor.isoWhiskerLeft Γ
        ((DerivedCategory.Plus.homologyFunctor _ 0).shiftIso m r (r + m) (add_comm m r))) ≪≫
    Functor.isoWhiskerRight (derivedSquareIso T (scale (𝟭 (ModuleCat.{0} ℂ)) c)
      (scaleSectionsIso c)).symm (DerivedCategory.Plus.homologyFunctor _ (r + m)) ≪≫
    Functor.isoWhiskerLeft Γ ((scale (𝟭 (ModuleCat.{0} ℂ)) c).mapDerivedPlusHomologyIso (r + m))

end FurtherNotions.WebsterWilliamson
