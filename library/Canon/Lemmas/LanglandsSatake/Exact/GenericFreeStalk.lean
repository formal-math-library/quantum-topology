import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicChart
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointDetectionStalk

/-!
# A holonomic module has free stalks near the generic point

On an irreducible smooth scheme a holonomic D-module is, over some non-empty open, a module with
free stalks of finite rank over the local rings, of constant rank.

## Main results

* `LanglandsSatake.exists_open_forall_free_stalk`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing

/-- If a module becomes free of finite rank after inverting `g`, so is its localisation at a
submonoid containing `g`, and the rank does not change. -/
theorem free_of_isLocalizedModule_away {A : Type u} [CommRing A] {g : A} {S : Submonoid A}
    (hg : g ∈ S) {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Finite (Localization.Away g) (LocalizedModule.Away g M)]
    [Module.Free (Localization.Away g) (LocalizedModule.Away g M)]
    {B : Type u} [CommRing B] [Algebra A B] [IsLocalization S B] [Nontrivial B]
    {M' : Type u} [AddCommGroup M'] [Module A M'] [Module B M'] [IsScalarTower A B M']
    (f : M →ₗ[A] M') [IsLocalizedModule S f] :
    Module.Free B M' ∧ Module.Finite B M' ∧
      (Nontrivial M' ↔ Nontrivial (LocalizedModule.Away g M)) := by
  let A' := Localization.Away g
  have hu : IsUnit (algebraMap A B g) := IsLocalization.map_units B (⟨g, hg⟩ : S)
  let : Algebra A' B := (IsLocalization.Away.lift g hu).toAlgebra
  have : IsScalarTower A A' B := .of_algebraMap_eq' <| by
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_comp]
  let e₁ : TensorProduct A A' M ≃ₗ[A'] LocalizedModule.Away g M :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers g) A'
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).equiv
  let b := Module.Free.chooseBasis A' (LocalizedModule.Away g M)
  let e : TensorProduct A' B (LocalizedModule.Away g M) ≃ₗ[B] M' :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) e₁.symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange A A' B B M ≪≫ₗ
        (IsLocalizedModule.isBaseChange S B f).equiv
  let b' := (b.baseChange B).map e
  refine ⟨Module.Free.of_basis b', Module.Finite.of_basis b', ?_⟩
  constructor
  · intro h
    by_contra hh
    rw [not_nontrivial_iff_subsingleton] at hh
    have : Subsingleton (TensorProduct A' B (LocalizedModule.Away g M)) := inferInstance
    exact not_subsingleton M' (e.symm.toEquiv.subsingleton)
  · intro h
    have : Nonempty (Module.Free.ChooseBasisIndex A' (LocalizedModule.Away g M)) := by
      by_contra hh
      rw [not_nonempty_iff] at hh
      exact not_subsingleton (LocalizedModule.Away g M) b.repr.toEquiv.subsingleton
    exact b'.repr.toEquiv.nontrivial

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
/-- An element is outside the prime ideal of a point of an affine open when its basic open contains
the point. -/
theorem notMem_primeIdealOf {U : X.left.Opens} (hU : IsAffineOpen U) {g : Γ(X.left, U)} {x : X.left}
    (hx : x ∈ X.left.basicOpen g) :
    g ∉ (hU.primeIdealOf ⟨x, X.left.basicOpen_le g hx⟩).asIdeal := fun h => by
  have h' : hU.primeIdealOf ⟨x, X.left.basicOpen_le g hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen g := by
    show hU.fromSpec (hU.primeIdealOf ⟨x, _⟩) ∈ X.left.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hx
  rw [hU.fromSpec_preimage_basicOpen g] at h'
  exact h' h

/-- **Generic freeness of holonomic modules.** On an irreducible smooth scheme the stalks of a
holonomic D-module are, on a non-empty open, free of finite rank over the local rings, and either
all zero or all non-zero. -/
theorem exists_open_forall_free_stalk [IrreducibleSpace X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    ∃ V : X.left.Opens, (V : Set X.left).Nonempty ∧
      (∀ x ∈ V,
        letI := (Module.compHom (StalkModule X M x) (stalkCoeff X x) :
          Module (X.left.presheaf.stalk x) (StalkModule X M x))
        Module.Free (X.left.presheaf.stalk x) (StalkModule X M x) ∧
          Module.Finite (X.left.presheaf.stalk x) (StalkModule X M x)) ∧
      ((∀ x ∈ V, Subsingleton (StalkModule X M x)) ∨
        ∀ x ∈ V, Nontrivial (StalkModule X M x)) := by
  classical
  obtain ⟨x₀⟩ : Nonempty X.left := inferInstance
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x₀
  have : IsIntegral X.left := isIntegral_of_smooth
  have : Nonempty U := ⟨⟨x₀, hxU⟩⟩
  have : Nonempty U.toScheme := ⟨⟨x₀, hxU⟩⟩
  have : IsDomain Γ(X.left, U) := inferInstance
  let A := Γ(X.left, U)
  let := sectionsOperatorsModule hU c M
  let : Module A (dSections M U) := c.functionModule (dSections M U)
  have : IsNoetherianRing A := isNoetherianRing_sections hU
  have : Algebra.Smooth k A := smooth_sections (k := k) hU
  have hdim := hasCharDimLE_sectionsOperatorsModule hU c
    ((isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ _ c)
  have := hdim.1
  obtain ⟨G, hG⟩ := c.differentialFrame.exists_isGood (dSections M U)
  have hd := hdim.2 G hG
  rw [G.dimLE_iff] at hd
  have hA := c.ringKrullDim_eq
  obtain ⟨g, hg, hfin, hfree⟩ := hG.exists_finite_free_localizedModule (fun _ _ => rfl)
    (hA ▸ hd) (by rw [hA]; exact WithBot.coe_inj.not.2 (ENat.natCast_ne_top n))
  refine ⟨X.left.basicOpen g, ?_, ?_⟩
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hg ((basicOpen_eq_bot_iff g).1 (SetLike.coe_injective h))
  have key : ∀ (x : X.left) (hx : x ∈ X.left.basicOpen g),
      letI := (Module.compHom (StalkModule X M x) (stalkCoeff X x) :
        Module (X.left.presheaf.stalk x) (StalkModule X M x))
      Module.Free (X.left.presheaf.stalk x) (StalkModule X M x) ∧
        Module.Finite (X.left.presheaf.stalk x) (StalkModule X M x) ∧
        (Nontrivial (StalkModule X M x) ↔ Nontrivial (LocalizedModule.Away g (dSections M U))) := by
    intro x hx
    have hxU' : x ∈ U := X.left.basicOpen_le g hx
    let := stalkAlgebra X hxU'
    let : Module (X.left.presheaf.stalk x) (StalkModule X M x) :=
      Module.compHom (StalkModule X M x) (stalkCoeff X x)
    let : Module A (StalkModule X M x) :=
      Module.compHom (StalkModule X M x) (algebraMap A (X.left.presheaf.stalk x))
    have : IsScalarTower A (X.left.presheaf.stalk x) (StalkModule X M x) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have := hU.isLocalization_stalk ⟨x, hxU'⟩
    have hs := semilinearLocalization_moduleGerm hM.1.1 hU c hxU'
    let f : dSections M U →ₗ[A] StalkModule X M x :=
      { toFun := moduleGerm X M x hxU'
        map_add' := map_add _
        map_smul' := hs.map_smul }
    let S := (hU.primeIdealOf ⟨x, hxU'⟩).asIdeal.primeCompl
    have : IsLocalizedModule S f :=
      by
        constructor
        · intro s
          obtain ⟨u, hu⟩ := IsLocalization.map_units (X.left.presheaf.stalk x) s
          refine (Module.End.isUnit_iff _).2 ?_
          have he : ∀ m : StalkModule X M x, ((s : A) • m) = (u : X.left.presheaf.stalk x) • m :=
            fun m => by rw [hu]; rfl
          exact ⟨fun a b h => by
              have h' : (u : X.left.presheaf.stalk x) • a = (u : X.left.presheaf.stalk x) • b :=
                (he a).symm.trans (h.trans (he b))
              exact u.isUnit.smul_left_cancel.1 h',
            fun m => ⟨(↑u⁻¹ : X.left.presheaf.stalk x) • m,
              (he _).trans (smul_inv_smul u m)⟩⟩
        · intro y
          obtain ⟨s, hs', m, hm⟩ := hs.surj y
          exact ⟨⟨m, ⟨s, hs'⟩⟩, hm⟩
        · intro a b h
          have h0 : moduleGerm X M x hxU' (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact h
          obtain ⟨s, hs', h1⟩ := hs.exists_of_eq_zero _ h0
          refine ⟨⟨s, hs'⟩, ?_⟩
          rw [smul_sub, sub_eq_zero] at h1
          exact h1
    exact free_of_isLocalizedModule_away (S := S)
      (show g ∈ S from notMem_primeIdealOf hU hx) f
  refine ⟨fun x hx => ⟨(key x hx).1, (key x hx).2.1⟩, ?_⟩
  by_cases h : Nontrivial (LocalizedModule.Away g (dSections M U))
  · exact Or.inr fun x hx => (key x hx).2.2.2 h
  · exact Or.inl fun x hx => not_nontrivial_iff_subsingleton.1 fun h' => h ((key x hx).2.2.1 h')

end LanglandsSatake

end
