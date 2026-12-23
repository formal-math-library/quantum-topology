import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.RationalTranslation
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Coefficients of inverse images of trivialised torus torsors

The values of a point of a torus at characters are its characters, and they pull back with it.  A
frame of a trivialised torsor on `Y` pulls back to one of the inverse image on `X`, so the
coefficient of the inverse image at a point is read on the inverse images of the values.

## Main results

* `LanglandsStatement.characterValue_eq_charactersEquiv`: the values are the characters.
* `LanglandsStatement.hasCoefficientAt_pullback`: coefficients of inverse images.
* `AlgebraicGeometry.ord_germToFunctionField_prod_zpow`: orders of monomials in units.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {V : X.Opens} [Nonempty V] {x : X}

/-- A section with irreducible germ at a point with a discrete valuation ring has order one. -/
theorem ord_germToFunctionField_of_irreducible [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (hx : x ∈ V) (s : Γ(X, V)) (hs : Irreducible (X.presheaf.germ V x hx s)) :
    Scheme.ord (X.germToFunctionField V s) x = 1 := by
  have hz : Order.coheight x = 1 := by
    have h := ringKrullDim_stalk_eq_coheight x
    rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)] at h
    exact_mod_cast h.symm
  rw [← X.algebraMap_germ_eq_germToFunctionField hx]
  refine (Scheme.ord_eq_iff hz
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hs.ne_zero)).2 ?_
  change Ring.ordFrac (X.presheaf.stalk x) (algebraMap _ _ _) = _
  rw [Ring.ordFrac_irreducible hs]
  rfl

/-- A section with a unit as germ at a point has order zero there. -/
theorem ord_germToFunctionField_of_isUnit (hx : x ∈ V) (s : Γ(X, V))
    (hs : IsUnit (X.presheaf.germ V x hx s)) : Scheme.ord (X.germToFunctionField V s) x = 0 := by
  have hxb : x ∈ X.basicOpen s := (X.mem_basicOpen s x hx).2 hs
  have : Nonempty (X.basicOpen s) := ⟨⟨x, hxb⟩⟩
  rw [← germToFunctionField_res (X.basicOpen_le s)]
  exact Scheme.ord_of_isUnit (U := X.basicOpen s) (X.toRingedSpace.isUnit_res_basicOpen s) hxb

/-- The order of a monomial in units. -/
theorem ord_germToFunctionField_prod_zpow {J : Type*} [Fintype J] (v : J → Γ(X, V)ˣ) (n : J → ℤ) :
    Scheme.ord (X.germToFunctionField V ((∏ i, v i ^ n i : Γ(X, V)ˣ) : Γ(X, V))) x =
      ∑ i, n i * Scheme.ord (X.germToFunctionField V (v i : Γ(X, V))) x := by
  let φ : Γ(X, V)ˣ →* Multiplicative ℤ := MonoidHom.mk'
    (fun w => Multiplicative.ofAdd (Scheme.ord (X.germToFunctionField V (w : Γ(X, V))) x))
    fun w w' => by
      rw [Units.val_mul, map_mul, Scheme.ord_mul, ofAdd_add]
      · exact ((w.isUnit.map (X.germToFunctionField V).hom).ne_zero)
      · exact ((w'.isUnit.map (X.germToFunctionField V).hom).ne_zero)
  change Multiplicative.toAdd (φ (∏ i, v i ^ n i)) = _
  simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, smul_eq_mul]
  rfl

end AlgebraicGeometry

namespace LanglandsStatement

open AlgebraicGeometry

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X Y : Over (Spec (CommRingCat.of k))}

/-- The values of a point of a torus at characters are its characters. -/
theorem characterValue_eq_charactersEquiv {W : Y.left.Opens}
    (g : Over.mk (W.ι ≫ Y.hom) ⟶ torusScheme k M) (χ : M) :
    characterValue g χ = W.topIso.hom
      (SplitTorus.charactersEquiv M (openOver W) g (Multiplicative.ofAdd χ) :
        Γ((openOver W).left, ⊤)) := by
  let := SplitTorus.globalAlgebra (openOver W)
  let f := SplitTorus.charactersEquiv M (openOver W) g
  have hg : SplitTorus.toSpecGlobal (openOver W) ≫
      SplitTorus.pointsEquiv k Γ((openOver W).left, ⊤) f = g :=
    (SplitTorus.charactersEquiv M (openOver W)).symm_apply_apply g
  have h := SplitTorus.ΓSpecIso_inv_toSpecΓ_SpecMap (X := (openOver W).left)
    (CommRingCat.ofHom (SplitTorus.convEquiv k Γ((openOver W).left, ⊤) f).ofConv.toRingHom)
  rw [characterValue]
  conv_lhs => rw [← hg]
  refine congrArg W.topIso.hom.hom
    ((congrArg (fun ψ : CommRingCat.of (AddMonoidAlgebra k M) ⟶ Γ((openOver W).left, ⊤) =>
      ψ (AddMonoidAlgebra.single χ 1)) h).trans ?_)
  change AddMonoidAlgebra.lift k Γ((openOver W).left, ⊤) M _ (AddMonoidAlgebra.single χ 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The values of an inverse image are the inverse images of the values. -/
theorem characterValue_openRestriction (f : X ⟶ Y) {W : Y.left.Opens} {W' : X.left.Opens}
    (h : W' ≤ f.left ⁻¹ᵁ W) (g : Over.mk (W.ι ≫ Y.hom) ⟶ torusScheme k M) (χ : M) :
    characterValue (openRestriction f h ≫ g) χ =
      f.left.appLE W W' h (characterValue g χ) := by
  have key : (f.left.resLE W W' h).appTop ≫ W'.topIso.hom =
      W.topIso.hom ≫ f.left.appLE W W' h := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun φ : Γ(W.toScheme, ⊤) ⟶ Γ(X.left, W') => φ.hom (g.left.appTop.hom _)) key

variable [IsIntegral X.left] [IsLocallyNoetherian X.left] {U V : Y.left.Opens}
  {U' V' : X.left.Opens}

/-- **Coefficients of inverse images**: the inverse image of a frame gives the coefficient. -/
theorem hasCoefficientAt_pullback (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (f : X ⟶ Y) (hU : U' ≤ f.left ⁻¹ᵁ U) (hV : V' ≤ f.left ⁻¹ᵁ V) [Nonempty (V' ⊓ U' : X.left.Opens)]
    (σ : Over.mk (V.ι ≫ Y.hom) ⟶ a.torsor.tot) (hσ : σ ≫ a.torsor.proj = openInclusion V)
    (g : Over.mk ((V ⊓ U).ι ≫ Y.hom) ⟶ torusScheme k M)
    (hg : openRestriction (𝟙 Y) (show V ⊓ U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ U from inf_le_right) ≫
        a.triv =
      lift (openRestriction (𝟙 Y) (show V ⊓ U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ V from inf_le_left) ≫ σ)
        g ≫ a.torsor.act)
    {p : X.left} (hp : p ∈ V') (l : M →+ ℤ)
    (hl : ∀ χ, Scheme.ord (X.left.germToFunctionField (V' ⊓ U')
      (f.left.appLE (V ⊓ U) (V' ⊓ U') (fun _ hy => ⟨hV hy.1, hU hy.2⟩)
        (characterValue g χ))) p = l χ) :
    HasCoefficientAt (a.pullback f (openRestriction f hU) (openRestriction_comp_inclusion f hU))
      p l := by
  let e := (a.torsor.isPullback_pullbackFst f).lift (openRestriction f hV ≫ σ) (openInclusion V')
    (by rw [Category.assoc, hσ, openRestriction_comp_inclusion])
  refine ⟨V', e, openRestriction f (show V' ⊓ U' ≤ f.left ⁻¹ᵁ (V ⊓ U) from
    fun _ hy => ⟨hV hy.1, hU hy.2⟩) ≫ g, inferInstance, hp, IsPullback.lift_snd _ _ _ _, ?_,
    fun χ => ?_⟩
  · apply (a.torsor.isPullback_pullbackFst f).hom_ext
    · rw [Category.assoc, TrivialisedTorsor.pullback_triv_fst, Category.assoc,
        SchemeTorsor.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc _ e, IsPullback.lift_fst]
      have hnat : ∀ {O : Y.left.Opens} {O' : X.left.Opens} (h : O' ≤ f.left ⁻¹ᵁ O)
          (h₁ : V' ⊓ U' ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ O') (h₂ : V ⊓ U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O),
          openRestriction (𝟙 X) h₁ ≫ openRestriction f h =
            openRestriction f (show V' ⊓ U' ≤ f.left ⁻¹ᵁ (V ⊓ U) from
              fun _ hy => ⟨hV hy.1, hU hy.2⟩) ≫ openRestriction (𝟙 Y) h₂ := fun h h₁ h₂ =>
        hom_ext_openInclusion (by simp)
      rw [reassoc_of% (hnat hU _ inf_le_right), hg, reassoc_of% (hnat hV _ inf_le_left),
        comp_lift_assoc]
    · rw [Category.assoc, TrivialisedTorsor.triv_proj, openRestriction_comp_inclusion,
        Category.comp_id, Category.assoc, (a.torsor.pullback f).act_proj, lift_fst_assoc,
        Category.assoc, IsPullback.lift_snd, openRestriction_comp_inclusion, Category.comp_id]
  · rw [characterValue_openRestriction]
    exact hl χ

end LanglandsStatement
