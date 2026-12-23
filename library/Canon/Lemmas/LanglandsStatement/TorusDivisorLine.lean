import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.LineWitness
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.ClassOrder
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Trivialisations by functions, and polynomials on the affine line

An invertible function on an open subset is a map to the multiplicative group, and trivialises the
trivial torsor there.  On the affine line a polynomial is such a function where it does not vanish,
and its order at a point is the multiplicity of the root.

## Main definitions and results

* `AlgebraicGeometry.SplitTorus.functionMap`: the map to the multiplicative group.
* `AlgebraicGeometry.TrivialisedTorsor.exists_frame`: the trivial torsor in its global frame.
* `AlgebraicGeometry.PolynomialLine.line`: the affine line, with its points `point`.
* `AlgebraicGeometry.PolynomialLine.ord_unit`: the order of a polynomial at a point.
* `AlgebraicGeometry.PolynomialLine.coheight_point_plane`: points of the plane.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

namespace AlgebraicGeometry

/-- The order of a power. -/
theorem Scheme.ord_zpow {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {f : X.functionField} (hf : f ≠ 0) (x : X) (n : ℤ) :
    Scheme.ord (f ^ n) x = n * Scheme.ord f x := by
  let φ : X.functionFieldˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => .ofAdd (Scheme.ord (g : X.functionField) x)) fun g h =>
      congrArg Multiplicative.ofAdd (Scheme.ord_mul g.ne_zero h.ne_zero)
  have h := congrArg Multiplicative.toAdd (map_zpow φ (Units.mk0 f hf) n)
  rw [toAdd_zpow, smul_eq_mul] at h
  simpa [φ] using h

namespace SplitTorus

/-- The homomorphism that a map to the torus gives is evaluation of the characters. -/
theorem charactersEquiv_apply {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
    (W : Over (Spec (CommRingCat.of k))) (g : W ⟶ scheme k M)
    (χ : M) : (charactersEquiv M W g (.ofAdd χ) : Γ(W.left, ⊤)) =
      g.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom
        (AddMonoidAlgebra.single χ 1)) := by
  let := globalAlgebra W
  obtain ⟨f, rfl⟩ := (charactersEquiv M W).symm.surjective g
  rw [MulEquiv.apply_symm_apply]
  let φ := CommRingCat.ofHom (convEquiv k Γ(W.left, ⊤) f).ofConv.toRingHom
  refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom (AddMonoidAlgebra.single χ (1 : k)))
    (ΓSpecIso_inv_toSpecΓ_SpecMap (X := W.left) φ)).symm
  change _ = AddMonoidAlgebra.lift k Γ(W.left, ⊤) M _ (AddMonoidAlgebra.single χ 1)
  simp

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- The map to `𝔾_m` that an invertible function on `U` gives. -/
def functionMap (u : Γ(X.left, U)ˣ) : Over.mk (U.ι ≫ X.hom) ⟶ scheme k ℤ :=
  (charactersEquiv ℤ _).symm (zpowersHom _ (Units.map U.topIso.inv.hom.toMonoidHom u))

/-- The function that the character `χ` gives is the power `u ^ χ`. -/
theorem value_functionMap (u : Γ(X.left, U)ˣ) (χ : ℤ) :
    U.topIso.hom.hom ((functionMap u).left.appTop.hom
      ((Scheme.ΓSpecIso _).inv.hom (AddMonoidAlgebra.single χ 1))) = (u ^ χ : Γ(X.left, U)ˣ) := by
  refine (congrArg U.topIso.hom.hom (charactersEquiv_apply _ (functionMap u) χ).symm).trans ?_
  rw [functionMap, MulEquiv.apply_symm_apply]
  refine Eq.trans (b := ((Units.map U.topIso.hom.hom.toMonoidHom
    (Units.map U.topIso.inv.hom.toMonoidHom u ^ χ) : Γ(X.left, U)ˣ) : Γ(X.left, U))) rfl ?_
  rw [map_zpow]
  refine congrArg (fun v : Γ(X.left, U)ˣ => (v ^ χ : Γ(X.left, U)ˣ).1) (Units.ext ?_)
  exact congrArg (fun φ : Γ(X.left, U) ⟶ Γ(X.left, U) => φ.hom u) U.topIso.inv_hom_id

/-- The order of the function that the character `χ` gives. -/
theorem ord_functionMap [IsIntegral X.left] [IsLocallyNoetherian X.left] [Nonempty U.toScheme]
    (u : Γ(X.left, U)ˣ) (χ : ℤ) (x : X.left) :
    Scheme.ord (X.left.germToFunctionField U (U.topIso.hom.hom ((functionMap u).left.appTop.hom
      ((Scheme.ΓSpecIso _).inv.hom (AddMonoidAlgebra.single χ 1))))) x =
        χ * Scheme.ord (X.left.germToFunctionField U u) x := by
  have hu := (u.isUnit.map (X.left.germToFunctionField U).hom).ne_zero
  refine Eq.trans (congrArg (Scheme.ord · x) ((congrArg (X.left.germToFunctionField U)
    (value_functionMap u χ)).trans ?_)) (Scheme.ord_zpow hu x χ)
  exact (congrArg Units.val (map_zpow (Units.map
    (X.left.germToFunctionField U).hom.toMonoidHom) u χ)).trans (Units.val_zpow_eq_zpow_val _ _)

end SplitTorus

namespace TrivialisedTorsor

variable {B : Scheme.{u}} {X G : Over B} {W U : X.left.Opens}

/-- Restriction to a smaller open subset does not change the functions that a map gives. -/
theorem value_restrict (h : W ≤ U) (g : Over.mk (U.ι ≫ X.hom) ⟶ G) (f : Γ(G.left, ⊤)) :
    W.topIso.hom.hom ((openRestriction (𝟙 X)
        (show W ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from h) ≫ g).left.appTop.hom f) =
      X.left.presheaf.map (homOfLE h).op (U.topIso.hom.hom (g.left.appTop.hom f)) := by
  have h' : W ≤ (𝟙 X.left : X.left ⟶ X.left) ⁻¹ᵁ U := h
  have key : (Scheme.Hom.resLE (𝟙 X.left) U W h').appTop ≫ W.topIso.hom =
      U.topIso.hom ≫ X.left.presheaf.map (homOfLE h).op := by
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (U.topIso.hom ≫ ·) (Category.id_comp _)
  exact congrArg (fun φ : Γ(U.toScheme, ⊤) ⟶ Γ(X.left, W) => φ.hom (g.left.appTop.hom f)) key

/-- The unit section is a global frame of the trivial torsor, in which the trivialisation by a map
`g` to the group is `g` itself. -/
theorem exists_frame [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    [IsIntegral X.left] [Nonempty U.toScheme] (g : Over.mk (U.ι ≫ X.hom) ⟶ G) :
    let a := BeilinsonDrinfeldLineWitness.twist (openInclusion U) g
    ∃ (e : Over.mk ((⊤ : X.left.Opens).ι ≫ X.hom) ⟶ a.torsor.tot)
      (g' : Over.mk ((⊤ ⊓ U).ι ≫ X.hom) ⟶ G) (_ : Nonempty (⊤ ⊓ U : X.left.Opens).toScheme),
      e ≫ a.torsor.proj = openInclusion ⊤ ∧
      openRestriction (𝟙 X) (show ⊤ ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right) ≫ a.triv =
        lift (openRestriction (𝟙 X) (show ⊤ ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ ⊤ from inf_le_left) ≫ e)
          g' ≫ a.torsor.act ∧
      ∀ f, X.left.germToFunctionField (⊤ ⊓ U) ((⊤ ⊓ U).topIso.hom.hom (g'.left.appTop.hom f)) =
        X.left.germToFunctionField U (U.topIso.hom.hom (g.left.appTop.hom f)) := by
  have hne : Nonempty (⊤ ⊓ U : X.left.Opens).toScheme := by rwa [top_inf_eq U]
  refine ⟨lift (openInclusion ⊤) 1, openRestriction (𝟙 X)
    (show ⊤ ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right) ≫ g, hne, lift_fst _ _, ?_,
    fun f => ?_⟩
  · have hres := openRestriction_comp_inclusion (𝟙 X)
      (show ⊤ ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right)
    have htop := openRestriction_comp_inclusion (𝟙 X)
      (show ⊤ ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ ⊤ from inf_le_left)
    change _ ≫ lift (openInclusion U) g = lift (_ ≫ lift (openInclusion ⊤) 1) _ ≫
      lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
    apply CartesianMonoidalCategory.hom_ext
    · simp [hres, htop]
    · simp [MonObj.comp_mul, MonObj.comp_one]
  · exact (congrArg (X.left.germToFunctionField (⊤ ⊓ U)) (value_restrict inf_le_right g f)).trans
      (X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ _)

end TrivialisedTorsor

namespace PolynomialLine

/-- On the spectrum of a Dedekind domain a generator of a prime ideal vanishes there to order
one. -/
theorem ord_eq_one_of_asIdeal {A : Type u} [CommRing A] [IsDedekindDomain A] {f : A} (hf : f ≠ 0)
    {x : Spec (CommRingCat.of A)} (hx : x.asIdeal = Ideal.span {f})
    [Nonempty (⊤ : (Spec (CommRingCat.of A)).Opens)] :
    Scheme.ord ((Spec (CommRingCat.of A)).germToFunctionField ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)) x = 1 := by
  let Y := Spec (CommRingCat.of A)
  have hne : x.asIdeal ≠ ⊥ := by
    rw [hx, Ne, Ideal.span_singleton_eq_bot]
    exact hf
  let S := Y.presheaf.stalk x
  have : x.asIdeal.IsPrime := x.isPrime
  let : Algebra A S := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime S x.asIdeal := StructureSheaf.IsLocalization.to_stalk _ x
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CommRingCat.of A) hne S
  have hc : Order.coheight x = 1 := by
    have h := ringKrullDim_stalk_eq_coheight x
    rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField S)] at h
    exact_mod_cast h.symm
  have hirr : Irreducible (algebraMap A S f) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal S, hx, Ideal.map_span,
      Set.image_singleton]
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hc.le
  have h1 : Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f) =
      algebraMap S Y.functionField (algebraMap A S f) := by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y (U := ⊤) (x := x) trivial]
    rfl
  have h0 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv f ≠ 0 := fun h => hf (by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of A)).hom h)
  rw [Scheme.ord_eq_iff hc ((map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ _)).2 h0),
    Scheme.ordHom, h1, Ring.ordFrac_irreducible hirr]
  rfl

section Affine

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]

variable (A) in
/-- The spectrum of an algebra over `k`. -/
abbrev affine : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

instance [IsDomain A] : IsIntegral (affine k A).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of A)))

instance [IsNoetherianRing A] : IsLocallyNoetherian (affine k A).left :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of A)))

/-- The open part of the spectrum where a function does not vanish. -/
abbrev nonzero (f : A) : (affine k A).left.Opens :=
  (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)

/-- A function is invertible where it does not vanish. -/
def unit (f : A) : Γ((affine k A).left, nonzero k f)ˣ :=
  (RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of A)).toRingedSpace
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)).unit

/-- The trivial torsor under `𝔾_m`, trivialised by a function where it does not vanish. -/
abbrev functionTorsor (f : A) :
    TrivialisedTorsor (SplitTorus.scheme k ℤ) (openInclusion (nonzero k f)) :=
  BeilinsonDrinfeldLineWitness.twist (openInclusion (nonzero k f))
    (SplitTorus.functionMap (unit k f))

variable {k}

theorem mem_nonzero {f : A} {x : (affine k A).left} :
    x ∈ nonzero k f ↔ f ∉ PrimeSpectrum.asIdeal x := by
  rw [nonzero, show (Spec (CommRingCat.of A)).basicOpen _ = PrimeSpectrum.basicOpen f from
    basicOpen_eq_of_affine _]
  rfl

variable (k) in
theorem nonempty_nonzero [IsDomain A] {f : A} (hf : f ≠ 0) : Nonempty (nonzero k f).toScheme :=
  ⟨⟨(⊥ : PrimeSpectrum A), mem_nonzero.2 hf⟩⟩

end Affine

variable (k : Type) [Field k]

/-- The affine line. -/
abbrev line : Over (Spec (CommRingCat.of k)) := affine k (Polynomial k)

instance : QuasiCompact (line k).hom :=
  inferInstanceAs (QuasiCompact (Spec.map _))

instance : IsSeparated (line k).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

instance : SmoothOfRelativeDimension 1 (line k).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial Unit k) := by
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k Unit
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
      (.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k Unit)))

variable {k}

/-- The point `a` of the line. -/
def point (a : k) : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) <| by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
    ext c
    simp

/-- A polynomial vanishes at the point `a` if `a` is a root. -/
theorem mem_point {f : Polynomial k} {a : k} :
    f ∈ PrimeSpectrum.asIdeal ((point a).left (IsLocalRing.closedPoint k)) ↔ f.eval a = 0 := by
  change f.eval a ∈ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- **The order of a polynomial at a point** is the multiplicity of the root. -/
theorem ord_unit {f : Polynomial k} (hf : f ≠ 0) [Nonempty (nonzero k f).toScheme] (a : k) :
    Scheme.ord ((line k).left.germToFunctionField (nonzero k f) (unit k f))
      ((point a).left (IsLocalRing.closedPoint k)) = f.rootMultiplicity a := by
  let x := (point a).left (IsLocalRing.closedPoint k)
  have hne : Nonempty (⊤ : (Spec (CommRingCat.of (Polynomial k))).Opens) := ⟨⟨x, trivial⟩⟩
  let φ : Polynomial k →+* (line k).left.functionField :=
    ((line k).left.germToFunctionField ⊤).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom
  have hφ : Function.Injective φ := (Scheme.germToFunctionField_injective _ _).comp
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).symm.commRingCatIsoToRingEquiv.injective
  have hu {g : Polynomial k} (hg : Nonempty (nonzero k g).toScheme) :
      (line k).left.germToFunctionField (nonzero k g) (unit k g) = φ g :=
    (line k).left.presheaf.germ_res_apply (homOfLE le_top) _ _ _
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf a
  have hq0 : q ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hX := Polynomial.irreducible_X_sub_C a
  have h1 : Scheme.ord (φ (Polynomial.X - Polynomial.C a)) x = 1 := by
    have := PrincipalIdealRing.isMaximal_of_irreducible hX
    exact ord_eq_one_of_asIdeal hX.ne_zero (this.eq_of_le (PrimeSpectrum.isPrime _).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (mem_point.2 (by simp)))).symm
  have h0 : Scheme.ord (φ q) x = 0 := by
    have := nonempty_nonzero k hq0
    rw [← hu this]
    exact Scheme.ord_of_isUnit (unit k q).isUnit (mem_nonzero.2 fun h =>
      hd (Polynomial.dvd_iff_isRoot.2 (mem_point.1 h)))
  have hn := (map_ne_zero_iff φ hφ).2 hX.ne_zero
  have hp := Scheme.ord_zpow hn x (f.rootMultiplicity a)
  rw [zpow_natCast, h1, mul_one] at hp
  rw [hu inferInstance]
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, Scheme.ord_mul (pow_ne_zero _ hn) ((map_ne_zero_iff φ hφ).2 hq0)]
  exact (congrArg₂ (· + ·) hp h0).trans (add_zero _)

/-- In the global frame the characters of the trivialisation have at a point the order of the
polynomial, times the character. -/
theorem exists_frame {f : Polynomial k} (hf : f ≠ 0) (a : k) :
    ∃ (e : Over.mk ((⊤ : (line k).left.Opens).ι ≫ (line k).hom) ⟶ (functionTorsor k f).torsor.tot)
      (g : Over.mk ((⊤ ⊓ nonzero k f).ι ≫ (line k).hom) ⟶ SplitTorus.scheme k ℤ)
      (_ : Nonempty (⊤ ⊓ nonzero k f : (line k).left.Opens).toScheme),
      e ≫ (functionTorsor k f).torsor.proj = openInclusion ⊤ ∧
      openRestriction (𝟙 _)
          (show ⊤ ⊓ nonzero k f ≤ (𝟙 (line k) : line k ⟶ line k).left ⁻¹ᵁ nonzero k f
            from inf_le_right) ≫ (functionTorsor k f).triv =
        lift (openRestriction (𝟙 _)
          (show ⊤ ⊓ nonzero k f ≤ (𝟙 (line k) : line k ⟶ line k).left ⁻¹ᵁ ⊤
            from inf_le_left) ≫ e) g ≫ (functionTorsor k f).torsor.act ∧
      ∀ χ : ℤ, Scheme.ord ((line k).left.germToFunctionField (⊤ ⊓ nonzero k f)
        ((⊤ ⊓ nonzero k f).topIso.hom.hom (g.left.appTop.hom
          ((Scheme.ΓSpecIso _).inv.hom (AddMonoidAlgebra.single χ 1)))))
            ((point a).left (IsLocalRing.closedPoint k)) = χ * f.rootMultiplicity a := by
  have := nonempty_nonzero k hf
  obtain ⟨e, g, hne, he, ht, hv⟩ :=
    TrivialisedTorsor.exists_frame (SplitTorus.functionMap (unit k f))
  exact ⟨e, g, hne, he, ht, fun χ => (congrArg (Scheme.ord · _) (hv _)).trans
    ((SplitTorus.ord_functionMap (unit k f) χ _).trans (congrArg (χ * ·) (ord_unit hf a)))⟩

/-- Different elements are different points. -/
theorem point_injective : Function.Injective (point (k := k)) := fun a b h => by
  have ha := (mem_point (f := Polynomial.X - Polynomial.C a) (a := a)).2 (by simp)
  rw [h, mem_point] at ha
  simpa [sub_eq_zero, eq_comm] using ha

/-- The rational points of the line are the elements of the field. -/
theorem exists_eq_point (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) :
    ∃ a, p = point a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.left
  have hc (c : k) : φ.hom (Polynomial.C c) = c := by
    have h' : Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)) ≫ φ) = Spec.map (𝟙 _) :=
      (Spec.map_comp _ _).trans ((congrArg (· ≫ (line k).hom) hφ).trans
        ((Over.w p).trans (Spec.map_id _).symm))
    exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective h')
  refine ⟨φ.hom Polynomial.X, Over.OverMorphism.ext (hφ.symm.trans (congrArg Spec.map ?_))⟩
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · simpa using hc c
  · simp

/-- The affine plane. -/
abbrev plane (k : Type) [Field k] : Over (Spec (CommRingCat.of k)) :=
  affine k (Polynomial (Polynomial k))

/-- The rational points of the plane do not have codimension one. -/
theorem coheight_point_plane (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ plane k) :
    Order.coheight (p.left (IsLocalRing.closedPoint k)) ≠ 1 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.left
  let x : PrimeSpectrum (Polynomial (Polynomial k)) := p.left (IsLocalRing.closedPoint k)
  have hx (f) : f ∈ x.asIdeal ↔ φ.hom f = 0 := by
    have h : x = Spec.map φ (IsLocalRing.closedPoint k) := by rw [hφ]
    rw [h]
    change φ.hom f ∈ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  have hc (c : k) : φ.hom (Polynomial.C (Polynomial.C c)) = c := by
    have h' : Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (Polynomial k))) ≫ φ) =
        Spec.map (𝟙 _) := (Spec.map_comp _ _).trans ((congrArg (· ≫ (plane k).hom) hφ).trans
          ((Over.w p).trans (Spec.map_id _).symm))
    exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective h')
  let s : Polynomial (Polynomial k) :=
    Polynomial.X - Polynomial.C (Polynomial.C (φ.hom Polynomial.X))
  let t : Polynomial (Polynomial k) := Polynomial.C
    (Polynomial.X - Polynomial.C (φ.hom (Polynomial.C Polynomial.X)))
  have hs : (Ideal.span {s}).IsPrime :=
    (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero _)).2 (Polynomial.prime_X_sub_C _)
  have hlt : Ideal.span {s} < x.asIdeal := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 ((hx s).2 ?_)) fun h => ?_
    · simp [s, hc]
    · have ht : t ∈ x.asIdeal := (hx t).2 (by simp [t, hc])
      rw [← h, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot] at ht
      exact Polynomial.X_sub_C_ne_zero _ (by simpa [t] using ht)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hs0 : (⊥ : Ideal (Polynomial (Polynomial k))) < Ideal.span {s} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    exact Polynomial.X_sub_C_ne_zero _
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime hs0
  intro h
  rw [(idealHeight_eq_coheight (CommRingCat.of (Polynomial (Polynomial k))) x).trans h] at h1
  exact absurd (h0.trans ((ENat.add_le_add_iff_right ENat.one_ne_top).1
    (h1.trans (zero_add 1).ge))) (by simp)

end PolynomialLine

end AlgebraicGeometry
