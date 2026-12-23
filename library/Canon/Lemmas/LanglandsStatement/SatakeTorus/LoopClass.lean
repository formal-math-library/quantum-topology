import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# The loop class of a trivialised torus torsor at a rational point

If near a rational point `p` of a curve a trivialised torsor under a torus has a section `e` with
the trivialisation equal to `e g`, and `χ(g)` has order `⟨l, χ⟩` at `p`, then on the punctured
disc at `p` the section `e` is the trivialisation times the expansion of `g⁻¹`, so the point of
the affine Grassmannian of the torsor at `p` is `t^{-l}`.

## Main results

* `LanglandsStatement.hasLoopClassAt_of_hasCoefficientAt`: the loop class.
* `LanglandsStatement.hasLoopClassAt_of_hasCoefficientAt_of_smooth`: the same on a smooth curve.
* `LanglandsStatement.eq_cocharacterPoint_of_hasLoopClassAt`: there is no other loop class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The loop map turns products of loops into products of maps. -/
theorem loopMap_mul (g g' : LoopGroup k (AddMonoidAlgebra k M) k) :
    loopMap (g * g') = loopMap g * loopMap g' :=
  map_mul (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k))
    g.val g'.val

/-- Every map from the punctured disc to the torus is a loop. -/
theorem exists_loopMap_eq (h : puncturedDiscOver k k ⟶ torusScheme k M) :
    ∃ g : LoopGroup k (AddMonoidAlgebra k M) k, loopMap g = h :=
  ⟨Units.map (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M)
    (T := LaurentSeries k)).symm.toMonoidHom (toUnits h), MulEquiv.apply_symm_apply _ _⟩

/-- The value of a loop at a character is read on its map. -/
theorem charactersEval_eq_appTop (g : LoopGroup k (AddMonoidAlgebra k M) k) (χ : M) :
    (HopfAlgebra.charactersEval k M (LaurentSeries k) g (Multiplicative.ofAdd χ) :
        LaurentSeries k) =
      (Scheme.ΓSpecIso _).hom ((loopMap g).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.single χ 1))) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.val.ofConv.toRingHom)
  have h' := congrArg (fun φ : _ ⟶ CommRingCat.of (LaurentSeries k) =>
    φ ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.single χ 1))) h
  refine Eq.trans ?_ h'.symm
  change g.val.ofConv (AddMonoidAlgebra.single χ 1) = g.val.ofConv
    (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).hom) (AddMonoidAlgebra.single χ 1))
  rw [Iso.inv_hom_id]
  rfl

/-- For a field the degree of a non-zero Laurent series is its order. -/
theorem degreeAt_eq_order {f : LaurentSeries k} (hf : f ≠ 0) (p : PrimeSpectrum k) :
    LaurentSeries.degreeAt f p = f.order :=
  LaurentSeries.degreeAt_eq
    (fun i hi => by rw [HahnSeries.coeff_eq_zero_of_lt_order hi]; exact zero_mem _)
    (fun h => HahnSeries.coeff_order_eq_zero.not.2 hf
      ((Submodule.mem_bot k).1 ((Ideal.eq_bot_of_prime p.asIdeal).le h)))

variable [Module.Free ℤ M] [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))}
  [IsIntegral X.left] [IsLocallyNoetherian X.left] {U : X.left.Opens}

/-- The loop given by a function to the torus near `p` has the orders of its characters as
degrees, so its inverse is in the class of `t^{-l}`. -/
theorem ofMul_ofLoop_inv_eq_cocharacterPoint
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage p))]
    {t : X.left.presheaf.stalk (ratPointImage p)} (ht : IsUniformizerAt p t)
    {W : X.left.Opens} [Nonempty W] {qW : puncturedDiscOver k k ⟶ Over.mk (W.ι ≫ X.hom)}
    (hval : ∀ b : Γ(X.left, W), (Scheme.ΓSpecIso _).hom (qW.left.appTop (W.topIso.inv b)) =
      ht.laurentExpansion (X.left.germToFunctionField W b))
    {g : Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M} {γ : LoopGroup k (AddMonoidAlgebra k M) k}
    (hγ : loopMap γ = qW ≫ g) {l : M →+ ℤ}
    (hord : ∀ χ : M, Scheme.ord (X.left.germToFunctionField W (characterValue g χ))
      (ratPointImage p) = l χ) :
    Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k γ⁻¹) =
      cocharacterPoint k (-l) := by
  refine Additive.toMul.injective ((torusCosetEquiv k M k).injective
    (LocallyConstant.ext fun q => AddMonoidHom.ext fun χ => ?_))
  rw [torusCosetEquiv_cocharacterPoint, toMul_ofMul, torusCosetEquiv_ofLoop, map_inv,
    MonoidHom.inv_apply, LaurentSeries.degreeAt_inv, AddMonoidHom.neg_apply,
    degreeAt_eq_order (Units.ne_zero _), neg_inj, charactersEval_eq_appTop, hγ]
  have hunit : (HopfAlgebra.charactersEval k M (LaurentSeries k) γ (Multiplicative.ofAdd χ) :
      LaurentSeries k) = ht.laurentExpansion
        (X.left.germToFunctionField W (characterValue g χ)) := by
    rw [charactersEval_eq_appTop, hγ, ← hval]
    change (Scheme.ΓSpecIso _).hom (qW.left.appTop (g.left.appTop _)) =
      (Scheme.ΓSpecIso _).hom (qW.left.appTop ((W.topIso.hom ≫ W.topIso.inv)
        (g.left.appTop _)))
    rw [Iso.hom_inv_id]
    rfl
  rw [charactersEval_eq_appTop, hγ] at hunit
  rw [hunit, ht.order_laurentExpansion, hord]
  intro h0
  refine (HopfAlgebra.charactersEval k M (LaurentSeries k) γ (Multiplicative.ofAdd χ)).ne_zero ?_
  rw [charactersEval_eq_appTop, hγ, hunit, h0, map_zero]

/-- **The loop class of a trivialised torsor**: coefficient `l` at `p` gives the point `t^{-l}`. -/
theorem hasLoopClassAt_of_hasCoefficientAt
    {a : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage p))] {l : M →+ ℤ}
    (h : HasCoefficientAt a (ratPointImage p) l) :
    HasLoopClassAt a p (cocharacterPoint k (-l)) := by
  obtain ⟨V, e, g, hne, hpV, he, htriv, hord⟩ := h
  obtain ⟨t, ht⟩ := exists_isUniformizerAt p
  have : Nonempty (V ⊓ U : X.left.Opens) := hne
  obtain ⟨d, hd⟩ := ht.exists_disc_lift hpV
  obtain ⟨qW, hqW, hval⟩ := ht.exists_puncturedDisc_lift (V ⊓ U)
  let rV := openRestriction (𝟙 X)
    (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V from inf_le_left)
  let rU := openRestriction (𝟙 X)
    (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right)
  have hV : puncturedDiscInclusion k k ≫ d = qW ≫ rV := hom_ext_openInclusion (by
    rw [Category.assoc, Category.assoc, openRestriction_comp_inclusion, Category.comp_id]
    exact (congrArg (puncturedDiscInclusion k k ≫ ·) hd).trans hqW.symm)
  obtain ⟨γ, hγ⟩ := exists_loopMap_eq (qW ≫ g)
  refine ⟨t, ht, d ≫ e, qW ≫ rU, γ⁻¹, by rw [Category.assoc, he]; exact hd, ?_, ?_, ?_⟩
  · rw [Category.assoc, openRestriction_comp_inclusion, Category.comp_id]
    exact hqW
  · have htq : (qW ≫ rU) ≫ a.triv = lift ((qW ≫ rV) ≫ e) (loopMap γ) ≫ a.torsor.act := by
      rw [Category.assoc, htriv, ← Category.assoc qW, comp_lift, ← hγ, Category.assoc]
    rw [htq, ← GrpObj.RightAction.act_mul, ← loopMap_mul, mul_inv_cancel]
    rw [show loopMap (1 : LoopGroup k (AddMonoidAlgebra k M) k) = 1 from
      map_one (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k)),
      GrpObj.RightAction.act_one_point, ← Category.assoc, hV]
  · exact ofMul_ofLoop_inv_eq_cocharacterPoint ht hval hγ hord

/-- **A trivialised torsor has one loop class at a point**: if its coefficient there is `l`, the
class is `t^{-l}` whatever the uniformiser, the section on the disc and the loop. -/
theorem eq_cocharacterPoint_of_hasLoopClassAt
    {a : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage p))] {l : M →+ ℤ}
    (h : HasCoefficientAt a (ratPointImage p) l) {y : TorusGrassmannianPoints k M}
    (hy : HasLoopClassAt a p y) : y = cocharacterPoint k (-l) := by
  obtain ⟨V, e₀, g₀, hne, hpV, he₀, htriv, hord⟩ := h
  obtain ⟨t, ht, e, q, g, he, hq, hge, rfl⟩ := hy
  have : Nonempty (V ⊓ U : X.left.Opens) := hne
  obtain ⟨d, hd⟩ := ht.exists_disc_lift hpV
  obtain ⟨qW, hqW, hval⟩ := ht.exists_puncturedDisc_lift (V ⊓ U)
  let rV := openRestriction (𝟙 X)
    (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V from inf_le_left)
  let rU := openRestriction (𝟙 X)
    (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right)
  have hV : puncturedDiscInclusion k k ≫ d = qW ≫ rV := hom_ext_openInclusion (by
    rw [Category.assoc, Category.assoc, openRestriction_comp_inclusion, Category.comp_id]
    exact (congrArg (puncturedDiscInclusion k k ≫ ·) hd).trans hqW.symm)
  have hU : q = qW ≫ rU := hom_ext_openInclusion (by
    rw [Category.assoc, openRestriction_comp_inclusion, Category.comp_id]
    exact hq.trans hqW.symm)
  obtain ⟨γ, hγ⟩ := exists_loopMap_eq (qW ≫ g₀)
  have hpp : e ≫ a.torsor.proj = (d ≫ e₀) ≫ a.torsor.proj := by
    rw [he, Category.assoc, he₀]
    exact hd.symm
  let x := a.torsor.isPullback.lift e (d ≫ e₀) hpp
  let f : discOver k k ⟶ torusScheme k M := x ≫ snd a.torsor.tot (torusScheme k M)
  have hx : lift (d ≫ e₀) f ≫ a.torsor.act = e := by
    have h1 : lift (d ≫ e₀) f = x :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [x]) (by simp [f])
    rw [h1]
    exact a.torsor.isPullback.lift_fst _ _ _
  have hprod : puncturedDiscInclusion k k ≫ f = loopMap (γ * g) := by
    have h1 : lift ((qW ≫ rV) ≫ e₀) (puncturedDiscInclusion k k ≫ f) ≫ a.torsor.act =
        lift ((qW ≫ rV) ≫ e₀) (loopMap (γ * g)) ≫ a.torsor.act := by
      rw [← hV, loopMap_mul, GrpObj.RightAction.act_mul, Category.assoc, ← comp_lift_assoc, hx,
        hge, hU]
      refine congrArg (fun v => lift v (loopMap g) ≫ a.torsor.act) ?_
      rw [Category.assoc, htriv, ← Category.assoc qW, comp_lift, ← hγ]
      refine congrArg (fun v => lift v (loopMap γ) ≫ a.torsor.act) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₀) hV.symm).trans (Category.assoc _ _ _))
    simpa using congrArg (· ≫ snd _ _) (a.torsor.isPullback.hom_ext h1 (by simp))
  let u : WithConv (AddMonoidAlgebra k M →ₐ[k] PowerSeries k) :=
    (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := PowerSeries k)).symm f
  have hu : (γ * g).val =
      WithConv.toConv ((LaurentSeries.ofPowerSeriesAlgHom k k).comp u.ofConv) := by
    apply (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k)).injective
    refine hprod.symm.trans ?_
    have hf : Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := PowerSeries k) u = f :=
      MulEquiv.apply_symm_apply _ _
    rw [← hf]
    apply Over.OverMorphism.ext
    exact (Spec.map_comp _ _).symm
  have hclass : AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k γ⁻¹ =
      AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k g :=
    QuotientGroup.eq.2 (by
      rw [inv_inv]
      exact ⟨Units.map (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M)
        (T := PowerSeries k)).symm.toMonoidHom (toUnits f), Units.ext hu.symm⟩)
  rw [← hclass]
  exact ofMul_ofLoop_inv_eq_cocharacterPoint ht hval hγ hord

/-- The loop class on a smooth separated curve. -/
theorem hasLoopClassAt_of_hasCoefficientAt_of_smooth [IsAlgClosed k]
    [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] {a : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {l : M →+ ℤ}
    (h : HasCoefficientAt a (ratPointImage p) l) :
    HasLoopClassAt a p (cocharacterPoint k (-l)) :=
  have := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom
    (isClosed_singleton_ratPointImage p)
  hasLoopClassAt_of_hasCoefficientAt h

end LanglandsStatement
