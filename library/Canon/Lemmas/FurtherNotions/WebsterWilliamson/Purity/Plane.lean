import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.PuncturedPlane
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Restriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Twist.Scale
import Mathlib.Analysis.Convex.Contractible

/-!
# Purity at a point

On a space without reduced cohomology, let the complement of a fixed point have the cohomology of
the circle. Then the derived sections of the constant sheaf that are supported at this point are the
constant sheaf of the point in degree two, and the Frobenius map acts on it as on the first
cohomology of the complement. For the map `z ↦ z ^ 2` of the plane and the origin this is the number
`2`, the twist of the constant sheaf by one.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_support_constant_iso`: purity at a point.
* `FurtherNotions.WebsterWilliamson.nonempty_support_origin_iso`: purity in the plane.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Pretriangulated TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson
open WebsterWilliamson.FrobeniusSheaf hiding restriction restrict

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- If the right adjoint is fully faithful, the left adjoint inverts the transposes of
isomorphisms. -/
theorem isIso_map_of_eq_homEquiv {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) (h : IsIso adj.counit) {V V' T : C} {W : D} {f : V' ⟶ T} (a : V' ≅ V)
    (b : L.obj V ≅ W) (d : T ≅ R.obj W) (hf : f = a.hom ≫ adj.homEquiv _ _ b.hom ≫ d.inv) :
    IsIso (L.map f) := by
  have := isIso_map_of_homEquiv_symm adj h (f := adj.homEquiv _ _ b.hom) (by
    rw [Equiv.symm_apply_apply]
    infer_instance)
  rw [hf, L.map_comp, L.map_comp]
  infer_instance

section Support

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

attribute [local instance] directImagePlusCommShift

/-- On a space without reduced cohomology, the derived sections of a constant complex that are
supported at a point are the reduced cohomology of the complement, shifted by one. -/
theorem nonempty_supportPlus_point_iso [T2Space X] {Z : Closeds X} {x : X} (hZ : ∀ y ≠ x, y ∉ Z)
    {E N : DPlus R (TopCat.of PUnit.{u + 1})}
    (hX : IsIso ((directImageAdjunction R (toPoint X)).unit.app E))
    (hU : IsUnitCone (toPoint ((Opens.toTopCat X).obj Z.compl)) E N) :
    Nonempty (((supportPlus R Z).obj ((inverseImagePlus R (toPoint X)).obj E))⟦(1 : ℤ)⟧ ≅
      (directImagePlus R (pointMap x)).obj N) := by
  let q := toPoint X
  let F := (inverseImagePlus R q).obj E
  let C := ((supportPlus R Z).obj F)⟦(1 : ℤ)⟧
  obtain ⟨δ, hT⟩ := exists_triangle_supportPlusMap Z F
  have h₁ : IsConeOf ((directImageAdjunction R Z.compl.inclusion').unit.app F) C :=
    ⟨_, _, rot_of_distTriang _ hT⟩
  obtain ⟨i, hi⟩ := exists_unit_comp_iso ((directImageAdjunction R q).comp
    (directImageAdjunction R Z.compl.inclusion')) (directImageAdjunction R (toPoint _))
      (inverseImagePlusCompIso Z.compl.inclusion' q) E
  rw [Adjunction.comp_unit_app, Category.assoc] at hi
  obtain ⟨e⟩ := (h₁.map (directImagePlus R q)).nonempty_iso hU (@asIso _ _ _ _ _ hX).symm i
    ((@asIso _ _ _ _ _ hX).eq_inv_comp.2 hi)
  have := isIso_unit_pointMap (C := C) fun y hy ↦
    ((shiftFunctor _ (1 : ℤ)).map_isZero ((isZero_iff_stalkPlus _).2 fun _ ↦
      (hasStalksIn_supportPlus Z F y (hZ y hy)).of_iso ((pointStalkIso (R := R) y).app _))).of_iso
        (((inverseImagePlus R (pointMap y)).commShiftIso (1 : ℤ)).app _)
  let u := asIso ((directImageAdjunction R (pointMap x)).unit.app C)
  exact ⟨u ≪≫ (directImagePlus R (pointMap x)).mapIso
    ((directImagePlusSectionIso (i := pointMap x) (q := q) rfl).symm.app _ ≪≫
      (directImagePlus R q).mapIso u.symm ≪≫ e)⟩

end Support

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

variable {X : TopCat.{0}} {φ : X ⟶ X}

section Scale

/-- If the operator on the global sections of a sheaf is a scalar `r`, every map from the constant
sheaf is compatible with the Frobenius maps, if that of the constant sheaf is multiplied by `r`. -/
theorem exists_hom_scale_constant {F : FrobeniusSheaf φ} {r : ℂ}
    (hF : ((globalSections φ).obj F).str = r • 𝟙 _)
    (g : ((scale _ r).obj (constant φ)).V ⟶ F.V) :
    ∃ g' : (scale _ r).obj (constant φ) ⟶ F, g'.f = g := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ) isTerminalTop
  let Γ := ClassicalLanglands.globalSections ℂ X
  have h₁ (a : ℂ) : Γ.map (constant φ).str (adj.unit.app (ModuleCat.of ℂ ℂ) a) =
      adj.unit.app (ModuleCat.of ℂ ℂ) a := operator_constantSheafAdj_unit φ a
  have h₂ (v : Γ.obj F.V) : Γ.map F.str v = r • v := ConcreteCategory.congr_hom hF v
  have h₃ (a : ℂ) : Γ.map (((scale _ r).obj (constant φ)).str ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ).map g) (adj.unit.app (ModuleCat.of ℂ ℂ) a) =
        Γ.map (g ≫ F.str) (adj.unit.app (ModuleCat.of ℂ ℂ) a) := by
    rw [Functor.map_comp, Functor.map_comp]
    refine Eq.trans ?_ (h₂ (Γ.map g (adj.unit.app (ModuleCat.of ℂ ℂ) a))).symm
    refine Eq.trans ?_ ((Γ.map g).hom.map_smul r _)
    exact congrArg (Γ.map g) (congrArg (r • ·) (h₁ a))
  refine ⟨⟨g, (adj.homEquiv (ModuleCat.of ℂ ℂ) _).injective ?_⟩, rfl⟩
  exact (adj.homEquiv_unit _ _ _).trans ((ConcreteCategory.hom_ext _ _ h₃).trans
    (adj.homEquiv_unit _ _ _).symm)

variable (φ) in
/-- Without Frobenius maps, the constant sheaf with a multiple of its Frobenius map is the constant
sheaf. -/
theorem nonempty_forgetPlus_scale_constant_iso (r : ℂ) :
    Nonempty ((forgetPlus φ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
      ((scale _ r).obj (constant φ))) ≅ constantPlus ℂ X) := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  obtain ⟨c, -⟩ := exists_forgetPlus_constant_iso φ
  exact ⟨(singlePlusIso U).app ((scale _ r).obj (constant φ)) ≪≫
    (singlePlusIso U).symm.app (constant φ) ≪≫ c⟩

/-- The operator on the global sections of a sheaf is that on the hypercohomology of a complex that
is this sheaf in degree `t`. -/
theorem globalSections_str_eq_smul {t : ℤ} {E : DerivedCategory.Plus (FrobeniusSheaf φ)}
    {F : FrobeniusSheaf φ} (e : E ≅ ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦-t⟧) {r : ℂ}
    (h : (hypercohomologyOperator φ t).app E = r • 𝟙 _) :
    ((globalSections φ).obj F).str = r • 𝟙 _ :=
  app_eq_smul_of_mono (T := StatementNotions.EndofunctorCoalgebra.structureMap _)
    ((hypercohomology φ t).mapIso e ≪≫ hypercohomologySingleIso φ t F).inv inferInstance h

end Scale

section Point

/-- The inclusion of a point is a closed embedding if the points of the space are closed. -/
theorem isClosedEmbedding_pointMap [T1Space X] (x : X) : Topology.IsClosedEmbedding (pointMap x) :=
  .of_continuous_injective_isClosedMap continuous_const (fun _ _ _ ↦ rfl)
    fun s _ ↦ (s.toFinite.image _).isClosed

/-- The constant sheaf of a closed point is a sheaf in degree zero. -/
theorem exists_directImage_pointMap_iso [T1Space X] (x : X) :
    ∃ B, Nonempty ((directImagePlus ℂ (pointMap x)).obj (constantPlus ℂ (TopCat.of PUnit.{1})) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj B) := by
  have := pushforward_preservesFiniteColimits (R := ℂ) (isClosedEmbedding_pointMap x)
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ)
    (pointMap x)).rightAdjoint_preservesLimits.{0, 0}
  exact ⟨_, ⟨(directImagePlus ℂ (pointMap x)).mapIso
    ((inverseImagePlusIdIso ℂ _).app (pointPlus ℂ)) ≪≫
      (Functor.rightDerivedPlusIsoOfExact _).app _ ≪≫ (singlePlusIso _).app _⟩⟩

variable (Z : InvariantClosed φ)

attribute [local instance] directImagePlusCommShift in
/-- On a space without reduced cohomology, let the complement of a point have the cohomology of the
circle. Then the derived sections of the constant sheaf that are supported at the point are the
constant sheaf of the point in degree two, without Frobenius maps. -/
theorem nonempty_forget_support_constant_iso [T2Space X] {x : X} (hZ : ∀ y ≠ x, y ∉ Z.1)
    (hX : IsIso (directImageAdjunction ℂ (toPoint X)).unit)
    (hU : IsUnitCone (toPoint ((Opens.toTopCat X).obj Z.1.compl))
      (constantPlus ℂ (TopCat.of PUnit.{1})) ((constantPlus ℂ (TopCat.of PUnit.{1}))⟦(-1 : ℤ)⟧)) :
    Nonempty ((forgetPlus φ).obj
      ((((kernel (FrobeniusSheaf.restriction Z.compl)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) ≅
          (directImagePlus ℂ (pointMap x)).obj (constantPlus ℂ (TopCat.of PUnit.{1}))) := by
  let S := shiftFunctor (DPlus ℂ X) (1 : ℤ)
  obtain ⟨i, -⟩ := exists_forget_supportMap Z
  obtain ⟨c, -⟩ := exists_forgetPlus_constant_iso φ
  obtain ⟨e⟩ := nonempty_supportPlus_point_iso hZ inferInstance hU
  exact ⟨((forgetPlus φ).commShiftIso (1 : ℤ)).app _ ≪≫
    S.mapIso (((forgetPlus φ).commShiftIso (1 : ℤ)).app _ ≪≫ S.mapIso (i.app _ ≪≫
      (supportPlus ℂ Z.1).mapIso (c ≪≫ (pullConstantIso (toPoint X)).symm)) ≪≫ e) ≪≫
    ((directImagePlus ℂ (pointMap x)).commShiftIso (1 : ℤ)).symm.app _ ≪≫
      (directImagePlus ℂ (pointMap x)).mapIso
        ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel 1)).app _)⟩

/-- Let a sheaf with a Frobenius map be the constant sheaf of a closed point, and let the operator
on its global sections be a scalar `r`. Then it is the restriction to this point of the constant
sheaf with its Frobenius map multiplied by `r`. -/
theorem nonempty_single_point_iso [T2Space X] {x : X} (hZ : ∀ y, y ∈ Z.1 ↔ y = x)
    {F : FrobeniusSheaf φ}
    (e : (forgetPlus φ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (directImagePlus ℂ (pointMap x)).obj (constantPlus ℂ (TopCat.of PUnit.{1}))) {r : ℂ}
    (hF : ((globalSections φ).obj F).str = r • 𝟙 _) :
    Nonempty ((FrobeniusSheaf.restrict Z.toSet).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((scale _ r).obj (constant φ))) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj F) := by
  let b := pullConstantIso (k := ℂ) (pointMap x)
  obtain ⟨a⟩ := nonempty_forgetPlus_scale_constant_iso φ r
  obtain ⟨g₀, hg₀⟩ := exists_mapDerivedPlus_single_eq (Endofunctor.Coalgebra.forget _)
    (a.hom ≫ (directImageAdjunction ℂ (pointMap x)).homEquiv _ _ b.hom ≫ e.inv)
  obtain ⟨g, hg⟩ := exists_hom_scale_constant hF g₀
  have h := isIso_map_of_eq_homEquiv _
    (isIso_counit_of_isClosedEmbedding (isClosedEmbedding_pointMap x)) a b e (hg₀ g hg)
  refine nonempty_restrict_iso Z ((DerivedCategory.Plus.singleFunctor _ 0).map g) (fun y hy ↦ ?_)
    fun y hy ↦ ?_
  · exact (hasStalksIn_directImagePlus (pointMap x) Z.1 (fun _ h ↦ (h ((hZ x).2 rfl)).elim) y
      hy).of_iso ((stalkPlus ℂ y).mapIso e)
  · obtain rfl := (hZ y).1 hy
    exact (NatIso.isIso_map_iff (pointStalkIso (R := ℂ) y) _).1
      (Functor.map_isIso (stalkPlus ℂ (X := TopCat.of PUnit.{1}) PUnit.unit) _)

/-- **Purity at a point.** Let a space have no reduced cohomology, let the complement of a closed
point that is its own preimage have the cohomology of the circle, and let the map multiply the
classes of degree `d` of the complement by `r ^ d`. Then the derived sections of the constant sheaf
that are supported at the point are its restriction to the point in degree two, with the Frobenius
map multiplied by `r`. -/
theorem nonempty_support_constant_iso [T2Space X] {x : X} (hZ : ∀ y, y ∈ Z.1 ↔ y = x)
    (hX : IsIso (directImageAdjunction ℂ (toPoint X)).unit)
    [Nonempty ((Opens.toTopCat X).obj Z.1.compl)]
    (hU : IsUnitCone (toPoint ((Opens.toTopCat X).obj Z.1.compl))
      (constantPlus ℂ (TopCat.of PUnit.{1})) ((constantPlus ℂ (TopCat.of PUnit.{1}))⟦(-1 : ℤ)⟧))
    (hU' : ∀ b : CohomologyClass ℂ ((Opens.toTopCat X).obj Z.1.compl) 0,
      ∃ c : ℂ, c • oneClass ℂ _ = b)
    {r : ℂ} (hr : ∀ (d : ℤ) (a : CohomologyClass ℂ ((Opens.toTopCat X).obj Z.1.compl) d),
      pullClass (complMap Z) a = r ^ d • a) :
    Nonempty ((kernel (FrobeniusSheaf.restriction Z.compl)).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) ≅
        ((FrobeniusSheaf.restrict Z.toSet).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((scale _ r).obj (constant φ))))⟦(-2 : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_forget_support_constant_iso Z (fun y hy h ↦ hy ((hZ y).1 h)) hX hU
  obtain ⟨B, ⟨e'⟩⟩ := exists_directImage_pointMap_iso x
  obtain ⟨F, ⟨f⟩⟩ := exists_iso_single_of_mapDerivedPlus (Endofunctor.Coalgebra.forget _) (e ≪≫ e')
  have h₁ := hypercohomologyOperator_of_isConeOf (isConeOf_constantDirectPlus Z hU')
    (hypercohomologyOperator_directPlus_constant _ (complMap_comp Z) hr hU' 1) (by
      obtain ⟨c, -⟩ := exists_forgetPlus_constant_shift_iso φ 1
      exact (isZero_hypercohomologyPlus_constant hX (by decide)).of_iso
        ((hypercohomologyPlus X 1).mapIso c))
  have h₂ := globalSections_str_eq_smul (t := 1)
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).symm.app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso f) h₁
  rw [zpow_one] at h₂
  obtain ⟨k⟩ := nonempty_single_point_iso Z hZ ((forgetPlus φ).mapIso f.symm ≪≫ e) h₂
  exact ⟨(shiftFunctorCompIsoId _ (2 : ℤ) (-2) (add_neg_cancel 2)).symm.app _ ≪≫
    (shiftFunctor _ (-2 : ℤ)).mapIso
      ((shiftFunctorAdd' _ (1 : ℤ) 1 2 one_add_one_eq_two).app _ ≪≫ f ≪≫ k.symm)⟩

end Point

section Twist

/-- To multiply a Frobenius map by two numbers is to multiply it by their product. -/
def scaleScaleIso {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (F : C ⥤ C)
    (c d : ℂ) (V : Endofunctor.Coalgebra F) :
    (scale F c).obj ((scale F d).obj V) ≅ (scale F (d * c)).obj V :=
  Endofunctor.Coalgebra.isoMk (Iso.refl V.V) (by
    change ((V.str ≫ (d • 𝟙 (F.obj V.V))) ≫ (c • 𝟙 (F.obj V.V))) ≫ F.map (𝟙 V.V) =
      𝟙 V.V ≫ V.str ≫ ((d * c) • 𝟙 _)
    simp [smul_smul, mul_comm])

/-- If the derived sections of the constant sheaf that are supported in a closed subset are its
restriction to the subset in degree two, with the Frobenius map multiplied by `2`, the same is true
for the twisted constant sheaves. -/
theorem nonempty_support_twistedConstant_iso (Z : InvariantClosed φ)
    (h : Nonempty ((kernel (FrobeniusSheaf.restriction Z.compl)).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)) ≅
        ((FrobeniusSheaf.restrict Z.toSet).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((scale _ 2).obj (constant φ))))⟦(-2 : ℤ)⟧)) (m : ℤ) :
    Nonempty ((kernel (FrobeniusSheaf.restriction Z.compl)).rightDerivedFunctorPlus.obj
      (twistedConstant φ m) ≅ (FrobeniusSheaf.restrict Z.toSet).rightDerivedFunctorPlus.obj
        (twistedConstant φ (m - 2))) := by
  obtain ⟨e⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ, (c : ℂ) = (√2 ^ (-m) : ℝ) :=
    ⟨Units.mk0 _ (Complex.ofReal_ne_zero.2 (zpow_pos (Real.sqrt_pos.2 two_pos) _).ne'), rfl⟩
  have hc' : 2 * (c : ℂ) = (√2 ^ (-(m - 2)) : ℝ) := by
    rw [hc, neg_sub, sub_eq_add_neg, zpow_add₀ (Real.sqrt_pos.2 two_pos).ne', zpow_ofNat,
      Real.sq_sqrt zero_le_two, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let T := scale (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ) c
  let S := DerivedCategory.Plus.singleFunctor (FrobeniusSheaf φ) 0
  obtain ⟨g⟩ := nonempty_support_twist_iso c m Z (S.obj (constant φ))
  obtain ⟨g'⟩ := nonempty_restrict_twist_iso c (m - 2) Z (S.obj ((scale _ 2).obj (constant φ)))
  rw [twistedConstant, twistedConstant, ← hc, ← hc']
  exact ⟨Functor.mapIso _ ((shiftFunctor _ m).mapIso ((singlePlusIso T).symm.app _)) ≪≫ g ≪≫
    (shiftFunctor _ m).mapIso (T.mapDerivedPlus.mapIso e ≪≫
      (T.mapDerivedPlus.commShiftIso (-2 : ℤ)).app _) ≪≫
    (shiftFunctorAdd' _ (-2 : ℤ) m (m - 2) (neg_add_eq_sub 2 m)).symm.app _ ≪≫ g'.symm ≪≫
      Functor.mapIso _ ((shiftFunctor _ (m - 2)).mapIso ((singlePlusIso T).app _ ≪≫
        S.mapIso (scaleScaleIso _ _ _ _)))⟩

/-- **Purity in the plane.** For the map `z ↦ z ^ 2` of the plane, the derived sections of the
constant sheaf, shifted by `m` and twisted by `m / 2`, that are supported at the origin are the
restriction to the origin of the constant sheaf, shifted by `m - 2` and twisted by `m / 2 - 1`. -/
theorem nonempty_support_origin_iso (m : ℤ) :
    Nonempty ((kernel (FrobeniusSheaf.restriction origin.compl)).rightDerivedFunctorPlus.obj
      (twistedConstant squareMap m) ≅
        (FrobeniusSheaf.restrict origin.toSet).rightDerivedFunctorPlus.obj
          (twistedConstant squareMap (m - 2))) :=
  nonempty_support_twistedConstant_iso origin (nonempty_support_constant_iso origin (x := (0 : ℂ))
    (fun _ ↦ Iff.rfl) isIso_unit_toPoint (isUnitCone_puncturedPlane _)
      exists_smul_oneClass_puncturedPlane pullClass_complMap_origin) m

end Twist

end FurtherNotions.WebsterWilliamson
