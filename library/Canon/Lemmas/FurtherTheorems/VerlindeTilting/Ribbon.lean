/-
The equivalence of the Verlinde category of quantum `sl₂` with the category of the quantum group of
type `A₁` carries the braiding and the twist to those of the R-matrix.
-/
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.QuantumGroupCategory
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.RMatrix
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.TwistCompare
import Canon.Lemmas.QuantumSl2.TiltingTwistWeyl
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.Tilting.RankOneRMatrix
import Canon.Lemmas.Tilting.Ribbon.QuantumGroup
import Canon.TensorCat.RibbonEquivalence

/-!
# The Verlinde category as a ribbon category

Let `k` be a field of characteristic zero and `s` a unit of `k`.  The category
`QuantumSl2.VerlindeCat s` has a braiding and a twist, given by matrices.  On the category
`Tilting.quantumGroupCategory C (s ^ D)` of a quantum group, with `D` the determinant of the Cartan
matrix, `Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ` says that a braiding and a twist `θ`
are those of the R-matrix.

* `FurtherTheorems.VerlindeTilting.isRibbonEquivalent_quantumGroupCategory`: for the type `A₁`, where
  `D = 2`, the two categories are ribbon equivalent.

The braidings agree by the formula of the R-matrix on weight vectors
(`FurtherTheorems.VerlindeTilting.verlindeFunctor_braided`).  Twists that correspond on the fundamental
module correspond everywhere, since its tensor powers generate
(`FurtherTheorems.VerlindeTilting.preservesTwist_of_std`); on that module both are the scalar `s ^ 3`.
-/

namespace FurtherTheorems.VerlindeTilting

open QuantumGroup QuantumSl2 LusztigModule CategoryTheory MonoidalCategory Tilting

universe u

variable {k : Type u} [Field k] {s : kˣ}

section Twist

/-- The fundamental module as a tilting module given by matrices. -/
noncomputable def stdObj (q : kˣ) : TiltingCat q :=
  ⟨LusztigModule.std q, isTilting_std⟩

/-- The twist of the fundamental module is the scalar `s ^ 3`. -/
theorem twist_stdObj :
    (VerlindeCat.twist s).hom.app ((VerlindeCat.functor s).obj (stdObj (s ^ 2))) =
      (s : k) ^ 3 • 𝟙 ((VerlindeCat.functor s).obj (stdObj (s ^ 2))) := by
  have h : (TiltingCat.twist s).hom.app (stdObj (s ^ 2)) = (s : k) ^ 3 • 𝟙 (stdObj (s ^ 2)) := by
    apply (TiltingCat.toFundamental (s ^ 2)).map_injective
    have h1 : (TiltingCat.toFundamental (s ^ 2)).map ((s : k) ^ 3 • 𝟙 (stdObj (s ^ 2))) =
        (s : k) ^ 3 • 𝟙 (FundamentalCat.fundamental (s ^ 2)) :=
      ((TiltingCat.toFundamental (s ^ 2)).map_smul _ _).trans
        (congrArg _ ((TiltingCat.toFundamental (s ^ 2)).map_id _))
    exact (FundamentalCat.twist_hom_app_fundamental s).trans h1.symm
  exact (congrArg (tiltingNegligibleIdeal s).quotientFunctor.map h).trans
    (((tiltingNegligibleIdeal s).quotientFunctor.map_smul _ _).trans
      (congrArg _ ((tiltingNegligibleIdeal s).quotientFunctor.map_id _)))

/-- A braided additive functor from the Verlinde category carries its twist to every twist of the
target to which it carries the twist of the fundamental module. -/
theorem preservesTwist_of_std {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive D] (F : VerlindeCat (k := k) s ⥤ D) [F.Braided] [F.Additive] {θ : 𝟭 D ≅ 𝟭 D}
    (hθ : TensorCat.IsTwist θ)
    (h0 : F.map ((VerlindeCat.twist s).hom.app ((VerlindeCat.functor s).obj (stdObj (s ^ 2)))) =
      θ.hom.app (F.obj ((VerlindeCat.functor s).obj (stdObj (s ^ 2))))) :
    TensorCat.PreservesTwist F (VerlindeCat.twist s) θ := by
  have hV : TensorCat.IsTwist (VerlindeCat.twist (k := k) s) := (VerlindeCat s).2.2.2.2.1
  have h2 : ∀ n : ℕ, F.map ((VerlindeCat.twist s).hom.app ((VerlindeCat.functor s).obj
        ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) n, isTilting_tensorPow (s ^ 2) n⟩)) =
      θ.hom.app (F.obj ((VerlindeCat.functor s).obj
        ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) n, isTilting_tensorPow (s ^ 2) n⟩)) := by
    intro n
    induction n with
    | zero => exact map_twist_unit F hV hθ
    | succ n ih =>
      have h3 : ∀ Z, Z = (VerlindeCat.functor s).obj (stdObj (s ^ 2)) ⊗ (VerlindeCat.functor s).obj
          ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) n, isTilting_tensorPow (s ^ 2) n⟩ →
          F.map ((VerlindeCat.twist s).hom.app Z) = θ.hom.app (F.obj Z) := by
        rintro _ rfl
        exact map_twist_tensor F hV hθ h0 ih
      exact h3 _ rfl
  rintro ⟨X, J, _, a, i, p, hip⟩
  let T (j : J) : TiltingCat (s ^ 2) :=
    ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) (a j), isTilting_tensorPow (s ^ 2) (a j)⟩
  let X' : TiltingCat (s ^ 2) := ⟨X, J, inferInstance, a, i, p, hip⟩
  let i' (j : J) : X' ⟶ T j := ObjectProperty.homMk (i j)
  let p' (j : J) : T j ⟶ X' := ObjectProperty.homMk (p j)
  have h3 : ∑ j, i' j ≫ p' j = 𝟙 X' :=
    (QuantumSl2.IsTilting (s ^ 2)).ι.map_injective ((Functor.map_sum _ _ _).trans hip)
  have h4 := ((tiltingNegligibleIdeal s).quotientFunctor.map_sum _ _).symm.trans
    ((congrArg (tiltingNegligibleIdeal s).quotientFunctor.map h3).trans
      ((tiltingNegligibleIdeal s).quotientFunctor.map_id _))
  exact map_twist_of_sum_eq_id F (fun j => (VerlindeCat.functor s).map (i' j))
    (fun j => (VerlindeCat.functor s).map (p' j)) h4 fun j => h2 (a j)

end Twist

variable [Algebra ℚ k]

/-- The functor from matrices to representations carries the braiding of two tilting modules to the
homomorphism of the R-matrix. -/
theorem tensorIso_comp_hom_braiding (X Y : TiltingCat (s ^ 2))
    {c : (coordRep X ⊗ coordRep Y : Hopf.FDRep k (LusztigForm (s ^ 2))) ⟶
      coordRep Y ⊗ coordRep X} (hc : IsRMatrix s (coordRep X) (coordRep Y) c) :
    (tensorIso X Y).hom ≫ (isRealization (X ⊗ Y)).hom (isRealization (Y ⊗ X)) (β_ X Y).hom.hom =
      c ≫ (tensorIso Y X).hom := by
  rw [hc.eq_hom (isRealization X) (isRealization Y) X.property.isGenuine Y.property.isGenuine
    (f := (β_ X Y).hom.hom) rfl, tensorIso, tensorIso, isoOfIso, isoOfIso,
    ← IsRealization.hom_comp, ← IsRealization.hom_comp]
  exact congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- A braiding of the category of the quantum group of type `A₁` at `ζ` is *that of the R-matrix*
when it consists of the classes of homomorphisms that act on weight vectors by the formula of the
R-matrix. -/
def IsRMatrixBraiding (s ζ : kˣ)
    (b : BraidedCategory (quantumGroupCategory (CartanDatum.typeA 1) ζ)) : Prop :=
  ∀ X Y : (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory,
    ∃ c : X ⊗ Y ⟶ Y ⊗ X, IsRMatrix s X.obj Y.obj c.hom ∧
      (b.braiding ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj X)
        ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj Y)).hom =
          (quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).map c

/-- The functor from the Verlinde category to the category of the quantum group is compatible with
the braidings, for the braiding of the R-matrix. -/
theorem verlindeFunctor_braided
    [b : BraidedCategory (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2))]
    (h : IsRMatrixBraiding s (s ^ 2) b) (X Y : VerlindeCat (k := k) s) :
    Functor.LaxMonoidal.μ (verlindeFunctor s) X Y ≫ (verlindeFunctor s).map (β_ X Y).hom =
      (β_ ((verlindeFunctor s).obj X) ((verlindeFunctor s).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (verlindeFunctor s) Y X := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨c, hc, e⟩ := h ((realization (s ^ 2)).obj X) ((realization (s ^ 2)).obj Y)
  have h1 : Functor.LaxMonoidal.μ (realization (s ^ 2)) X Y ≫
      (realization (s ^ 2)).map (β_ X Y).hom =
        c ≫ Functor.LaxMonoidal.μ (realization (s ^ 2)) Y X :=
    ObjectProperty.hom_ext _ (tensorIso_comp_hom_braiding X Y hc)
  have h2 := congrArg (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ 2)).map h1
  rw [Functor.map_comp, Functor.map_comp, ← e] at h2
  have h3 : ∀ X Y : TiltingCat (k := k) (s ^ 2), Functor.LaxMonoidal.μ (verlindeFunctor s)
      ((VerlindeCat.functor s).obj X) ((VerlindeCat.functor s).obj Y) =
      (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ 2)).map
        (Functor.LaxMonoidal.μ (realization (s ^ 2)) X Y) := fun X Y =>
    (Functor.LaxMonoidal.comp_μ (realization (s ^ 2)) (quantumGroupCategory.negligible (k := k)
      (CartanDatum.typeA 1) (s ^ 2)).quotientFunctor X Y).trans (Category.id_comp _)
  exact (congrArg (· ≫ _) (h3 X Y)).trans (h2.trans (congrArg (_ ≫ ·) (h3 Y X).symm))

/-- The functor from the Verlinde category as a braided functor, for the braiding of the
R-matrix. -/
@[instance_reducible]
noncomputable def verlindeFunctorBraided
    [b : BraidedCategory (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2))]
    (h : IsRMatrixBraiding s (s ^ 2) b) : (verlindeFunctor (k := k) s).Braided :=
  { verlindeFunctor_monoidal s with braided := verlindeFunctor_braided h }

/-- The natural module as a tilting module of the restricted quantum group of type `A₁`. -/
noncomputable def naturalObj (ζ : kˣ) :
    (quantumGroupCategory.tilting (CartanDatum.typeA 1) ζ).FullSubcategory :=
  ⟨rankOneWeyl (CartanDatum.typeA 1) ζ 1, fun _ _ hP => hP _
    ⟨isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ 1 rfl,
      isTilting_natural (CartanDatum.typeA 1) k ζ _ Nat.cast_one⟩⟩

/-- The functor from the Verlinde category carries its twist to every twist of the braiding of the
R-matrix that is the scalar `s ^ 3` on the natural module. -/
theorem preservesTwist_verlindeFunctor
    [b : BraidedCategory (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2))]
    (h : IsRMatrixBraiding s (s ^ 2) b)
    {θ : 𝟭 (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2)) ≅
      𝟭 (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2))} (hθ : TensorCat.IsTwist θ)
    (hW : θ.hom.app ((quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ 2)).obj
      (naturalObj (s ^ 2))) = (s : k) ^ 3 • 𝟙 _) (X : VerlindeCat s) :
    (verlindeFunctor s).map ((VerlindeCat.twist s).hom.app X) =
      θ.hom.app ((verlindeFunctor s).obj X) := by
  let _ := verlindeFunctorBraided h
  refine preservesTwist_of_std (verlindeFunctor s) hθ ?_ X
  let e : (verlindeFunctor s).obj ((VerlindeCat.functor s).obj (stdObj (s ^ 2))) ≅
      (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ 2)).obj (naturalObj (s ^ 2)) :=
    (quantumGroupCategory.functor (CartanDatum.typeA 1) (s ^ 2)).mapIso (ObjectProperty.isoMk _
      (isoOfIso (isRealization (stdObj (s ^ 2))) isRealization_std (Iso.refl _)))
  have h1 := θ.hom.naturality e.hom
  dsimp only [Functor.id_obj, Functor.id_map] at h1
  rw [twist_stdObj, Functor.map_smul, ← cancel_mono e.hom, ← h1, hW, Linear.comp_smul,
    Linear.smul_comp]
  exact congrArg _ (((congrArg (· ≫ e.hom) ((verlindeFunctor s).map_id _)).trans
    (Category.id_comp _)).trans (Category.comp_id _).symm)

/-- The Verlinde category is ribbon equivalent to the category of the quantum group of type `A₁` at
`ζ = s ^ 2`, with the braiding of the R-matrix and its twist that is the scalar `s ^ 3` on the
natural module. -/
theorem isRibbonEquivalent_of_isRMatrixBraiding {ζ : kˣ} (hζ : ζ = s ^ 2)
    [b : BraidedCategory (quantumGroupCategory (k := k) (CartanDatum.typeA 1) ζ)]
    [RightRigidCategory (quantumGroupCategory (k := k) (CartanDatum.typeA 1) ζ)]
    (h : IsRMatrixBraiding s ζ b)
    {θ : 𝟭 (quantumGroupCategory (k := k) (CartanDatum.typeA 1) ζ) ≅
      𝟭 (quantumGroupCategory (k := k) (CartanDatum.typeA 1) ζ)} (hθ : TensorCat.IsTwist θ)
    (hW : θ.hom.app ((quantumGroupCategory.functor (CartanDatum.typeA 1) ζ).obj (naturalObj ζ)) =
      (s : k) ^ 3 • 𝟙 _) : TensorCat.IsRibbonEquivalent k (VerlindeCat.twist s) θ := by
  subst hζ
  let _ := verlindeFunctorBraided h
  have hP : TensorCat.PreservesTwist (verlindeFunctor s) (VerlindeCat.twist s) θ :=
    preservesTwist_verlindeFunctor h hθ hW
  have hV : TensorCat.IsRibbon (VerlindeCat.twist (k := k) s) := (VerlindeCat s).2.2.2.2
  exact ⟨hV, (TensorCat.isRibbon_iff_of_preservesTwist (verlindeFunctor s) hP).1 hV,
    verlindeFunctor s, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance,
    hP⟩

/-- **The Verlinde category of quantum `sl₂` is the category of the quantum group of type `A₁`**, as
a ribbon category: it is ribbon equivalent to the category of tilting modules modulo negligible
morphisms, for every braiding and twist that are those of the R-matrix and every choice of right
duals. -/
theorem isRibbonEquivalent_quantumGroupCategory
    [BraidedCategory (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))]
    [RightRigidCategory
      (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))]
    {θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) ≅
      𝟭 (quantumGroupCategory (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    TensorCat.IsRibbonEquivalent k (VerlindeCat.twist s) θ := by
  have hT : TensorCat.IsTwist θ := by
    obtain ⟨_, hR⟩ := hθ.exists_isRibbon
    exact hR.1
  have hζ : s ^ (CartanDatum.typeA 1).index = s ^ 2 := by
    rw [CartanDatum.index_typeA_one, zpow_ofNat]
  refine isRibbonEquivalent_of_isRMatrixBraiding hζ (fun X Y => ?_) hT ?_
  · obtain ⟨⟨c, hc, e⟩, -⟩ :=
      hθ.forall_isLongestWord [0] CartanDatum.isLongestWord_typeA_one X Y
    refine ⟨c, fun x y v hv u hu n hn => ?_, e⟩
    have hq : (s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0 =
      s ^ (CartanDatum.typeA 1).index := pow_one _
    rw [hc, RestrictedUq.braiding_typeA_one_tmul s
      (quantumGroupCategory.isTypeOne_of_tilting (CartanDatum.typeA 1) _ X.property)
      (quantumGroupCategory.isTypeOne_of_tilting (CartanDatum.typeA 1) _ Y.property) hn hv hu, hq]
  · obtain ⟨-, t, ht, e⟩ := hθ.forall_isLongestWord [0] CartanDatum.isLongestWord_typeA_one
      (naturalObj _) (naturalObj _)
    have h1 : t = (s : k) ^ 3 • 𝟙 (naturalObj (s ^ (CartanDatum.typeA 1).index)) :=
      ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext
        (ht.trans (RestrictedUq.twist_typeA_one_natural k s _ Nat.cast_one)))
    rw [e, h1]
    exact ((quantumGroupCategory.negligible (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index)).quotientFunctor.map_smul _ _).trans
        (congrArg _ (CategoryTheory.Functor.map_id _ _))

end FurtherTheorems.VerlindeTilting
