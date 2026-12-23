import Canon.HigherCat.MoritaDelta
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# The Morita `Δᵐ`-object of the trivial infinity-category

For an isomorphism `p'` onto the base `N((Δⁿ⁺ᵐ)ᵒᵖ)`, the trivial infinity-category with
`n + m` compatible tensor products, every power of `p'` is again an isomorphism onto the base
`N((Δⁿ)ᵒᵖ)`: the projection from the power has a section, natural in the index.  So the
`Δᵐ`-object of composite algebras is constant at the point, and the constant functor at the
point is a Morita `Δᵐ`-object of `p'`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m))
  (J : Fin m → SimplexCategory)

/-- On the `J`-th power of `p'`, the family of objects lies over the map given by the object
of the nerve of the opposite of `Δⁿ`. -/
@[reassoc]
theorem slicePower_ι_fst_comp :
    (slicePower n p' J).ι ≫ fst _ _ ≫ (ihom (NDelta.over.{u} J)).map p' =
      (slicePower n p' J).ι ≫ snd _ _ ≫ MonoidalClosed.curry (sliceBase.{u} n J) := by
  ext Δ ⟨x, hx⟩
  exact hx.1

variable [IsIso p']

/-- For an isomorphism `p'` onto the base, the section of the projection from the `J`-th
power: an object `t` of the nerve of the opposite of `Δⁿ` goes to the family that `p'`
identifies with the map sending `J' ⟶ J` to the coordinates of `t` followed by those of
`J'`. -/
noncomputable def slicePower.sect : NDelta.{u} n ⟶ (slicePower n p' J : SSet.{u}) :=
  Subcomplex.lift (lift (MonoidalClosed.curry (sliceBase.{u} n J) ≫
    (ihom (NDelta.over.{u} J)).map (inv p')) (𝟙 _)) (by
    rintro Δ _ ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · change ((lift (MonoidalClosed.curry (sliceBase.{u} n J) ≫
        (ihom (NDelta.over.{u} J)).map (inv p')) (𝟙 _) ≫ fst _ _ ≫
          (ihom (NDelta.over.{u} J)).map p').app Δ t) =
        ((lift (MonoidalClosed.curry (sliceBase.{u} n J) ≫
          (ihom (NDelta.over.{u} J)).map (inv p')) (𝟙 _) ≫ snd _ _ ≫
            MonoidalClosed.curry (sliceBase.{u} n J)).app Δ t)
      rw [lift_fst_assoc, lift_snd_assoc, Category.assoc, ← Functor.map_comp,
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    · exact fun v e => isCoCartesianEdge_of_isIso p' _)

/-- The section followed by the inclusion of the `J`-th power. -/
theorem slicePower.sect_ι :
    slicePower.sect p' J ≫ (slicePower n p' J).ι =
      lift (MonoidalClosed.curry (sliceBase.{u} n J) ≫
        (ihom (NDelta.over.{u} J)).map (inv p')) (𝟙 _) :=
  rfl

/-- For an isomorphism `p'` onto the base, the projection from the `J`-th power to the nerve
of the opposite of `Δⁿ` is an isomorphism: the power of a point is a point. -/
instance slicePower.isIso_proj : IsIso (slicePower.proj n p' J) := by
  refine ⟨⟨slicePower.sect p' J, ?_, ?_⟩⟩
  · rw [← cancel_mono (slicePower n p' J).ι, Category.assoc, slicePower.sect_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, slicePower.proj, Category.assoc,
        ← slicePower_ι_fst_comp_assoc, ← Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id,
        Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id]
      rfl
  · rw [slicePower.proj, ← Category.assoc, slicePower.sect_ι, lift_snd]

/-- The inverse of the projection from the `J`-th power is the section. -/
theorem slicePower.inv_proj : inv (slicePower.proj n p' J) = slicePower.sect p' J := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [← cancel_mono (slicePower.proj n p' J), Category.assoc]
  have : slicePower.sect p' J ≫ slicePower.proj n p' J = 𝟙 _ := by
    rw [slicePower.proj, ← Category.assoc, slicePower.sect_ι, lift_snd]
  rw [this, Category.comp_id, Category.id_comp]

/-- The maps to the base of `Δⁿ⁺ᵐ` from the products with the nerves of the opposites of the
categories `Δᵐ_{/J}` are compatible with composition along a morphism `J ⟶ J'`. -/
theorem overFunctor_map_whiskerRight_sliceBase {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    ((NDelta.overFunctor.{u} m).map g ▷ NDelta.{u} n) ≫ sliceBase.{u} n J' =
      sliceBase.{u} n J := by
  rfl

/-- The sections of the projections from the powers of an isomorphism onto the base are
compatible with the maps between the powers. -/
theorem slicePower.sect_ι_comp_pre {J J' : Fin m → SimplexCategory}
    (G : NDelta.over.{u} J ⟶ NDelta.over.{u} J')
    (hG : (G ▷ NDelta.{u} n) ≫ sliceBase.{u} n J' = sliceBase.{u} n J) :
    (slicePower.sect p' J' ≫ (slicePower n p' J').ι) ≫
        (MonoidalClosed.pre G).app C' ▷ NDelta.{u} n =
      slicePower.sect p' J ≫ (slicePower n p' J).ι := by
  rw [slicePower.sect_ι, slicePower.sect_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, Category.assoc,
      ← MonoidalClosed.pre_comm_ihom_map, MonoidalClosed.curry_pre_app_assoc, hG]
  · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n m : ℕ} {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m)) [IsIso p']

/-- For an isomorphism `p'` onto the base `N((Δⁿ⁺ᵐ)ᵒᵖ)`, the constant functor at the constant
uple space at the point is the `Δᵐ`-object of composite algebras: every power of `p'` is a
point. -/
theorem isAlgDelta_const_point_of_isIso :
    IsAlgDelta n m p' ((Functor.const _).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) := by
  refine ⟨{ app := fun J =>
              { app := fun K => SSet.const
                  (sectVertex (slicePower.sect p' J.unop ≫ (slicePower n p' J.unop).ι) K.unop)
                naturality := fun K K' f => ?_ }
            naturality := fun J J' g => ?_ }, fun J K => ⟨?_, ?_⟩⟩
  · refine (Category.id_comp _).trans ?_
    refine ((const_comp _ _).trans (congrArg SSet.const ?_)).symm
    exact map_sectVertex _ f.unop
  · ext K : 2
    refine (Category.id_comp _).trans ?_
    refine ((const_comp _ _).trans (congrArg SSet.const ?_)).symm
    refine (algAmbient_map_sectVertex _ _ _).trans ?_
    exact congrArg (fun σ => sectVertex σ K.unop)
      (slicePower.sect_ι_comp_pre p' _ (overFunctor_map_whiskerRight_sliceBase g.unop))
  · exact stdSimplex.isTerminalObj₀.mono_from _
  · refine (range_const_eq_ofSimplex _).trans ?_
    refine Eq.trans ?_ (congrArg (fun A : Subcomplex _ =>
      A.image (((algAmbient n).map (slicePower n p' J).ι).app (op K)))
      (algLevel_iso_eq (slicePower.proj n p' J) K)).symm
    refine Eq.trans (congrArg Subcomplex.ofSimplex ?_) (Subcomplex.image_ofSimplex _ _).symm
    refine Eq.trans ?_ (algAmbient_map_sectVertex (inv (slicePower.proj n p' J)) _ K).symm
    exact congrArg (fun σ => sectVertex (σ ≫ (slicePower n p' J).ι) K)
      (slicePower.inv_proj p' J).symm

/-- For an isomorphism `p'` onto the base `N((Δⁿ⁺ᵐ)ᵒᵖ)`, the trivial infinity-category with
`n + m` compatible tensor products, the constant functor at the constant uple space at the
point is a Morita `Δᵐ`-object: there is one algebra in each power, and the point is
complete. -/
theorem isMoritaDelta_const_point_of_isIso :
    IsMoritaDelta n m p' ((Functor.const _).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  ⟨isDeltaMonoidal_of_isIso p', hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso p',
    (Functor.const _).obj _,
    { app := fun _ => (underlyingSegalCounit (n + 1)).app _
      naturality := fun _ _ _ => (underlyingSegalCounit (n + 1)).naturality (𝟙 _) },
    isAlgDelta_const_point_of_isIso p',
    fun _ => isCompletion_underlyingSegalCounit_const_point (n + 1)⟩

end HigherCat
