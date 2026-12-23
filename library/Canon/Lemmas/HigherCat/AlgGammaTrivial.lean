import Canon.HigherCat.AlgGamma
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# The powers of the identity of the nerve of the pointed finite sets

For the identity of `N(Fin_*)`, the trivial symmetric monoidal infinity-category, every power
is the trivial infinity-category with `n` compatible tensor products: the projection from the
`m`-th power to the base `N((Δⁿ)ᵒᵖ)` is an isomorphism.  So its `Γ`-object of composite
algebras is the constant `Γ`-object at the point, and its underlying monoidal infinity-category
has good relative tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable (n : ℕ) (m : HigherCat.SegalGamma)

/-- The section of the projection from the simplicial set containing the `m`-th power of the
identity of `N(Fin_*)` to the base: a simplex of the base is sent to the map given by the smash
products with its cells, and to itself. -/
noncomputable def deltaPower.sect :
    NDelta.{u} n ⟶ (ihom (gammaUnder.{u}.obj (op m))).obj NFin.{u} ⊗ NDelta.{u} n :=
  lift (MonoidalClosed.curry (gammaBase.{u} n m)) (𝟙 _)

/-- The section takes values in the `m`-th power of the identity of `N(Fin_*)`. -/
theorem deltaPower.range_sect_le :
    Subcomplex.range (deltaPower.sect.{u} n m) ≤ deltaPower (𝟙 NFin.{u}) n m := by
  rintro Δ _ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · change (deltaPower.sect.{u} n m ≫ fst _ _ ≫ (ihom _).map (𝟙 NFin.{u})).app Δ t =
      (deltaPower.sect.{u} n m ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m)).app Δ t
    rw [deltaPower.sect, lift_fst_assoc, lift_snd_assoc, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
  · intro v e
    exact isCoCartesianEdge_of_isIso _ _

/-- The section of the projection from the `m`-th power of the identity of `N(Fin_*)` to the
base. -/
noncomputable def deltaPower.sectLift :
    NDelta.{u} n ⟶ (deltaPower (𝟙 NFin.{u}) n m : SSet.{u}) :=
  Subcomplex.lift (deltaPower.sect.{u} n m) (deltaPower.range_sect_le n m)

@[reassoc]
theorem deltaPower.sectLift_ι :
    deltaPower.sectLift.{u} n m ≫ (deltaPower (𝟙 NFin.{u}) n m).ι = deltaPower.sect n m :=
  Subcomplex.lift_ι _ _

@[reassoc]
theorem deltaPower.sectLift_proj :
    deltaPower.sectLift.{u} n m ≫ deltaPower.proj (𝟙 NFin.{u}) n m = 𝟙 _ := by
  rw [deltaPower.proj, deltaPower.sectLift_ι_assoc, deltaPower.sect, lift_snd]

@[reassoc]
theorem deltaPower.proj_sectLift :
    deltaPower.proj (𝟙 NFin.{u}) n m ≫ deltaPower.sectLift.{u} n m = 𝟙 _ := by
  rw [← cancel_mono (deltaPower (𝟙 NFin.{u}) n m).ι, Category.assoc, deltaPower.sectLift_ι,
    Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, deltaPower.sect, lift_fst]
    ext Δ z
    have h := z.2.1
    change ((ihom _).map (𝟙 NFin.{u})).app Δ z.1.1 = _ at h
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm
  · rw [Category.assoc, deltaPower.sect, lift_snd, Category.comp_id]
    rfl

/-- The projection from the `m`-th power of the identity of `N(Fin_*)` to the base is an
isomorphism: every power of the trivial symmetric monoidal infinity-category is the trivial
infinity-category with `n` compatible tensor products. -/
instance deltaPower.isIso_proj_id : IsIso (deltaPower.proj (𝟙 NFin.{u}) n m) :=
  ⟨deltaPower.sectLift n m, deltaPower.proj_sectLift n m, deltaPower.sectLift_proj n m⟩

variable {m} in
/-- The maps between the simplicial sets containing the powers of the identity of `N(Fin_*)`
send the sections to each other. -/
theorem deltaPower.sect_pre {m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    deltaPower.sect.{u} n m ≫
      (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app NFin.{u} ▷ NDelta.{u} n =
      deltaPower.sect n m' := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, deltaPower.sect, lift_fst_assoc, deltaPower.sect,
      lift_fst, MonoidalClosed.curry_pre_app]
    rfl
  · rw [Category.assoc, whiskerRight_snd, deltaPower.sect, lift_snd, deltaPower.sect, lift_snd]

end InfinityCat

namespace HigherCat

open InfinityCat

variable (n : ℕ) (m : SegalGamma)

/-- The inverse of the projection from the `m`-th power of the identity of `N(Fin_*)`, followed
by the inclusion of the power, is the section. -/
theorem deltaPower.inv_proj_ι :
    inv (deltaPower.proj (𝟙 NFin.{u}) n m) ≫ (deltaPower (𝟙 NFin.{u}) n m).ι =
      deltaPower.sect n m := by
  rw [IsIso.inv_eq_of_hom_inv_id (deltaPower.proj_sectLift n m), deltaPower.sectLift_ι]

/-- For the identity of `N(Fin_*)`, the image in the `Γ`-object of all maps of the space of
chains of composite algebras of the `m`-th power at the level `K` is the point at the vertex
of the section: the constant chain at the only algebra of shape `K`. -/
theorem image_algLevel_deltaPower_id (K : Fin (n + 1) → SimplexCategory) :
    (algLevel (deltaPower.proj (𝟙 NFin.{u}) n m) ((initFunctor n).obj K)
        (K (Fin.last n))).image (((algAmbient n).map (deltaPower (𝟙 NFin.{u}) n m).ι).app (op K)) =
      Subcomplex.ofSimplex (sectVertex (deltaPower.sect.{u} n m) K) :=
  (congrArg (fun S => Subcomplex.image S
      (((algAmbient n).map (deltaPower (𝟙 NFin.{u}) n m).ι).app (op K)))
    (algLevel_iso_eq (deltaPower.proj (𝟙 NFin.{u}) n m) K)).trans
    ((Subcomplex.image_ofSimplex _ _).trans
      (congrArg Subcomplex.ofSimplex
        ((algAmbient_map_sectVertex (inv (deltaPower.proj (𝟙 NFin.{u}) n m)) _ K).trans
          (congrArg (fun σ => sectVertex σ K) (deltaPower.inv_proj_ι n m)))))

/-- For the identity of `N(Fin_*)`, the trivial symmetric monoidal infinity-category, the
`Γ`-object of composite algebras is the constant `Γ`-object at the point: every power has
exactly one algebra of each shape, with only the identity map. -/
theorem isAlgGamma_id_const_point :
    IsAlgGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) := by
  refine ⟨{ app := fun m =>
              { app := fun K => SSet.const (sectVertex (deltaPower.sect.{u} n m) K.unop)
                naturality := fun K K' f => ?_ }
            naturality := fun m m' g => ?_ }, fun m K => ⟨?_, ?_⟩⟩
  · refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (const_comp _ _).symm
    exact congrArg SSet.const (map_sectVertex (deltaPower.sect.{u} n m) f.unop).symm
  · ext K : 2
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (const_comp _ _).symm
    exact congrArg SSet.const (((algAmbient_map_sectVertex (deltaPower.sect.{u} n m) _
      K.unop).trans (congrArg (fun σ => sectVertex σ K.unop) (deltaPower.sect_pre n g))).symm)
  · exact stdSimplex.isTerminalObj₀.mono_from _
  · exact (range_const_eq_ofSimplex _).trans (image_algLevel_deltaPower_id n m K).symm

/-- A monoidal infinity-category that comes from the identity of `N(Fin_*)` has good relative
tensor products: it is an isomorphism onto the base. -/
theorem hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric_id {D : SSet.{u}}
    (r : D ⟶ NDelta.{u} 1) (h : IsDeltaOfSymmetric (𝟙 NFin.{u}) r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := h
  have : IsIso r := sq.isIso_snd_of_isIso
  exact hasGoodRelativeTensorProducts_of_isIso r

end HigherCat
