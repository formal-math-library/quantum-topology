import Canon.HigherCat.MoritaDelta
import Canon.Lemmas.HigherCat.AlgUpleExists
import Canon.Lemmas.HigherCat.MoritaDeltaTrivial

/-!
# The maps between the powers

A morphism `g : J ⟶ J'` of `Δᵐ` induces a map from the `J'`-th power of an infinity-category
with `n + m` compatible tensor products to its `J`-th power: a family indexed by the maps into
`J'` is restricted to the maps into `J`, along composition with `g`.  These maps lie over the
base and make the powers a functor on the opposite of `Δᵐ`.

## Main results

* `InfinityCat.slicePowerMap`: the map between the powers induced by `g`.
* `InfinityCat.slicePowerFunctor`: the powers as a functor on the opposite of `Δᵐ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n m : ℕ}

/-- The map from the nerve of the opposite of `Δᵐ_{/J}` to that of `Δᵐ_{/J'}` given by
composition with a morphism `g : J ⟶ J'`. -/
def NDelta.overMap {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    NDelta.over.{u} J ⟶ NDelta.over.{u} J' :=
  (NDelta.overFunctor.{u} m).map g

/-- Composition with an identity is the identity. -/
theorem NDelta.overMap_id (J : Fin m → SimplexCategory) :
    NDelta.overMap.{u} (𝟙 J) = 𝟙 (NDelta.over.{u} J) :=
  (NDelta.overFunctor.{u} m).map_id J

/-- Composition with a composite is the composite. -/
theorem NDelta.overMap_comp {J J' J'' : Fin m → SimplexCategory} (g : J ⟶ J')
    (g' : J' ⟶ J'') :
    NDelta.overMap.{u} (g ≫ g') = NDelta.overMap g ≫ NDelta.overMap g' :=
  (NDelta.overFunctor.{u} m).map_comp g g'

/-- The base maps of the powers are compatible with composition along `g : J ⟶ J'`. -/
theorem NDelta.overMap_whiskerRight_sliceBase {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    (NDelta.overMap.{u} g ▷ NDelta.{u} n) ≫ sliceBase.{u} n J' = sliceBase.{u} n J :=
  rfl

variable {C' : SSet.{u}} (p' : C' ⟶ NDelta.{u} (n + m))

/-- Restriction along the map induced by `g : J ⟶ J'` sends the `J'`-th power into the `J`-th
power. -/
theorem range_slicePower_ι_comp_pre_le {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    Subcomplex.range ((slicePower n p' J').ι ≫
      (MonoidalClosed.pre (NDelta.overMap.{u} g)).app C' ▷ NDelta.{u} n) ≤
      slicePower n p' J := by
  rintro Δ _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · have h : ((slicePower n p' J').ι ≫
        (MonoidalClosed.pre (NDelta.overMap.{u} g)).app C' ▷ NDelta.{u} n) ≫
          fst _ _ ≫ (ihom (NDelta.over.{u} J)).map p' =
        ((slicePower n p' J').ι ≫
          (MonoidalClosed.pre (NDelta.overMap.{u} g)).app C' ▷ NDelta.{u} n) ≫
            snd _ _ ≫ MonoidalClosed.curry (sliceBase.{u} n J) := by
      rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
        MonoidalClosed.pre_comm_ihom_map, slicePower_ι_fst_comp_assoc,
        MonoidalClosed.curry_pre_app, NDelta.overMap_whiskerRight_sliceBase]
    exact congrArg (fun φ : (slicePower n p' J' : SSet.{u}) ⟶ _ => φ.app Δ x) h
  · have hle := HigherCat.image_fullSubcomplex_le
      ((MonoidalClosed.pre (NDelta.overMap.{u} g)).app C')
      (P := {x | ∀ e : (NDelta.over.{u} J') _⦋1⦌,
        IsCoCartesianEdge p' (((homVertexEquiv _ C').symm x).app _ e)})
      (Q := {x | ∀ e : (NDelta.over.{u} J) _⦋1⦌,
        IsCoCartesianEdge p' (((homVertexEquiv _ C').symm x).app _ e)})
      (fun y hy e => by
        rw [HigherCat.homVertexEquiv_symm_pre_app]
        exact hy _)
    exact hle Δ ⟨_, x.2.2, rfl⟩

/-- The map between the powers induced by a morphism `g : J ⟶ J'` of `Δᵐ`: the restriction of
the families along composition with `g`. -/
noncomputable def slicePowerMap {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    (slicePower n p' J' : SSet.{u}) ⟶ (slicePower n p' J : SSet.{u}) :=
  Subcomplex.lift _ (range_slicePower_ι_comp_pre_le p' g)

/-- The map between the powers, followed by the inclusion. -/
@[reassoc]
theorem slicePowerMap_ι {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    slicePowerMap p' g ≫ (slicePower n p' J).ι = (slicePower n p' J').ι ≫
      (MonoidalClosed.pre (NDelta.overMap.{u} g)).app C' ▷ NDelta.{u} n :=
  rfl

/-- The map between the powers induced by an identity is the identity. -/
theorem slicePowerMap_id (J : Fin m → SimplexCategory) :
    slicePowerMap p' (𝟙 J) = 𝟙 (slicePower n p' J : SSet.{u}) := by
  rw [← cancel_mono (slicePower n p' J).ι, slicePowerMap_ι, NDelta.overMap_id,
    MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight, Category.comp_id, Category.id_comp]

/-- The map between the powers induced by a composite is the composite, in the other order. -/
theorem slicePowerMap_comp {J J' J'' : Fin m → SimplexCategory} (g : J ⟶ J') (g' : J' ⟶ J'') :
    slicePowerMap p' (g ≫ g') = slicePowerMap p' g' ≫ slicePowerMap p' g := by
  rw [← cancel_mono (slicePower n p' J).ι, slicePowerMap_ι, Category.assoc, slicePowerMap_ι,
    slicePowerMap_ι_assoc, NDelta.overMap_comp, MonoidalClosed.pre_map, NatTrans.comp_app,
    comp_whiskerRight]

/-- The powers of `p'` as a functor on the opposite of `Δᵐ`. -/
noncomputable def slicePowerFunctor (n : ℕ) {m : ℕ} (p' : C' ⟶ NDelta.{u} (n + m)) :
    (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj J := (slicePower n p' J.unop : SSet.{u})
  map g := slicePowerMap p' g.unop
  map_id J := slicePowerMap_id p' J.unop
  map_comp g g' := slicePowerMap_comp p' g'.unop g.unop

/-- The maps between the powers lie over the base. -/
theorem slicePowerMap_proj {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    slicePowerMap p' g ≫ slicePower.proj n p' J = slicePower.proj n p' J' := by
  rw [slicePower.proj, slicePowerMap_ι_assoc, whiskerRight_snd]
  rfl

end InfinityCat
