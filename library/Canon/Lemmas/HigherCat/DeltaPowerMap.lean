import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.AlgUpleExists

/-!
# The maps between the powers of a symmetric monoidal infinity-category

A map `f : ⟨m⟩ ⟶ ⟨m'⟩` of Segal's category `Γ` induces a map from the `m`-th power of a
symmetric monoidal infinity-category to its `m'`-th power: a family indexed by the pointed
finite sets under `⟨m⟩` is restricted to the pointed finite sets under `⟨m'⟩`, along
composition with `f`.  These maps lie over the base and make the powers a functor on `Γ`.

## Main results

* `InfinityCat.deltaPowerMap`: the map between the powers induced by `f`.
* `InfinityCat.deltaPowerFunctor`: the powers as a functor on `Γ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {V : SSet.{u}} (q : V ⟶ NFin.{u}) {m m' m'' : HigherCat.SegalGamma}

/-- The base maps of the powers are compatible with composition along `f : ⟨m⟩ ⟶ ⟨m'⟩`. -/
theorem gammaUnder_map_whiskerRight_gammaBase (n : ℕ) (f : m ⟶ m') :
    (gammaUnder.{u}.map f.op ▷ NDelta.{u} n) ≫ gammaBase.{u} n m = gammaBase.{u} n m' :=
  rfl

/-- On the `m`-th power of `q`, the family of objects lies over the map given by the object of
the nerve of the opposite of `Δⁿ`. -/
@[reassoc]
theorem deltaPower_ι_fst_comp (n : ℕ) (m : HigherCat.SegalGamma) :
    (deltaPower q n m).ι ≫ fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op m))).map q =
      (deltaPower q n m).ι ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m) := by
  ext Δ ⟨x, hx⟩
  exact hx.1

/-- Restriction along the map induced by `f : ⟨m⟩ ⟶ ⟨m'⟩` sends the `m`-th power into the
`m'`-th power. -/
theorem range_deltaPower_ι_comp_pre_le (n : ℕ) (f : m ⟶ m') :
    Subcomplex.range ((deltaPower q n m).ι ≫
      (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} n) ≤
      deltaPower q n m' := by
  rintro Δ _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · have h : ((deltaPower q n m).ι ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} n) ≫
          fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op m'))).map q =
        ((deltaPower q n m).ι ≫
          (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} n) ≫
            snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m') := by
      rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
        MonoidalClosed.pre_comm_ihom_map, deltaPower_ι_fst_comp_assoc,
        MonoidalClosed.curry_pre_app, gammaUnder_map_whiskerRight_gammaBase]
    exact congrArg (fun φ : (deltaPower q n m : SSet.{u}) ⟶ _ => φ.app Δ x) h
  · have hle := HigherCat.image_fullSubcomplex_le
      ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V)
      (P := {x | ∀ e : (gammaUnder.{u}.obj (op m)) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)})
      (Q := {x | ∀ e : (gammaUnder.{u}.obj (op m')) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)})
      (fun y hy e => by
        rw [HigherCat.homVertexEquiv_symm_pre_app]
        exact hy _)
    exact hle Δ ⟨_, x.2.2, rfl⟩

/-- The map between the powers induced by a map `f : ⟨m⟩ ⟶ ⟨m'⟩` of `Γ`: the restriction of
the families along composition with `f`. -/
noncomputable def deltaPowerMap (n : ℕ) (f : m ⟶ m') :
    (deltaPower q n m : SSet.{u}) ⟶ (deltaPower q n m' : SSet.{u}) :=
  Subcomplex.lift _ (range_deltaPower_ι_comp_pre_le q n f)

/-- The map between the powers, followed by the inclusion. -/
@[reassoc]
theorem deltaPowerMap_ι (n : ℕ) (f : m ⟶ m') :
    deltaPowerMap q n f ≫ (deltaPower q n m').ι = (deltaPower q n m).ι ≫
      (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ NDelta.{u} n :=
  rfl

/-- The map between the powers induced by an identity is the identity. -/
theorem deltaPowerMap_id (n : ℕ) (m : HigherCat.SegalGamma) :
    deltaPowerMap q n (𝟙 m) = 𝟙 (deltaPower q n m : SSet.{u}) := by
  rw [← cancel_mono (deltaPower q n m).ι, deltaPowerMap_ι, op_id,
    CategoryTheory.Functor.map_id, MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight,
    Category.comp_id, Category.id_comp]

/-- The map between the powers induced by a composite is the composite. -/
theorem deltaPowerMap_comp (n : ℕ) (f : m ⟶ m') (g : m' ⟶ m'') :
    deltaPowerMap q n (f ≫ g) = deltaPowerMap q n f ≫ deltaPowerMap q n g := by
  rw [← cancel_mono (deltaPower q n m'').ι, deltaPowerMap_ι, Category.assoc, deltaPowerMap_ι,
    deltaPowerMap_ι_assoc, op_comp, Functor.map_comp, MonoidalClosed.pre_map,
    NatTrans.comp_app, comp_whiskerRight]

/-- The powers of `q` as a functor on Segal's category `Γ`. -/
noncomputable def deltaPowerFunctor (q : V ⟶ NFin.{u}) (n : ℕ) :
    HigherCat.SegalGamma ⥤ SSet.{u} where
  obj m := (deltaPower q n m : SSet.{u})
  map f := deltaPowerMap q n f
  map_id m := deltaPowerMap_id q n m
  map_comp f g := deltaPowerMap_comp q n f g

/-- The maps between the powers lie over the base. -/
theorem deltaPowerMap_proj (n : ℕ) (f : m ⟶ m') :
    deltaPowerMap q n f ≫ deltaPower.proj q n m' = deltaPower.proj q n m := by
  rw [deltaPower.proj, deltaPowerMap_ι_assoc, whiskerRight_snd]
  rfl

end InfinityCat
