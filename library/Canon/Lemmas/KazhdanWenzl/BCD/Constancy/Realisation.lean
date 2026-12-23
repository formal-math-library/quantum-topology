/-
Categories whose powers of a generating object follow a family of walk rules at a point.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Separation
import Canon.Lemmas.KazhdanWenzl.BCD.CornerObjects
import Canon.TensorCat.Basic

/-!
# Realisations of a family of walk rules

* `TubaWenzl.WalkFamily.Realisation`: a semisimple braided multitensor category with a
  self-dual object whose powers exhaust the simple objects and carry a generated nondegenerate
  power tower with a corner rule along the rule at a point.
* `TubaWenzl.WalkFamily.Realisation.L`: the object of a vertex; they are pairwise non-isomorphic
  simple objects.
-/

namespace TubaWenzl.WalkFamily

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe z w v u

variable {k : Type w} [Field k] [TopologicalSpace k] {G : Type z} [TopologicalSpace G]
  {F : ParamFamily k G} (W : WalkFamily F)

set_option linter.checkUnivs false in
/-- A category that follows the rule at the point `t`. -/
structure Realisation (t : G) where
  /-- The objects. -/
  C : Type u
  [category : Category.{v} C]
  [preadditive : Preadditive C]
  [linear : Linear k C]
  [monoidal : MonoidalCategory C]
  [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear k C]
  [braided : BraidedCategory C]
  [multitensor : IsMultitensor k C]
  [semisimple : IsSemisimple C]
  /-- The generating object. -/
  X : C
  /-- The pairing of the generating object with itself. -/
  pairing : ExactPairing X X
  /-- The scalar of the power tower. -/
  γ : k
  γ_ne : γ ≠ 0
  /-- The tower of the tensor powers. -/
  tower : Tower (F.par t) fun n => End (lpow X n)
  isPowerTower : tower.IsPowerTower pairing γ
  /-- The idempotents of the vertices. -/
  corners : tower.CornerRule (W.rule t)
  isNondegenerate : tower.IsNondegenerate
  generated : ∀ n, Function.Surjective (tower.genHom n)
  /-- Every simple object occurs in a power. -/
  exists_retract : ∀ Z : C, Simple Z → ∃ n, Nonempty (Retract Z (lpow X n))
  /-- Powers of different parity have no morphisms between them. -/
  hom_eq_zero : ∀ {m n : ℕ}, m % 2 ≠ n % 2 → ∀ f : lpow X m ⟶ lpow X n, f = 0

/-- A realisation is a category. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : Category.{v} R.C := R.category

/-- A realisation is preadditive. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : Preadditive R.C := R.preadditive

/-- A realisation is linear. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : Linear k R.C := R.linear

/-- A realisation is monoidal. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : MonoidalCategory R.C := R.monoidal

/-- A realisation is preadditive as a monoidal category. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : MonoidalPreadditive R.C :=
  R.monoidalPreadditive

/-- A realisation is linear as a monoidal category. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : MonoidalLinear k R.C := R.monoidalLinear

/-- A realisation is braided. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : BraidedCategory R.C := R.braided

/-- A realisation is a multitensor category. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : IsMultitensor k R.C := R.multitensor

/-- A realisation is semisimple. -/
instance {t : G} (R : W.Realisation.{z, w, v, u} t) : IsSemisimple R.C := R.semisimple

variable {W} {t : G}

/-- The category of a realisation is abelian, so its idempotents split. -/
instance (R : W.Realisation t) : IsIdempotentComplete R.C :=
  letI := IsLocallyFinite.toAbelian k R.C
  inferInstance

/-- The tower of a realisation, as a model. -/
noncomputable def Realisation.toModel (R : W.Realisation.{z, w, v, u} t) :
    W.Model.{w, v, z} t where
  A n := End (lpow R.X n)
  tower := R.tower
  corners := R.corners
  isNondegenerate := R.isNondegenerate
  generated := R.generated

variable (R : W.Realisation t)

/-- The object of a vertex at a level. -/
noncomputable abbrev Realisation.objAt {n : ℕ} {a : W.V} (h : W.AtLevel n a) : R.C :=
  R.corners.obj (h.vertex t)

/-- The object of a vertex. -/
noncomputable abbrev Realisation.L (a : W.V) : R.C :=
  R.objAt (a := a) (n := W.deg a) ⟨le_rfl, rfl⟩

/-- The object of a vertex does not depend on the level. -/
theorem Realisation.nonempty_iso_objAt {n : ℕ} {a : W.V} (h : W.AtLevel n a) :
    Nonempty (R.objAt h ≅ R.L a) := by
  have key : ∀ {m : ℕ} (hm : (W.rule t).AtLevel m (W.vertex t a)),
      m = (W.rule t).deg (W.vertex t a) →
      Nonempty (R.corners.obj hm ≅ R.corners.obj (WalkRule.atLevel_deg (W.vertex t a))) := by
    rintro m hm rfl
    exact ⟨Iso.refl _⟩
  obtain ⟨e⟩ := R.corners.nonempty_iso_obj_deg R.isPowerTower R.γ_ne (h.vertex t)
  obtain ⟨e'⟩ := key (m := W.deg a) (AtLevel.vertex ⟨le_rfl, rfl⟩ t) (W.deg_eq t a).symm
  exact ⟨e ≪≫ e'.symm⟩

/-- The objects of the vertices are simple. -/
theorem Realisation.simple_L (a : W.V) : Simple (R.L a) :=
  R.corners.simple_obj (AtLevel.vertex ⟨le_rfl, rfl⟩ t)

/-- Different vertices give non-isomorphic objects. -/
theorem Realisation.eq_of_iso {a b : W.V} (h : Nonempty (R.L a ≅ R.L b)) : a = b := by
  obtain ⟨e⟩ := h
  have := R.simple_L a
  by_cases hp : W.deg a % 2 = W.deg b % 2
  · by_contra hab
    have ha : W.AtLevel (max (W.deg a) (W.deg b)) a :=
      ⟨le_max_left _ _, by rcases max_choice (W.deg a) (W.deg b) with h | h <;> rw [h]; exact hp⟩
    have hb : W.AtLevel (max (W.deg a) (W.deg b)) b :=
      ⟨le_max_right _ _,
        by rcases max_choice (W.deg a) (W.deg b) with h | h <;> rw [h]; exact hp.symm⟩
    obtain ⟨ea⟩ := R.nonempty_iso_objAt ha
    obtain ⟨eb⟩ := R.nonempty_iso_objAt hb
    exact R.corners.id_ne_zero (ha.vertex t) (((ea ≪≫ e ≪≫ eb.symm).hom_inv_id).symm.trans
      (by rw [R.corners.hom_eq_zero (ha.vertex t) (hb.vertex t)
        (fun h => hab ((W.vertex t).injective h)) (ea ≪≫ e ≪≫ eb.symm).hom, zero_comp]))
  · exfalso
    have h0 := R.hom_eq_zero hp (R.corners.proj (AtLevel.vertex (a := a) ⟨le_rfl, rfl⟩ t) ≫ e.hom ≫
      R.corners.incl (AtLevel.vertex (a := b) ⟨le_rfl, rfl⟩ t))
    have h1 := congrArg (fun f => R.corners.incl (AtLevel.vertex (a := a) ⟨le_rfl, rfl⟩ t) ≫ f ≫
      R.corners.proj (AtLevel.vertex (a := b) ⟨le_rfl, rfl⟩ t)) h0
    simp only [Category.assoc, R.corners.incl_proj_assoc, R.corners.incl_proj, Category.comp_id,
      zero_comp, comp_zero] at h1
    exact id_nonzero (R.L a) (by rw [← e.hom_inv_id, h1]; exact zero_comp)

end TubaWenzl.WalkFamily
