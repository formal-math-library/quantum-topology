import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Fibres of products over a base

The fibre at a vertex of the product over the base of two left fibrations is the product of the
fibres.  So its components are the pairs of components, and its projection to one factor is a
weak equivalence when the fibre of the other is weakly contractible.

## Main definitions and results

* `InfinityCat.baseProd`: the product over the base.
* `InfinityCat.baseProd.bijective_mapπ₀`, `InfinityCat.baseProd.componentsEquiv`: components of
  its fibres.
* `InfinityCat.baseProd.isWeakEquivalence_overFibreMap_fst`: contractible fibres of a factor.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}}

/-- The product of two objects over the base. -/
abbrev baseProd (J O : Over B) : Over B :=
  Over.mk (pullback.snd J.hom O.hom ≫ O.hom)

namespace baseProd

variable (J O : Over B)

/-- The first projection. -/
abbrev fst : baseProd J O ⟶ J :=
  Over.homMk (U := baseProd J O) (pullback.fst J.hom O.hom) pullback.condition

/-- The second projection. -/
abbrev snd : baseProd J O ⟶ O :=
  Over.homMk (U := baseProd J O) (pullback.snd J.hom O.hom) rfl

/-- The pair of two maps. -/
abbrev lift {T : Over B} {J O : Over B} (f : T ⟶ J) (g : T ⟶ O) : T ⟶ baseProd J O :=
  Over.homMk (V := baseProd J O) (pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Over.w g))

theorem lift_fst {T : Over B} {J O : Over B} (f : T ⟶ J) (g : T ⟶ O) :
    lift f g ≫ fst J O = f :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem lift_snd {T : Over B} {J O : Over B} (f : T ⟶ J) (g : T ⟶ O) :
    lift f g ≫ snd J O = g :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

theorem comp_lift {T T' : Over B} {J O : Over B} (h : T' ⟶ T) (f : T ⟶ J) (g : T ⟶ O) :
    h ≫ lift f g = lift (h ≫ f) (h ≫ g) :=
  Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _).symm)))

variable {J O}

/-- The exchange of the factors. -/
abbrev swap (J O : Over B) : baseProd J O ⟶ baseProd O J :=
  lift (snd J O) (fst J O)

/-- The product of left fibrations is one. -/
theorem leftFibrations_hom (hJ : leftFibrations J.hom) (hO : leftFibrations O.hom) :
    leftFibrations (baseProd J O).hom :=
  SSet.leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hJ) hO

/-- The fibre of a product over the base to the product of the fibres. -/
def toFibres (v : B _⦋0⦌) :
    pullback (baseProd J O).hom (SSet.const (X := Δ[0]) v) ⟶
      pullback J.hom (SSet.const (X := Δ[0]) v) ⊗ pullback O.hom (SSet.const (X := Δ[0]) v) :=
  CartesianMonoidalCategory.lift (overFibreMap (fst J O) v) (overFibreMap (snd J O) v)

/-- The fibre of a product over the base is the product of the fibres. -/
theorem isIso_toFibres (v : B _⦋0⦌) : IsIso (toFibres (J := J) (O := O) v) := by
  let t := SSet.stdSimplex.isTerminalObj₀.{u}
  have h : (CartesianMonoidalCategory.fst _ _ ≫ pullback.fst J.hom (SSet.const (X := Δ[0]) v)) ≫
      J.hom = (CartesianMonoidalCategory.snd _ _ ≫
        pullback.fst O.hom (SSet.const (X := Δ[0]) v)) ≫ O.hom := by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  let i : pullback J.hom (SSet.const (X := Δ[0]) v) ⊗ pullback O.hom (SSet.const (X := Δ[0]) v) ⟶
      pullback (baseProd J O).hom (SSet.const (X := Δ[0]) v) :=
    pullback.lift (pullback.lift _ _ h) (t.from _) (by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      simp only [Category.assoc, pullback.condition, SSet.comp_const])
  have hJ : overFibreMap (fst J O) v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have hO : overFibreMap (snd J O) v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ :=
    pullback.lift_fst _ _ _
  have hi : i ≫ pullback.fst _ _ = pullback.lift _ _ h := pullback.lift_fst _ _ _
  have hi₁ : (i ≫ pullback.fst _ _) ≫ pullback.fst _ _ =
      CartesianMonoidalCategory.fst _ _ ≫ pullback.fst J.hom (SSet.const (X := Δ[0]) v) :=
    (congrArg (· ≫ pullback.fst _ _) hi).trans (pullback.lift_fst _ _ _)
  have hi₂ : (i ≫ pullback.fst _ _) ≫ pullback.snd _ _ =
      CartesianMonoidalCategory.snd _ _ ≫ pullback.fst O.hom (SSet.const (X := Δ[0]) v) :=
    (congrArg (· ≫ pullback.snd _ _) hi).trans (pullback.lift_snd _ _ _)
  refine ⟨i, ?_, ?_⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (t.hom_ext _ _)
    · rw [Category.id_comp, Category.assoc (toFibres v), Category.assoc (toFibres v)]
      refine (congrArg (toFibres v ≫ ·) hi₁).trans ?_
      exact (CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans hJ
    · rw [Category.id_comp, Category.assoc (toFibres v), Category.assoc (toFibres v)]
      refine (congrArg (toFibres v ≫ ·) hi₂).trans ?_
      exact (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans hO
  · refine CartesianMonoidalCategory.hom_ext _ _ (pullback.hom_ext ?_ (t.hom_ext _ _))
      (pullback.hom_ext ?_ (t.hom_ext _ _))
    · rw [Category.id_comp, Category.assoc i, Category.assoc i]
      refine (congrArg (i ≫ ·) ((CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans hJ)).trans ?_
      exact (Category.assoc _ _ _).symm.trans hi₁
    · rw [Category.id_comp, Category.assoc i, Category.assoc i]
      refine (congrArg (i ≫ ·) ((CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans hO)).trans ?_
      exact (Category.assoc _ _ _).symm.trans hi₂

/-- **The components of a fibre of a product are the pairs of components.** -/
theorem bijective_mapπ₀ (v : B _⦋0⦌) :
    Function.Bijective fun c : SSet.π₀ (pullback (baseProd J O).hom (SSet.const (X := Δ[0]) v)) =>
      (SSet.mapπ₀ (overFibreMap (fst J O) v) c, SSet.mapπ₀ (overFibreMap (snd J O) v) c) := by
  have := isIso_toFibres (J := J) (O := O) v
  let e := asIso (toFibres (J := J) (O := O) v)
  have he : Function.Bijective (SSet.mapπ₀ e.hom) :=
    Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ e.inv,
      fun c => by rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply],
      fun c => by rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply]⟩
  have h := (bijective_mapπ₀_fst_snd _ _).comp he
  simpa only [Function.comp_def, e, asIso_hom, ← SSet.mapπ₀_comp_apply, toFibres,
    CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] using h

/-- The components of a fibre of a product, as pairs of components. -/
def componentsEquiv (v : B _⦋0⦌) :
    SSet.π₀ (pullback (baseProd J O).hom (SSet.const (X := Δ[0]) v)) ≃
      SSet.π₀ (pullback J.hom (SSet.const (X := Δ[0]) v)) ×
        SSet.π₀ (pullback O.hom (SSet.const (X := Δ[0]) v)) :=
  Equiv.ofBijective _ (bijective_mapπ₀ v)

/-- **The projection is a weak equivalence on a fibre** where the other factor has a weakly
contractible one. -/
theorem isWeakEquivalence_overFibreMap_fst [SSet.Quasicategory B] (hJ : leftFibrations J.hom)
    (hO : leftFibrations O.hom) (v : B _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (toUnit (pullback O.hom (SSet.const (X := Δ[0]) v)))) :
    HigherCat.IsWeakEquivalence (overFibreMap (fst J O) v) := by
  have := isIso_toFibres (J := J) (O := O) v
  have := kanComplex_fibre_of_leftFibration hJ v
  have := kanComplex_fibre_of_leftFibration hO v
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  let p := SSet.stdSimplex.isTerminalObj₀.{u}.from (pullback O.hom (SSet.const (X := Δ[0]) v))
  have hp : HigherCat.IsWeakEquivalence p :=
    HigherCat.IsWeakEquivalence.of_comp_right HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
      ((toUnit_unique (p ≫ toUnit _) (toUnit _)) ▸ h)
  have : IsIso (CartesianMonoidalCategory.fst (pullback J.hom (SSet.const (X := Δ[0]) v))
      (Δ[0] : SSet.{u})) :=
    ⟨CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _),
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  have e : overFibreMap (fst J O) v =
      toFibres v ≫ (𝟙 _ ⊗ₘ p) ≫ CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) := by
    simp [toFibres]
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.isWeakEquivalence_tensorHom_of_kanComplex
      (HigherCat.isWeakEquivalence_id _) hp).comp (HigherCat.isWeakEquivalence_of_isIso _))

end baseProd

end InfinityCat

end
