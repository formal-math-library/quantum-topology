/-
Functors between relative nerves, read on the values of the diagrams.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue

/-!
# Functors between relative nerves, on the values

A functor between the relative nerves of two diagrams `P` and `Q` over the nerve of the index
category restricts to functors `P i ⟶ Q i` between the values. For an arrow `f : i ⟶ j` it sends the
coCartesian lifts of `f` to arrows over `f`. These give a natural transformation between two functors
`P i ⟶ Q j`, from the value at `i` followed by `Q f` to `P f` followed by the value at `j`.

## Main definitions and results

* `AdditionalLemmas.RelativeNerve.valueMap`: the functor between the values at an object. It is the only
  one compatible with the inclusions of the values
  (`AdditionalLemmas.RelativeNerve.eq_valueMap_iff`).
* `AdditionalLemmas.RelativeNerve.arrowCell`: the natural transformation at an arrow, with its two ends
  `AdditionalLemmas.RelativeNerve.ι₀_arrowCell` and `AdditionalLemmas.RelativeNerve.ι₁_arrowCell`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas.RelativeNerve

noncomputable section

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {P Q : I ⥤ SSet.{u}}

variable (σ : relativeNerve P ⟶ relativeNerve Q)
  (hσ : σ ≫ Export.relativeNerve.proj Q = Export.relativeNerve.proj P)

/-- The functor between the values at `i` that a functor of relative nerves over the nerve of the
index category restricts to. -/
def valueMap (i : I) : P.obj i ⟶ Q.obj i :=
  Subcomplex.lift (valueIncl P i ≫ σ) (InfinityCat.range_le_fibre _ _ _ (by
    rw [Category.assoc, Category.comp_id, hσ, valueIncl_proj]; rfl)) ≫
      fibreToValue Q (𝟙 (nerve I)) i

/-- The functor between the values is the restriction of the functor of relative nerves. -/
theorem valueMap_valueIncl (i : I) : valueMap σ hσ i ≫ valueIncl Q i = valueIncl P i ≫ σ := by
  have h : fibreToValue Q (𝟙 (nerve I)) i ≫ valueIncl Q i = (InfinityCat.fibre _ _).ι :=
    congrArg (· ≫ (InfinityCat.fibre _ _).ι) (fibreValueIso Q (𝟙 (nerve I)) i).inv_hom_id
  rw [valueMap, Category.assoc, h, Subcomplex.lift_ι]

/-- A functor between the values is the restriction exactly when it is compatible with the
inclusions of the values. -/
theorem eq_valueMap_iff (i : I) (v : P.obj i ⟶ Q.obj i) :
    v = valueMap σ hσ i ↔ v ≫ valueIncl Q i = valueIncl P i ≫ σ := by
  have h : (fibreValueIso Q (𝟙 (nerve I)) i).hom ≫ (InfinityCat.fibre _ _).ι = valueIncl Q i := rfl
  have : Mono (valueIncl Q i) := h ▸ mono_comp _ _
  rw [← valueMap_valueIncl σ hσ, cancel_mono]

variable {i j : I} (f : i ⟶ j)

/-- The natural transformation that a functor of relative nerves over the nerve of the index
category has at an arrow `f : i ⟶ j`. It comes from the images of the coCartesian lifts of `f`. -/
def arrowCell : P.obj i ⊗ Δ[1] ⟶ Q.obj j :=
  pushEdge f (snd _ _) (pushHom P f ≫ σ) (by rw [Category.assoc, hσ, pushHom_proj])

/-- The natural transformation at `f` starts at the value at `i` followed by `Q f`. -/
theorem ι₀_arrowCell : ι₀ ≫ arrowCell σ hσ f = valueMap σ hσ i ≫ Q.map f := by
  have h : ι₀ ≫ pushHom P f ≫ σ = valueMap σ hσ i ≫ valueIncl Q i := by
    rw [valueMap_valueIncl, ← Category.assoc, ι₀_pushHom]
  refine (comp_pushLast' _ ι₀ _ rfl h ?_).trans (pushEdge_zero _ _ _)
  rw [← h, Category.assoc, Category.assoc, hσ, pushHom_proj]
  rfl

/-- The natural transformation at `f` ends at `P f` followed by the value at `j`. -/
theorem ι₁_arrowCell : ι₁ ≫ arrowCell σ hσ f = P.map f ≫ valueMap σ hσ j := by
  have h : ι₁ ≫ pushHom P f ≫ σ = (P.map f ≫ valueMap σ hσ j) ≫ valueIncl Q j := by
    rw [Category.assoc, valueMap_valueIncl, ← Category.assoc, ι₁_pushHom, Category.assoc]
  refine (comp_pushLast' _ ι₁ _ rfl h ?_).trans (pushEdge_one _ _ _)
  rw [← h, Category.assoc, Category.assoc, hσ, pushHom_proj]
  rfl

/-! ### The map of a natural transformation -/

variable (α : P ⟶ Q)

/-- On the values the map of relative nerves given by a natural transformation is its component. -/
theorem valueMap_nerveMapNat : valueMap (nerveMapNat α) (nerveMapNat_proj α) i = α.app i :=
  ((eq_valueMap_iff _ _ i _).2 (valueIncl_nerveMapNat α i).symm).symm

/-- The coCartesian lifts of `f`, pushed to the value at the target, are constant. -/
theorem pushEdge_pushHom : pushEdge f (snd _ _) (pushHom P f) (pushHom_proj f) =
    fst _ _ ≫ P.map f := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  have h : (Family.ofHom (pushHom P f) (pushHom_proj f)).val k.unop a =
      (pushFamily P f).val k.unop a :=
    congrArg (fun φ : Family _ P => φ.val k.unop a) (pushFamily P f).ofHom_toHom
  refine (pushLast_app _ _ _ (pushHom_proj f) k.unop a).trans ?_
  refine (congrArg ((P.map _).app k) h).trans ((map_map_apply P _ _ a.1).trans ?_)
  refine congrArg (fun g : i ⟶ j => (P.map g).app k a.1) ?_
  refine (congrArg ((homEdge f).map (homOfLE _) ≫ ·) (toLast_homEdge f a.2)).trans ?_
  exact ((homEdge f).map_comp _ _).symm

/-- At an arrow the map of relative nerves given by a natural transformation has the identity
transformation. -/
theorem arrowCell_nerveMapNat : arrowCell (nerveMapNat α) (nerveMapNat_proj α) f =
    fst _ _ ≫ P.map f ≫ α.app j := by
  refine (pushLast_nerveMapNat α _ _ (pushHom P f) (pushHom_proj f) _).trans ?_
  exact (congrArg (· ≫ α.app j) (pushEdge_pushHom f)).trans (Category.assoc _ _ _)

end

end AdditionalLemmas.RelativeNerve
