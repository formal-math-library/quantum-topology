import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityTwo.PointwiseInvertible
import Canon.Lemmas.InfinityTwo.ReplacementMap

/-!
# The replacement is equivalent to the simplicial object

The identity is initial among the simplices of a standard simplex. So the value at it is an
equivalence from the diagrams of the shape of a simplex to a level, and the map to the replacement
is inverse to it.

## Main results

* `AdditionalLemmas.InfinityTwo.exists_toReplacement_isEquivalence`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

noncomputable section

namespace AdditionalLemmas.InfinityTwo

variable {T : SimplicialObject SSet.{u}} {n : SimplexCategory}

variable (T n) in
/-- The inclusion of a level into the total space. -/
abbrev levelIncl : T.obj (op n) ⟶ totalSpace T :=
  valueIncl (seqDiagram T) (AsSmall.up.obj (op n))

variable (T n) in
/-- A level is the fibre of the total space. -/
theorem isPullback_levelIncl :
    IsPullback (levelIncl T n) (SSet.stdSimplex.isTerminalObj₀.from _) (totalSpace.proj T)
      (SSet.const (objVertex (AsSmall.up.obj (op n)))) := by
  refine (InfinityCat.isPullback_fibre_point (totalSpace.proj T ≫ 𝟙 _) _).of_iso
    (fibreValueIso (seqDiagram T) (𝟙 _) _).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact (Category.comp_id _).trans ((Iso.inv_comp_eq _).2 rfl).symm

variable (n) in
/-- The identity, as a simplex of the standard simplex. -/
abbrev identitySimplex : (stdSimplex.obj n : SSet.{u}).Elements :=
  ⟨op n, stdSimplex.objEquiv.symm (𝟙 n)⟩

variable (n) in
/-- The identity is initial among the simplices of the standard simplex. -/
def isInitialIdentitySimplex : IsInitial (identitySimplex.{u} n) :=
  IsInitial.ofUniqueHom (fun x => ⟨(stdSimplex.objEquiv x.2).op,
    stdSimplex.objEquiv.injective (Category.comp_id (stdSimplex.objEquiv x.2))⟩)
    fun _ f => CategoryOfElements.ext _ _ _ ((congrArg Quiver.Hom.op
      (Category.comp_id f.1.unop)).symm.trans (congrArg (fun z => (stdSimplex.objEquiv z).op) f.2))

/-- The family of restrictions at the identity is the inclusion of the level. -/
theorem restrictionFamily_identitySimplex :
    lift (SSet.const (nerveEquiv.symm (identitySimplex n))) (𝟙 _) ≫ restrictionFamily T n =
      levelIncl T n := by
  refine hom_ext (F := seqDiagram T) (b := SSet.const (objVertex (AsSmall.up.obj (op n)))) ?_
    (valueIncl_proj _) fun k x => ?_
  · rw [Category.assoc]
    refine (congrArg (_ ≫ ·) restrictionFamily_proj).trans ((lift_fst_assoc _ _ _).trans ?_)
    rfl
  · let c : (nerve (stdSimplex.obj n : SSet.{u}).Elements).obj (op k) :=
      (SSet.const (nerveEquiv.symm (identitySimplex n)) : T.obj (op n) ⟶ _).app (op k) x
    refine (congrArg (fun φ : Family _ _ => φ.val k (c, x))
      (InfinityCat.RelativeNerve.constantsFamily (F := seqDiagram T)
        (simplicesProj (stdSimplex.obj n)) (lastRestriction T)
          lastRestriction_comp).ofHom_toHom).trans (Eq.trans ?_ (congrArg (fun φ : Family _ _ =>
          φ.val k x) (constFamily (seqDiagram T) (AsSmall.up.obj (op n))).ofHom_toHom).symm)
    exact congrArg (fun g : T.obj (op n) ⟶ T.obj (op n) => g.app (op k) x) (T.map_id (op n))

/-- **The map to the replacement is an equivalence in every level.** -/
theorem exists_toReplacement_isEquivalence (hT : ∀ a, Quasicategory (T.obj a)) :
    ∃ c : T ⟶ replacement T, ∀ a, InfinityCat.IsEquivalence (c.app a) := by
  obtain ⟨c, hc⟩ := exists_toReplacement hT
  refine ⟨c, fun ⟨n⟩ => ?_⟩
  have hv : InfinityCat.IsStronglyInitial (nerveEquiv.symm (identitySimplex.{u} n)) := fun m σ hσ =>
    InfinityCat.nerve_boundary_extension_of_isInitial (isInitialIdentitySimplex n) m σ hσ
  obtain ⟨e, he, hr⟩ : ∃ e : (replacement T).obj (op n) ⟶ T.obj (op n), e ≫ levelIncl T n =
      lift (SSet.const (nerveEquiv.symm (identitySimplex n))) (𝟙 _) ≫
        MonoidalClosed.uncurry (levelFamily T n) ∧
          (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
    obtain ⟨e, -, he, hr⟩ := (isCoCartesianFibration_totalSpace
      hT).exists_evaluation_trivialFibration_of_isStronglyInitial hv (Z := Δ[0])
        (g := fst _ Δ[0] ≫ simplicesProj (stdSimplex.obj n)) (isPullback_levelIncl T n)
    exact ⟨e, he, hr⟩
  have := hT (op n)
  have := (isReedyFibrant_replacement hT).quasicategory (op n)
  have h : c.app (op n) ≫ e = 𝟙 _ := by
    refine (isPullback_levelIncl T n).hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (c.app (op n) ≫ ·) he).trans
      ((InfinityCat.comp_lift_const_assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)))
    refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_natural_left _ _).symm).trans ?_
    rw [hc, MonoidalClosed.uncurry_curry]
    exact restrictionFamily_identitySimplex
  exact (InfinityCat.isEquivalence_of_trivialFibration e fun m =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)).of_comp_right
      (h ▸ InfinityCat.isEquivalence_of_isIso (𝟙 _))

end AdditionalLemmas.InfinityTwo
