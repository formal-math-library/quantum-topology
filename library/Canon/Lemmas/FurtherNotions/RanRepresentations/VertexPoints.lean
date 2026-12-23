import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues
import Canon.Lemmas.FurtherNotions.RanRepresentations.TargetPoints

/-!
# Points over identities

Let `g : D ⥤ O` be a functor to a category of operators whose values have one position.  The points
over the parts of a single value `g d` are those over its identity, which has the identity of `d` as
map to its target.  This is where the points over operations with a map to their target are read.

## Main definitions and results

* `FurtherNotions.identityUnder`: the points over the identity.
* `FurtherNotions.TargetPoints.exists_isIso_toReplacement`: they are the points over the parts.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat InfinityCat.replacement
  LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O}
  {W K : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (d : D) (r : Fin (π.obj (g.obj d)).card)

/-- The identity of an object, with the identity as map to the target. -/
abbrev identityObject : OperationUnder (g ⋙ π) d :=
  ⟨Operation.identity (π := g ⋙ π) d r, 𝟙 d⟩

/-- The points over the identity of a value, with the identity as map to the target. -/
def identityUnder : operationPoints ω (Operation.identity (g.obj d) r) ⟶ underPoints g ω d :=
  pullback.lift (SSet.const (nerveEquiv.symm (identityObject d r))) (pullback.snd _ _) (by
    have e : (Operation.along g π).obj (Operation.identity (π := g ⋙ π) d r) =
        Operation.identity (g.obj d) r :=
      congrArg (fun f => (⟨g.obj d, g.obj d, f, r⟩ : Operation π)) (g.map_id d)
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ pullback.condition)
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ e))

/-- They are the points over the image of the identity. -/
theorem identityUnder_toImage :
    identityUnder ω d r ≫ underPoints.toImage ω d = identityPoints ω d r := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (identityUnder ω d r ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pullback.lift_fst _ _ _)).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))))
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  · exact (Category.assoc _ _ _).trans ((congrArg (identityUnder ω d r ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
        (pullback.lift_snd _ _ _).symm))

variable {ω d r} (hr : ∀ s, s = r)

include hr in
/-- The points over the parts of a single value are those over its identity. -/
private theorem exists_isIso_toIdentity :
    ∃ t : partPoints ω (ComposableArrows.mk₀ d ⋙ g) ⟶
      operationPoints ω (Operation.identity (g.obj d) r),
        IsIso t ∧ t ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have key : ∀ {σ : ComposableArrows O 0} (_ : σ = constChain (g.obj d) 0),
      ∃ t : partPoints ω σ ⟶ operationPoints ω (Operation.identity (g.obj d) r),
        IsIso t ∧ t ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rintro _ rfl
    exact ⟨partPoints.toIdentity hr ω 0, LanglandsTheory.SpectralFibre.isIso_toIdentity_zero hr ω,
      pullback.lift_snd _ _ _⟩
  exact key (ComposableArrows.ext₀ rfl)

include hr in
/-- A chain of parts of a single value is constant. -/
private theorem eq_const_part {n : ℕ}
    (F : ComposableArrows (SubOperation π (ComposableArrows.mk₀ d ⋙ g)) n) :
    F = (Functor.const _).obj ⟨0, 0, 0, le_rfl, le_rfl, r⟩ := by
  have key : ∀ x : SubOperation π (ComposableArrows.mk₀ d ⋙ g),
      x = ⟨0, 0, 0, le_rfl, le_rfl, r⟩ := by
    rintro ⟨a, b, c, _, _, s⟩
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := hr s
    rfl
  exact CategoryTheory.Functor.ext (fun _ => key _) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _

namespace TargetPoints

variable {ζ : imagePoints g ω ⟶ K} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K} (Λ : TargetPoints ζ ε)

include hr in
/-- The points over a chain of parts of a single value. -/
private theorem underSimplex_mk₀ {n : SimplexCategory}
    {F : ComposableArrows (SubOperation π (ComposableArrows.mk₀ d ⋙ g)) n.len}
    {z : SSet.stdSimplex.obj n ⟶ partPoints ω (ComposableArrows.mk₀ d ⋙ g)}
    (hF : z ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm F)
    {t : partPoints ω (ComposableArrows.mk₀ d ⋙ g) ⟶
      operationPoints ω (Operation.identity (g.obj d) r)}
    (ht : t ≫ pullback.snd _ _ = pullback.snd _ _) :
    underSimplex hF = z ≫ t ≫ identityUnder ω d r := by
  obtain rfl := eq_const_part hr F
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _)))).trans
        ((SSet.comp_const _ _).trans ?_))
    exact SSet.yonedaEquiv.injective (Eq.trans rfl (SSet.yonedaEquiv.apply_symm_apply _).symm)
  · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _)).trans ht)))

include hr in
/-- **The points over the parts of a single value are those over its identity.** -/
theorem exists_isIso_toReplacement :
    ∃ t : partPoints ω (ComposableArrows.mk₀ d ⋙ g) ⟶
      operationPoints ω (Operation.identity (g.obj d) r), IsIso t ∧
        Λ.labelledPoints.map (ComposableArrows.mk₀ d) =
          (t ≫ identityUnder ω d r ≫ Λ.map d) ≫ inclusion P (ULiftHom.objUp d) := by
  obtain ⟨t, ht, h⟩ := exists_isIso_toIdentity (ω := ω) hr
  refine ⟨t, ht, SSet.hom_ext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  refine ReplacementSimplex.ext rfl (heq_of_eq ?_)
  have e := (congrArg (· ≫ Λ.map d) (underSimplex_mk₀ hr (parts_eq x) h)).trans
    (Category.assoc _ _ _)
  refine (congrArg SSet.yonedaEquiv e).trans ((SSet.yonedaEquiv_comp _ _).trans ?_)
  exact congrArg ((t ≫ identityUnder ω d r ≫ Λ.map d).app s) (SSet.yonedaEquiv.apply_symm_apply x)

end TargetPoints

end FurtherNotions

end
