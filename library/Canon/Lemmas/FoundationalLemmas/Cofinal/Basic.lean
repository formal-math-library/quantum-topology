import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.CofinalOpposite
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Mapping complexes into right fibrations and composites of cofinal maps

The maps over the base into a right fibration form a Kan complex. Restriction along a cofinal map
`p : S ⟶ T` is a homotopy equivalence also for the maps over any further base `T ⟶ U`, because a
right fibration pulls back to a right fibration. So composites of cofinal maps are cofinal, and a
map is cofinal as soon as its composite with a cofinal map before it is. Over a Kan complex, left
and right fibrations agree, so there a map is left cofinal exactly when it is right cofinal.

## Main results

* `FoundationalLemmas.Cofinal.kanComplex_mapOver`: maps over the base form a Kan complex.
* `FoundationalLemmas.Cofinal.isHomotopyEquivalence_precomp`: restriction over a further base.
* `FoundationalLemmas.Cofinal.isCofinal_comp`, `FoundationalLemmas.Cofinal.isCofinal_of_comp`:
  composition and cancellation of cofinal maps.
* `FoundationalLemmas.Cofinal.isLeftCofinal_iff_kanComplex`: left cofinality with the condition
  that both simplicial sets of maps are Kan complexes spelt out.
* `FoundationalLemmas.Cofinal.isLeftCofinal_iff_isRightCofinal`: cofinal maps to Kan complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FoundationalLemmas.Cofinal

variable {S T U X P : SSet.{u}}

/-- For a right fibration `q : X ⟶ T` and any `h : B ⟶ T` the simplicial set of maps from `B` to
`X` over `T` is a Kan complex. -/
theorem kanComplex_mapOver {q : X ⟶ T} (hq : InfinityCat.IsRightFibration q) {B : SSet.{u}}
    (h : B ⟶ T) :
    SSet.KanComplex (mapOver h q) := by
  have := hq.leftFibrations_opFunctor.kanComplex_mapOver (opFunctor.map h)
  obtain ⟨φ, -⟩ := exists_mapOverOpIso h q (j' := opFunctor.map h) rfl
  have : SSet.KanComplex (mapOver h q).op := HigherCat.kanComplex_of_isIso φ.hom
  have : SSet.KanComplex (mapOver h q).op.op := kanComplex_op
  exact @HigherCat.kanComplex_of_isIso _ _ (opFunctorCompOpFunctorIso.app (mapOver h q)).inv _
    ‹SSet.KanComplex (mapOver h q).op.op›

/-- A base change of a right fibration is a right fibration. -/
theorem isRightFibration_of_isPullback {π : P ⟶ T} {g : P ⟶ X} {q : X ⟶ U} {t : T ⟶ U}
    (sq : IsPullback g π q t) (hq : InfinityCat.IsRightFibration q) :
    InfinityCat.IsRightFibration π :=
  (isRightFibration_iff_rlp π).2
    (MorphismProperty.of_isPullback sq ((isRightFibration_iff_rlp q).1 hq))

/-- The maps over `T` into a base change of `q : X ⟶ U` along `t : T ⟶ U` are the maps over `U`
into `q`. -/
def mapOverPullbackIso {π : P ⟶ T} {g : P ⟶ X} {q : X ⟶ U} {t : T ⟶ U}
    (sq : IsPullback g π q t) (p : S ⟶ T) {p' : S ⟶ U} (hp : p ≫ t = p') :
    mapOver p π ≅ mapOver p' q where
  hom :=
    { app := fun n => ↾fun h => ⟨h.1 ≫ g, by
        rw [Category.assoc, sq.w, reassoc_of% h.2, hp]⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun h => Subtype.ext ?_
        exact Category.assoc _ _ _ }
  inv :=
    { app := fun n => ↾fun h => ⟨sq.lift h.1 (fst S _ ≫ p) (by
        rw [h.2, Category.assoc, hp]), sq.lift_snd _ _ _⟩
      naturality := fun n m φ => by
        refine ConcreteCategory.hom_ext _ _ fun h => Subtype.ext (sq.hom_ext ?_ ?_)
        · refine (sq.lift_fst _ _ _).trans ?_
          change _ = ((S ◁ SSet.stdSimplex.map φ.unop) ≫ sq.lift h.1 _ _) ≫ g
          rw [Category.assoc, sq.lift_fst]
          rfl
        · refine (sq.lift_snd _ _ _).trans ?_
          change _ = ((S ◁ SSet.stdSimplex.map φ.unop) ≫ sq.lift h.1 _ _) ≫ π
          rw [Category.assoc, sq.lift_snd, whiskerLeft_fst_assoc] }
  hom_inv_id := by
    ext n h
    refine Subtype.ext (sq.hom_ext ?_ ?_)
    · exact sq.lift_fst _ _ _
    · exact (sq.lift_snd _ _ _).trans h.2.symm
  inv_hom_id := by
    ext n h
    exact Subtype.ext (sq.lift_fst _ _ _)

/-- If `p : S ⟶ T` is cofinal then, for a right fibration `q : X ⟶ U` and a map `t : T ⟶ U`,
composition with `p` is a homotopy equivalence `Map_U(T, X) ⟶ Map_U(S, X)`. -/
theorem isHomotopyEquivalence_precomp {p : S ⟶ T} (hp : IsCofinal p) (t : T ⟶ U) {q : X ⟶ U}
    (hq : InfinityCat.IsRightFibration q) :
    IsHomotopyEquivalence (mapOver.precomp p rfl q : mapOver t q ⟶ mapOver (p ≫ t) q) := by
  have sq := IsPullback.of_hasPullback q t
  refine (hp _ _ (isRightFibration_of_isPullback sq hq)).of_arrow_iso
    (mapOverPullbackIso sq (𝟙 T) (Category.id_comp t)) (mapOverPullbackIso sq p rfl) ?_
  ext n h
  exact Subtype.ext (Category.assoc _ _ _)

/-- Let `p : S ⟶ T` be cofinal. Then the composite `p ≫ p'` is cofinal exactly when `p'` is. -/
theorem isCofinal_comp_iff {p : S ⟶ T} (hp : IsCofinal p) (p' : T ⟶ U) :
    IsCofinal (p ≫ p') ↔ IsCofinal p' := by
  refine forall_congr' fun X => forall_congr' fun q => imp_congr_right fun hq => ?_
  have := kanComplex_mapOver hq (𝟙 U)
  have := kanComplex_mapOver hq p'
  have := kanComplex_mapOver hq (p ≫ p')
  have hw := (isHomotopyEquivalence_precomp hp p' hq).isWeakEquivalence
  rw [← mapOver.restrict_comp_precomp p p' q]
  exact ⟨fun h => isHomotopyEquivalence_of_isWeakEquivalence (hw.of_comp_right h.isWeakEquivalence),
    fun h => isHomotopyEquivalence_of_isWeakEquivalence (h.isWeakEquivalence.comp hw)⟩

/-- A composite of cofinal maps is cofinal. -/
theorem isCofinal_comp {p : S ⟶ T} (hp : IsCofinal p) {p' : T ⟶ U} (hp' : IsCofinal p') :
    IsCofinal (p ≫ p') :=
  (isCofinal_comp_iff hp p').2 hp'

/-- If `p` and `p ≫ p'` are cofinal then so is `p'`. -/
theorem isCofinal_of_comp {p : S ⟶ T} (hp : IsCofinal p) {p' : T ⟶ U}
    (h : IsCofinal (p ≫ p')) : IsCofinal p' :=
  (isCofinal_comp_iff hp p').1 h

/-- A map `p` is left cofinal exactly when, for every right fibration, both simplicial sets of maps
over the base are Kan complexes and restriction along `p` is a homotopy equivalence between
them. -/
theorem isLeftCofinal_iff_kanComplex (p : S ⟶ T) :
    IsLeftCofinal p ↔ ∀ (X : SSet.{u}) (q : X ⟶ T), InfinityCat.IsRightFibration q →
      SSet.KanComplex (mapOver (𝟙 T) q) ∧ SSet.KanComplex (mapOver p q) ∧
        IsHomotopyEquivalence (mapOver.restrict p q) :=
  ⟨fun h X q hq => ⟨kanComplex_mapOver hq _, kanComplex_mapOver hq p, h X q hq⟩,
    fun h X q hq => (h X q hq).2.2⟩

/-- A composite of right cofinal maps is right cofinal. -/
theorem isRightCofinal_comp {p : S ⟶ T} (hp : IsRightCofinal p) {p' : T ⟶ U}
    (hp' : IsRightCofinal p') : IsRightCofinal (p ≫ p') := by
  have h : IsCofinal (opFunctor.map p ≫ opFunctor.map p') := isCofinal_comp hp hp'
  rwa [← Functor.map_comp] at h

/-- If `p` and `p ≫ p'` are right cofinal then so is `p'`. -/
theorem isRightCofinal_of_comp {p : S ⟶ T} (hp : IsRightCofinal p) {p' : T ⟶ U}
    (h : IsRightCofinal (p ≫ p')) : IsRightCofinal p' := by
  have h' : IsCofinal (opFunctor.map (p ≫ p')) := h
  rw [Functor.map_comp] at h'
  exact isCofinal_of_comp hp h'

/-- A right fibration over a Kan complex is a left fibration. -/
theorem leftFibrations_of_isRightFibration [SSet.KanComplex T] {q : X ⟶ T}
    (hq : InfinityCat.IsRightFibration q) : SSet.leftFibrations q := by
  have : SSet.KanComplex T.op := kanComplex_op
  have hop : HomotopicalAlgebra.Fibration (opFunctor.map q) :=
    hq.leftFibrations_opFunctor.fibration_of_kanComplex
  have h : InfinityCat.IsRightFibration (opFunctor.map q) := fun n i hi σ₀ τ h => by
    have := (modelCategoryQuillen.fibration_iff _).1 hop _
      (modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
    have sq : CommSq σ₀ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (opFunctor.map q) τ :=
      ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have : SSet.leftFibrations.{u}.IsStableUnderBaseChange :=
    MorphismProperty.rlp_isStableUnderBaseChange _
  refine (MorphismProperty.arrow_mk_iso_iff SSet.leftFibrations ?_).1 h.leftFibrations_opFunctor
  exact Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app T)
    (opFunctorCompOpFunctorIso.hom.naturality q).symm

/-- A right cofinal map to a Kan complex is left cofinal. -/
theorem isLeftCofinal_of_isRightCofinal [SSet.KanComplex T] {p : S ⟶ T} (hp : IsRightCofinal p) :
    IsLeftCofinal p :=
  fun _ _ hq => hp.isHomotopyEquivalence_restrict (leftFibrations_of_isRightFibration hq)

/-- For a Kan complex `T`, a map `p : S ⟶ T` is left cofinal exactly when it is right cofinal. -/
theorem isLeftCofinal_iff_isRightCofinal [SSet.KanComplex T] (p : S ⟶ T) :
    IsLeftCofinal p ↔ IsRightCofinal p := by
  refine ⟨fun h => ?_, isLeftCofinal_of_isRightCofinal⟩
  have : SSet.KanComplex T.op := kanComplex_op
  refine isLeftCofinal_of_isRightCofinal ?_
  have e : opFunctor.map (opFunctor.map p) =
      ((opFunctorCompOpFunctorIso.app S).hom ≫ p) ≫ (opFunctorCompOpFunctorIso.app T).inv := by
    rw [Iso.eq_comp_inv]
    exact opFunctorCompOpFunctorIso.hom.naturality p
  change IsCofinal (opFunctor.map (opFunctor.map p))
  rw [e]
  exact ((isCofinal_iso_comp_iff _ p).2 h).comp_iso (opFunctorCompOpFunctorIso.app T).symm

end FoundationalLemmas.Cofinal
