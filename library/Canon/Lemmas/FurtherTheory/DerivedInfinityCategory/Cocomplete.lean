import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.DiscreteTails
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SquareTail
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Cocomplete
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedColimit.DiagramComplex
import Canon.Lemmas.InfinityCat.DerivedColimit.ExtensionEdge
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# The derived infinity-category is cocomplete

Every small diagram of fibrant complexes has a universal cocone, and a fibrant replacement of its
apex is initial among the simplices out of the apex into fibrant complexes.  So the derived
infinity-category of a Grothendieck abelian category has pushouts and small coproducts, and hence
all small colimits.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_universal_apex`: the universal cocone.
* `FurtherTheory.DerivedInfinityCategory.isCocomplete_derivedInfinityCategory`: small colimits.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A]

instance : Quasicategory (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) :=
  quasicategory_derivedInfinityCategory A

/-- A monomorphic quasi-isomorphism into a fibrant complex is initial among the simplices out of
its source into fibrant complexes. -/
theorem exists_isStronglyInitial_apexSlice {T R : ChainComplex A ℤ} (hR : IsFibrantComplex A R)
    (i : T ⟶ R) [Mono i] [QuasiIso i] :
    ∃ y : (apexSlice ℤ {M | IsFibrantComplex A M} T) _⦋0⦌, IsStronglyInitial y ∧
      Simplex.obj y.1 1 = R := by
  let y₀ : Simplex ℤ (ChainComplex A ℤ) 1 := (nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((chainMapCycles A).map i))
  refine ⟨⟨y₀, rfl, fun j => ?_⟩, apexSlice.isStronglyInitial_of_isExtensionEdge (R := R)
    (e := ((chainMapCycles A).map i).1) (fun V hV => isExtensionEdge_of_mono_quasiIso i hV) _ rfl ?_,
    rfl⟩
  · obtain rfl := Fin.fin_one_eq_zero j
    exact hR
  · exact heq_of_eq (y₀.rawValue_eq ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0,
      fun t => t.elim0⟩)

variable [IsGrothendieckAbelian.{w} A]

/-- **Every small diagram of fibrant complexes has a universal cocone** whose apex has an initial
simplex into fibrant complexes. -/
theorem exists_universal_apex {K : SSet.{max u v}} [∀ a : ℕ, Small.{w} (K _⦋a⦌)]
    (p : K ⟶ (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v})) :
    ∃ (T : ChainComplex A ℤ) (c : TopCocone (p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι) T)
      (y : (apexSlice ℤ {M | IsFibrantComplex A M} T) _⦋0⦌),
      c.IsUniversal {M | IsFibrantComplex A M} ∧ IsStronglyInitial y := by
  have : HasCoproductsOfShape (Σ a : ℕ, K.nonDegenerate a) A :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} _).symm)
  obtain ⟨c, hc, -⟩ := DiagramComplex.exists_isUniversal
    (p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι)
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have := (hη (DiagramComplex.diagramComplex (p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι))).1
  have := (hη (DiagramComplex.diagramComplex (p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι))).2
  obtain ⟨y, hy, -⟩ := exists_isStronglyInitial_apexSlice (R.obj _).property (η.app
    (DiagramComplex.diagramComplex (p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι)))
  exact ⟨_, c, y, ⟨fun {V} _ => hc.eq_zero (Set.mem_univ V),
    fun {V} _ => hc.exists_comp_eq (Set.mem_univ V)⟩, hy⟩

omit [Abelian A] [IsGrothendieckAbelian.{w} A] in
/-- The span has finitely many simplices in each dimension. -/
theorem small_squareSpan (a : ℕ) : Small.{w} ((squareSpan : SSet.{u}) _⦋a⦌) :=
  small_of_injective (f := fun κ : (squareSpan : SSet.{u}) _⦋a⦌ =>
    ((fun l => coord₁ κ.1 l : Fin (a + 1) → Fin (1 + 1)),
      (fun l => coord₂ κ.1 l : Fin (a + 1) → Fin (1 + 1)))) fun _ _ h =>
    squareSpan_ext fun l => ⟨congrFun (congrArg Prod.fst h) l, congrFun (congrArg Prod.snd h) l⟩

/-- A discrete simplicial set is as small as its set of vertices. -/
theorem small_discreteSSet (J : Type u) [Small.{w} J] (a : ℕ) : Small.{w} ((discreteSSet J) _⦋a⦌) :=
  small_of_surjective (f := fun j => (discreteSSet J).map (X := op ⦋0⦌) (Y := op ⦋a⦌)
    (SimplexCategory.mkHom (OrderHom.const _ 0)).op (point j)) exists_map_point

/-- **Pushouts in the derived infinity-category.** -/
theorem exists_isPushoutSquare_derived (q : (squareSpan : SSet.{max u v}) ⟶ derivedInfinityCategory A) :
    ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A, spanOf z = q ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := small_squareSpan.{w, max u v}
  obtain ⟨T, c, y, hc, hy⟩ := exists_universal_apex.{w} q
  obtain ⟨z, hz, -, -, hpo⟩ := exists_isPushoutSquare_of_isUniversal hc hy
  exact ⟨z, hz, hpo⟩

/-- **Small coproducts in the derived infinity-category.** -/
theorem exists_isStronglyInitial_coproduct_derived (J : Type (max u v)) [Small.{w} J]
    (p : discreteSSet J ⟶ derivedInfinityCategory A) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  have := small_discreteSSet.{w} J
  obtain ⟨T, c, y, hc, hy⟩ := exists_universal_apex.{w} p
  exact exists_isStronglyInitial_discrete hc hy

variable (A) in
/-- **The derived infinity-category of a Grothendieck abelian category is cocomplete.** -/
theorem isCocomplete_derivedInfinityCategory :
    SSet.IsCocomplete.{w} (derivedInfinityCategory A) := by
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  have hspan := hasColimitsOfShape_of_iso_shape (X := derivedInfinityCategory A)
    squareSpanIsoPushout fun q => by
      obtain ⟨z, hz, hpo⟩ := exists_isPushoutSquare_derived q
      exact ⟨_, _, by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp,
        ← hz], (isPushoutSquare_iff_squareSpan z).1 hpo⟩
  intro K hK p
  refine exists_isColimitCocone_of_small
    (fun J _ p => exists_isStronglyInitial_coproduct_derived J p) (fun σ => ?_) K hK p
  obtain ⟨h, x, h₀, hh⟩ := hspan σ
  exact ⟨_, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hh.1).1 hh⟩

end FurtherTheory.DerivedInfinityCategory
