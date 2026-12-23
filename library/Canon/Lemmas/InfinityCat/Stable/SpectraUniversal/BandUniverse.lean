import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# The cylinder of the band in larger universes

The lift of the opposite of the cylinder of the band is that of the larger universe, and this
identification respects the squares of the band and the collapse of the cylinder on the span.

## Main results

* `InfinityFoundations.uliftCylinder_spanCollapse_bandSquare`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

/-- The band of a larger universe. -/
def bandMap : Band.{u} → Band.{max u v} := fun p => ⟨p.down⟩

/-- The band of the smaller universe. -/
def bandMapInv : Band.{max u v} → Band.{u} := fun p => ⟨p.down⟩

theorem bandMap_monotone : Monotone bandMap.{v, u} := fun _ _ h => h

theorem bandMapInv_monotone : Monotone bandMapInv.{v, u} := fun _ _ h => h

/-- The lift of the opposite of the cylinder of the band. -/
def bandOpIso :
    uliftFunctor.{v}.obj (nerve Band.{u} ⊗ Δ[1]).op ≅ (nerve Band.{max u v} ⊗ Δ[1]).op :=
  opFunctor.mapIso <|
    Ulift.tensorIso _ _ ≪≫
      ((NatIso.ofComponents (fun _ => Equiv.toIso
          { toFun := fun x => x.down ⋙ (bandMap_monotone.{v, u}).functor
            invFun := fun y => ⟨y ⋙ (bandMapInv_monotone.{v, u}).functor⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }) fun _ => rfl :
          uliftFunctor.{v}.obj (nerve Band.{u}) ≅ nerve Band.{max u v}) ⊗ᵢ
        Ulift.simplexIso.{v} ⦋1⦌)

/-- The lift of a square. -/
def squareUliftIso : uliftFunctor.{v}.obj (Δ[1] ⊗ Δ[1] : SSet.{u}) ≅
    (Δ[1] ⊗ Δ[1] : SSet.{max u v}) :=
  Ulift.tensorIso _ _ ≪≫ (Ulift.simplexIso.{v} ⦋1⦌ ⊗ᵢ Ulift.simplexIso.{v} ⦋1⦌)

/-- The lift of the span. -/
def spanUliftIso : uliftFunctor.{v}.obj (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 0] : SSet.{max u v}) :=
  Ulift.subcomplexIso (Ulift.simplexIso.{v} ⦋2⦌) _ _ fun _ _ => Iff.rfl

/-- The lift of a reversed square of the band is that of the larger universe. -/
theorem uliftMap_opSquare_bandSquare (k : ℕ) :
    uliftFunctor.{v}.map (InfinityCat.opSquare (bandSquare.{u} k)) ≫ bandOpIso.{v, u}.hom =
      squareUliftIso.{v, u}.hom ≫ InfinityCat.opSquare (bandSquare.{max u v} k) := by
  ext m s
  refine Prod.ext ?_ ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  · exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The lift of the collapse of the cylinder on the span is that of the larger universe. -/
theorem uliftCylinder_spanCollapse :
    InfinityCat.uliftCylinder.{v} (InfinityCat.spanCollapse.{u}) ≫ squareUliftIso.{v, u}.hom =
      (spanUliftIso.{v, u}.hom ▷ Δ[1]) ≫ InfinityCat.spanCollapse := by
  rw [← cancel_epi (spanUliftIso.{v, u}.inv ▷ Δ[1]), ← comp_whiskerRight_assoc,
    Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]
  refine (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{max u v}))).hom_ext ?_ ?_
  · refine Eq.trans ?_ InfinityCat.ι₀₁_spanCollapse.symm
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_)
    have h := congrArg (fun φ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] => φ.app m
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a),
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t)))
      InfinityCat.ι₀₁_spanCollapse.{u}
    refine Eq.trans (congrArg (fun z => squareUliftIso.{v, u}.hom.app m (ULift.up z))
      (?_ : _ = (lift InfinityCat.squareMax (snd _ _) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app m
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a),
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t)))) ?_
    · exact Eq.trans (congrArg (InfinityCat.spanCollapse.{u}.app m)
        (Prod.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)) rfl)) h
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · refine Eq.trans ?_ InfinityCat.ι₀₂_spanCollapse.symm
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun ⟨a, t⟩ => ?_)
    have h := congrArg (fun φ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] => φ.app m
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a),
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t)))
      InfinityCat.ι₀₂_spanCollapse.{u}
    refine Eq.trans (congrArg (fun z => squareUliftIso.{v, u}.hom.app m (ULift.up z))
      (?_ : _ = (lift (snd _ _) InfinityCat.squareMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _).app m
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a),
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t)))) ?_
    · exact Eq.trans (congrArg (InfinityCat.spanCollapse.{u}.app m)
        (Prod.ext (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)) rfl)) h
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- A vertex of a square of the band in the larger universe. -/
theorem bandOpIso_app_bandSquare (k : ℕ) (a b : Fin 2) :
    bandOpIso.{v, u}.hom.app _
        (ULift.up (opObjEquiv.symm ((bandSquare.{u} k).app _ (unitSquareVertex a b)))) =
      opObjEquiv.symm ((bandSquare.{max u v} k).app _ (unitSquareVertex a b)) :=
  Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
    (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The final corner of a reversed square of the band in the larger universe. -/
theorem bandOpIso_app_opSquare (k : ℕ) :
    bandOpIso.{v, u}.hom.app _ (ULift.up
        ((InfinityCat.opSquare (bandSquare.{u} k)).app _ (unitSquareVertex 1 1))) =
      (InfinityCat.opSquare (bandSquare.{max u v} k)).app _ (unitSquareVertex 1 1) := by
  rw [InfinityCat.opSquare_app_vertex, InfinityCat.opSquare_app_vertex, bandOpIso_app_bandSquare]

/-- **The collapsed squares of the band in a larger universe.** -/
theorem uliftCylinder_spanCollapse_bandSquare (k : ℕ) :
    InfinityCat.uliftCylinder.{v}
        (InfinityCat.spanCollapse ≫ InfinityCat.opSquare (bandSquare.{u} k)) ≫
        bandOpIso.{v, u}.hom =
      (spanUliftIso.{v, u}.hom ▷ Δ[1]) ≫
        InfinityCat.spanCollapse ≫ InfinityCat.opSquare (bandSquare.{max u v} k) := by
  rw [InfinityCat.uliftCylinder_comp, Category.assoc, uliftMap_opSquare_bandSquare,
    reassoc_of% uliftCylinder_spanCollapse]

end InfinityFoundations
