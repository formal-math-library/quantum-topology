import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Restriction of maps over a base to a vertex

Maps over a base restrict at a vertex of their source to the fibre, by evaluation.  Into a left
fibration this is a Kan fibration, and whether its fibres are weakly contractible passes along
maps of Kan fibrations by weak equivalences, the point moved within its component.

## Main definitions

* `InfinityCat.mapOver.restrictVertex`

## Main results

* `InfinityCat.mapOver.restrictVertex_fst`
* `InfinityCat.mapOver.restrictVertex_comp_map`
* `SSet.leftFibrations.fibration_restrictVertex`
* `HigherCat.isWeakEquivalence_toUnit_pullback_iff_of_map`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

variable {K T X : SSet.{u}} (h : K ⟶ T) (q : X ⟶ T) (x : K _⦋0⦌) {t : T _⦋0⦌}
  (hx : SSet.const (X := Δ[0]) x ≫ h = SSet.const t)

/-- Restriction of maps over the base to a vertex of their source. -/
def restrictVertex : mapOver h q ⟶ pullback q (SSet.const (X := Δ[0]) t) :=
  precomp (SSet.const x) hx q ≫ (pointIso q t).hom

/-- It is evaluation at the vertex. -/
theorem restrictVertex_fst :
    restrictVertex h q x hx ≫ pullback.fst q (SSet.const (X := Δ[0]) t) =
      lift (SSet.const x) (𝟙 _) ≫ ev h q := by
  rw [restrictVertex, Category.assoc, pointIso, pullback.lift_fst, ← Category.assoc,
    show precomp (SSet.const x) hx q ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (Δ[0] ◁ precomp (SSet.const x) hx q) from
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
    Category.assoc, whiskerLeft_precomp_ev, ← Category.assoc]
  refine congrArg (· ≫ ev h q) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
  rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.comp_const]

variable {T' X' : SSet.{u}} (q' : X' ⟶ T') (ψ : X ⟶ X') {w : T ⟶ T'} {t' : T' _⦋0⦌}

/-- Restriction to a vertex is natural in the map to the base. -/
theorem restrictVertex_comp_map (hψ : ψ ≫ q' = q ≫ w)
    (hx' : SSet.const (X := Δ[0]) x ≫ h ≫ w = SSet.const t')
    (ht : SSet.const (X := Δ[0]) t ≫ w = 𝟙 _ ≫ SSet.const t')
    (hev : (ev h q ≫ ψ) ≫ q' = fst _ _ ≫ h ≫ w) :
    restrictVertex h q x hx ≫ pullback.map q (SSet.const (X := Δ[0]) t) q'
        (SSet.const (X := Δ[0]) t') ψ (𝟙 _) w hψ.symm ht =
      curry (h ≫ w) q' (ev h q ≫ ψ) hev ≫ restrictVertex (h ≫ w) q' x hx' := by
  let c := curry (h ≫ w) q' (ev h q ≫ ψ) hev
  let κ : ∀ Z : SSet.{u}, Z ⟶ K := fun _ ↦ SSet.const x
  have hl : c ≫ lift (κ _) (𝟙 _) = lift (κ _) (𝟙 _) ≫ (K ◁ c) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      simp only [κ, Category.assoc, whiskerLeft_fst, lift_fst]
      exact SSet.comp_const c _) (by simp)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (restrictVertex h q x hx ≫ ·)
    (pullback.lift_fst _ _ _)).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ)
    (restrictVertex_fst _ _ _ _)).trans (Category.assoc _ _ _))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (c ≫ ·) (restrictVertex_fst _ _ _ _))).symm
  exact (congrArg (lift (κ _) (𝟙 _) ≫ ·) (whiskerLeft_curry_ev _ _ _ hev).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev _ _) hl.symm).trans
      (Category.assoc _ _ _)))

end InfinityCat.mapOver

namespace SSet.leftFibrations

variable {K T X : SSet.{u}} (h : K ⟶ T) {q : X ⟶ T}

/-- Into a left fibration restriction to a vertex is a Kan fibration. -/
theorem fibration_restrictVertex (hq : leftFibrations q) (x : K _⦋0⦌) {t : T _⦋0⦌}
    (hx : SSet.const (X := Δ[0]) x ≫ h = SSet.const t) :
    Fibration (InfinityCat.mapOver.restrictVertex h q x hx) := by
  have : Mono (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have := hq.fibration_precomp (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) hx
  unfold InfinityCat.mapOver.restrictVertex
  infer_instance

end SSet.leftFibrations

namespace HigherCat

variable {X Z X' Z' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z] [SSet.KanComplex X']
  [SSet.KanComplex Z'] {f : X ⟶ Z} {f' : X' ⟶ Z'} [Fibration f] [Fibration f'] {α : X ⟶ X'}
  {γ : Z ⟶ Z'}

/-- Whether the fibre of a Kan fibration is weakly contractible passes along a map of Kan
fibrations by weak equivalences, the point moved within its component. -/
theorem isWeakEquivalence_toUnit_pullback_iff_of_map (hα : IsWeakEquivalence α)
    (hγ : IsWeakEquivalence γ) (w : f ≫ γ = α ≫ f') {y : Δ[0] ⟶ Z} {y' : Δ[0] ⟶ Z'}
    (hy : SSet.π₀.mk (SSet.yonedaEquiv (y ≫ γ)) = SSet.π₀.mk (SSet.yonedaEquiv y')) :
    IsWeakEquivalence (toUnit (pullback f y)) ↔ IsWeakEquivalence (toUnit (pullback f' y')) := by
  have := kanComplex_stdSimplex_zero.{u}
  have e : ∀ z : Δ[0] ⟶ Z', IsWeakEquivalence (toUnit (pullback f' z)) ↔
      IsWeakEquivalence (toUnit (hoPullback f' z)) := fun z ↦ isWeakEquivalence_toUnit_iff
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback f' z))
  refine (isWeakEquivalence_toUnit_iff (Export.isWeakEquivalence_pullback_map (f := f) (g := y)
    (f' := f') (g' := y ≫ γ) hα (isWeakEquivalence_id _) hγ w (Category.id_comp _).symm)).trans ?_
  rw [e, e]
  exact ⟨isWeakEquivalence_toUnit_hoPullback_congr f' hy,
    isWeakEquivalence_toUnit_hoPullback_congr f' hy.symm⟩

end HigherCat

end
