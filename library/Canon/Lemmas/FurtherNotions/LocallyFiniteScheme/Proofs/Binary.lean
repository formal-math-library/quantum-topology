import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Corners
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Part
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Finitary
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Spread
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.ZariskiSquares

/-!
# Finitary points along a Zariski square

A function `r` on an affine derived scheme covers it by the opens where `r` and `1 - r` are
invertible. A point of a derived stack is finitary as soon as its restrictions to these two opens,
and so to their intersection, are: along a filtered colimit the function comes from a stage, and so
does the square of localisations.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isFinitaryAt_of_binary`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization
open SSet hiding π₀
open SSet.Eventual

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras

/-- A function is inverted along an edge of points when the natural element that spreads it out is
so at the end of an edge over it. -/
theorem isUnit_pointMap_of_natural {k : Type u} [CommRing k] {X T B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {q : T ⟶ B} {ρ : ∀ t, pointRing π q t}
    (hρ : IsNaturalElement π q ρ) {y y' : X _⦋0⦌} (d : SSet.Edge y y') {t t' : T _⦋0⦌}
    (ε : SSet.Edge t t') (h : p.app _ d.edge = q.app _ ε.edge) {r : pointRing π p y}
    (hr : ρ t ≍ r) (hu : IsUnit (ρ t')) : IsUnit ((pointMap π p d).hom r) := by
  have hy : p.app _ y' = q.app _ t' :=
    (d.map p).tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans (ε.map q).tgt_eq)
  refine (isUnit_iff_of_heq π hy ?_).2 hu
  exact (pointMap_heq π d ε h hr.symm).trans (heq_of_eq (hρ ε))

/-- The complements of elements that agree in the base agree. -/
theorem one_sub_heq {k : Type u} [CommRing k] {X T B : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {q : T ⟶ B} {y : X _⦋0⦌} {t : T _⦋0⦌}
    (h : q.app _ t = p.app _ y) {a : pointRing π q t} {r : pointRing π p y} (hr : a ≍ r) :
    1 - a ≍ 1 - r := by
  have key : ∀ {b b' : B _⦋0⦌}, b = b' → ∀ (a : pointRing π (𝟙 B) b) (r : pointRing π (𝟙 B) b'),
      a ≍ r → 1 - a ≍ 1 - r := by
    rintro b _ rfl a r hr
    obtain rfl := eq_of_heq hr
    rfl
  exact key h a r hr

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The values of a family of squares at a corner. -/
theorem atCorner_app {T S : SSet.{u + 1}} (ψ : squareShape.{u} ⊗ T ⟶ S)
    (i : WithInitial WalkingCospan) (t : T _⦋0⦌) :
    (atCorner ψ i).app _ t = ψ.app _ (corner i, t) :=
  (lift_comp_app_vertex (W := Over.mk (𝟙 S)) (corner i) t ψ).2

/-- A side of one square of a family. -/
def sideAt {T S : SSet.{u + 1}} (ψ : squareShape.{u} ⊗ T ⟶ S) {i j : WithInitial WalkingCospan}
    (f : i ⟶ j) (t : T _⦋0⦌) : SSet.Edge ((atCorner ψ i).app _ t) ((atCorner ψ j).app _ t) :=
  ((SSet.Edge.mk ((side f).edge, T.σ 0 t) (Prod.ext (side f).src_eq (SSet.Edge.id t).src_eq)
    (Prod.ext (side f).tgt_eq (SSet.Edge.id t).tgt_eq) :
      SSet.Edge (X := squareShape.{u} ⊗ T) (corner i, t) (corner j, t)).map ψ).ofEq
    (atCorner_app ψ i t).symm (atCorner_app ψ j t).symm

/-- **Gluing along two complementary functions.** A point of a derived stack is finitary when its
pushforwards inverting `r`, and those inverting `1 - r`, are. -/
theorem isFinitaryAt_of_binary (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (hY : IsDerivedStack Y.obj) {n : ℕ} {y : Y.points _⦋0⦌}
    (r : pointRing (animatedAlgebras.piZero k) Y.proj y)
    (h₀ : ∀ {y' : Y.points _⦋0⦌} (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom r) → IsFinitaryAt n Y.proj y')
    (h₁ : ∀ {y' : Y.points _⦋0⦌} (d : SSet.Edge y y'),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom (1 - r)) →
        IsFinitaryAt n Y.proj y') :
    IsFinitaryAt n Y.proj y := by
  have := animatedAlgebras.quasicategory k
  intro J _ _ h hn hh
  obtain ⟨j, T, q, hq, ρ, hρ, H, t, hH, hHc, ht⟩ := exists_spread hh r
  refine eventuallyTrivial_of_reached Y.property (nerveMap (tail j)) (exists_edge_tail j) hh.1 ?_
  rw [← hH]
  obtain ⟨ψ, hstar, hl, hr, hloc, htr, hcol⟩ := exists_zariskiSquares hT hq hρ
  have hyt : Y.proj.app _ y = q.app _ t := by
    have h₂ := congrArg (fun m => (ι₁ ≫ m).app (op ⦋0⦌) (tailVertex j)) hH
    simp only [reassoc_of% hHc.1, ι₁_comp_assoc, hh.1, comp_const, const_comp,
      SSet.const_app_vertex] at h₂
    exact h₂.symm
  have hst : ψ.app _ (corner .star, t) = t := by
    rw [← atCorner_app, hstar]
    rfl
  obtain ⟨z, hz, hzt⟩ := exists_diagramPoints_of_value (ψ := ψ ≫ q) (W := Y.obj) Y.property
    (leftAnodyne_const_asSmall WithInitial.starInitial) (b := t) (y := y)
    (hyt.trans (congrArg (q.app (op ⦋0⦌)) hst.symm))
  -- the edges from the apex to the corners
  have hedge : ∀ i : WithInitial WalkingCospan, ∃ (d : SSet.Edge y
      ((diagramPointsValue (ψ ≫ q) Y.obj (corner i)).app _ z))
      (ε : SSet.Edge t ((atCorner ψ i).app _ t)), Y.proj.app _ d.edge = q.app _ ε.edge :=
    fun i => by
    let f := WithInitial.starInitial.to i
    obtain ⟨d, hd⟩ := exists_edge_value (ψ := ψ ≫ q) (W := Y.obj) (side.{u} f) z
    refine ⟨d.ofEq hz rfl, (sideAt ψ f t).ofEq ((atCorner_app ψ _ t).trans hst) rfl, hd.trans ?_⟩
    rw [hzt]
    rfl
  have hone : IsUnit (ρ ((atCorner ψ (.of .one)).app _ t)) := by
    rw [← hρ (sideAt ψ (i := .of .left) (j := .of .one)
      (WithInitial.incl.map WalkingCospan.Hom.inl) t)]
    exact (hl t).map _
  have hfin : ∀ i : WalkingCospan, IsFinitaryAt n Y.proj
      ((diagramPointsValue (ψ ≫ q) Y.obj (corner (.of i))).app _ z) := by
    intro i
    obtain ⟨d, ε, hd⟩ := hedge (.of i)
    match i with
    | .left => exact h₀ d (isUnit_pointMap_of_natural hρ d ε hd ht (hl t))
    | .right =>
      exact h₁ d (isUnit_pointMap_of_natural hρ.one_sub d ε hd (one_sub_heq hyt.symm ht) (hr t))
    | .one => exact h₀ d (isUnit_pointMap_of_natural hρ d ε hd ht hone)
  have hcol' : HasColimitsOfShape (nerve (AsSmall.{u + 1} (Under j))) (animatedAlgebras k) :=
    fun p => by
    obtain ⟨g, x, hg, hx, -⟩ := exists_isColimitCocone_animated
      (isSifted_nerve_asSmall (Under j)) (small_nerve_asSmall (Under j)) p
    exact ⟨g, x, hg, hx⟩
  have hcorner : ∀ i : WalkingCospan, EventuallyTrivial (conePointsBase Y.proj
      (H ≫ atCorner ψ (.of i) ≫ q)
        ((diagramPointsValue (ψ ≫ q) Y.obj (corner (.of i))).app _ z)) (𝟙 _) := by
    intro i
    refine hfin i (Under j) _ (fun v => htr _ n ((ι₀ ≫ H).app _ v) ?_) ?_
    · have h₂ := congrArg (fun m => (ι₀ ≫ m).app (op ⦋0⦌) v) hH
      rw [ι₀_comp_assoc] at h₂
      exact (congrArg (IsTruncated n) h₂).mpr (hn _)
    · have h₂ := hcol (.of i) _ _ (isStronglyInitial_tailVertex j) hcol' H t hHc
      have h₃ : Y.proj.app _ ((diagramPointsValue (ψ ≫ q) Y.obj (corner (.of i))).app _ z) =
          (atCorner ψ (.of i) ≫ q).app _ t := by
        refine (diagramPointsValue_hom_app (ψ := ψ ≫ q) (W := Y.obj) _ z).trans ?_
        rw [hzt]
        exact congrArg (q.app (op ⦋0⦌)) (atCorner_app ψ _ t).symm
      rwa [h₃]
  have : (DerivedGeometry.shapeIncl.{u} WalkingCospan).Faithful := ⟨fun {_ _} _ _ h =>
    ULift.ext _ _ (WithInitial.incl.map_injective (congrArg ULift.down h))⟩
  have hmono : Mono (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) :=
    mono_nerveMap_of_injective _ fun _ _ h =>
      ULift.ext _ _ (WithInitial.of.inj (congrArg ULift.down h))
  refine (eventuallyTrivial_congr ?_ hz).1 (eventuallyTrivial_apex (ψ := ψ ≫ q) (W := Y.obj)
    (D := nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) (t := corner .star) (h := H)
    Y.property (leftAnodyne_const_asSmall WithInitial.starInitial) (hloc Y.obj hY) z ?_ ?_)
  · have h₂ : lift (SSet.const (corner .star)) (𝟙 T) ≫ ψ = 𝟙 T := hstar
    rw [reassoc_of% h₂]
  · rw [hzt]
    exact hHc.1
  · exact hcorner

end FurtherNotions.LocallyFiniteScheme
