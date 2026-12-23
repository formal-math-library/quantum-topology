import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.Stable.CofiberPullback
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquaresOpposite

/-!
# Pullback squares of spaces as strict squares with fibrations

Every pullback square of spaces is joined by a cylinder, whose components at the corners are
homotopy equivalences, to a cartesian square of Kan complexes whose two maps into the last
corner are Kan fibrations: its cospan is naturally equivalent to the cospan of such a square,
and pullback squares with equivalent cospans are equivalent.

## Main results

* `FoundationalLemmas.SigmaInfinity.areNaturallyEquivalent_of_isPullbackSquare`
* `FoundationalLemmas.SigmaInfinity.exists_squareCospan_to_horn`
* `FoundationalLemmas.SigmaInfinity.exists_fibrantPullback_cylinder`
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat CoherentNerve

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- The reversal of the square on the span. -/
def spanToOpCospan : (squareSpan.{u} : SSet.{u}) ⟶ (squareCospan.{u} : SSet.{u}).op where
  app d := ↾fun x => opObjEquiv.symm
    (⟨opObjEquiv (InfinityCat.squareReverse.app d x.1), x.2.symm.imp
      (fun h l => (congrArg Fin.rev (h l.rev)).trans rfl)
      fun h l => (congrArg Fin.rev (h l.rev)).trans rfl⟩ : (squareCospan.{u} : SSet.{u}).obj d)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => congrArg opObjEquiv.symm
    (Subtype.ext (congrArg opObjEquiv (NatTrans.naturality_apply InfinityCat.squareReverse θ x.1)))

/-- The span of a reversed square is the reversal of its cospan. -/
theorem squareSpan_ι_comp_opSquare {X : SSet.{u}} (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    squareSpan.ι ≫ opSquare z = spanToOpCospan ≫ opFunctor.map (squareCospan.ι ≫ z) := rfl

/-- **Pullback squares with naturally equivalent cospans are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isPullbackSquare {C : SSet.{u}} [Quasicategory C]
    {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h' : IsPullbackSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z'))
    (e : AreNaturallyEquivalent (squareCospan.ι ≫ z) (squareCospan.ι ≫ z')) :
    AreNaturallyEquivalent z z' := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare] at h h'
  have hop : AreNaturallyEquivalent (squareSpan.ι ≫ opSquare z') (squareSpan.ι ≫ opSquare z) := by
    rw [squareSpan_ι_comp_opSquare, squareSpan_ι_comp_opSquare]
    exact e.op.comp_left spanToOpCospan
  have hsq := ((areNaturallyEquivalent_of_isPushoutSquare h' h hop).op.comp_left
    InfinityCat.squareReverse).comp_right (opFunctorCompOpFunctorIso.hom.app C)
  rw [← opSquare_opSquare z, ← opSquare_opSquare z']
  exact hsq

attribute [local instance 2000] Preorder.smallCategory

/-- The cospan of the square is carried by the horn: a point on the right or lower side comes
from one of the two arms. -/
theorem exists_squareCospan_to_horn :
    ∃ r : (squareCospan.{u} : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}),
      r ≫ ι₁ ≫ cospanCollapse = squareCospan.ι := by
  let j : (Λ[2, 2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := ι₁ ≫ cospanCollapse
  have : ∀ d, Mono (j.app d) := fun d => by
    refine (mono_iff_injective _).2 fun y y' hy => Subtype.ext ?_
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    have h := congrArg (fun z => CoherentNerve.squareVertices z l) hy
    have h' := (CoherentNerve.cospanCollapse_apply _ _ l).symm.trans
      (h.trans (CoherentNerve.cospanCollapse_apply _ _ l))
    have key : ∀ a b : Fin 3,
        (min (CoherentNerve.cospanCorner a).1 1, min (CoherentNerve.cospanCorner a).2 1) =
          (min (CoherentNerve.cospanCorner b).1 1, min (CoherentNerve.cospanCorner b).2 1) →
        a = b := by decide
    exact key _ _ h'
  have : Mono j := NatTrans.mono_of_mono_app j
  have h₂ : horn₂₂.ι₀₂ ≫ j = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    rw [← ι₁_comp_assoc, ι₀₂_cospanCollapse, comp_lift, ι₁_snd]
    refine congrArg (lift _) ?_
    ext d a
    exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  have h₁ : horn₂₂.ι₁₂ ≫ j = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [← ι₁_comp_assoc, ι₁₂_cospanCollapse, comp_lift, ι₁_snd]
    refine congrArg (lift · _) ?_
    ext d a
    exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  have hle : squareCospan ≤ Subcomplex.range j := by
    rintro d ⟨a, b⟩ (ha | hb)
    · refine ⟨horn₂₂.ι₀₂.app d b, ?_⟩
      rw [← NatTrans.comp_app_apply, h₂]
      exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => (ha l).symm) rfl
    · refine ⟨horn₂₂.ι₁₂.app d a, ?_⟩
      rw [← NatTrans.comp_app_apply, h₁]
      exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (hb l).symm)
  refine ⟨Subcomplex.homOfLE hle ≫ inv (Subcomplex.toRange j), ?_⟩
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι j).symm)).trans
    (Subcomplex.homOfLE_ι hle)

/-- **Every pullback square of spaces is joined to a cartesian square of Kan complexes with
fibrations into the last corner.** -/
theorem exists_fibrantPullback_cylinder
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u})
    (hs : IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    ∃ (S : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u})
      (H : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}),
      IsFibrantPullback S ∧ ι₀ ≫ H = s ∧ ι₁ ≫ H = CoherentNerve.strictSquare S ∧
      ∀ i j : Fin 2, InfinityCat.IsHomotopyEquivalence (SSet.infinityCategoryOfSpaces.edgeMap
        (SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex i j)) (𝟙 Δ[1]) ≫ H))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨r, hr⟩ := exists_squareCospan_to_horn.{u + 1}
  obtain ⟨S, hS, he⟩ := exists_fibrantPullback_cospan (ι₁ ≫ cospanCollapse ≫ s)
  have e := he.comp_left r
  rw [reassoc_of% hr, reassoc_of% hr] at e
  obtain ⟨H, h₀, h₁, hH⟩ :=
    areNaturallyEquivalent_of_isPullbackSquare hs (isPullbackSquare_strictSquare hS) e
  exact ⟨S, H, hS, h₀, h₁, fun i j => (isHomotopyEquivalence_edgeMap_iff _).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk _).2
      ((isInvertibleEdge_iff_isIso_class _).1 (hH (unitSquareVertex i j))))⟩

end FoundationalLemmas.SigmaInfinity
