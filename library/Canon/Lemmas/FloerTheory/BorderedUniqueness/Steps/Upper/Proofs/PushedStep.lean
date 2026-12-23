/-
Lemmas only: an upper step through a node with pushed left circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.TwoMaps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed

/-!
# Steps through a pushed middle family

At the ends of an upper step the left circles are not pushed, so the generators over a pair are
the pushed pairs for any sets around the left crossings.  In between the pushed pairs number the
generators over the pairs once, so two maps on pushed pairs give a step.

## Main results

* `FloerTheory.BorderedUniqueness.isPushedPair_of_range`: the pairs without a push.
* `FloerTheory.BorderedUniqueness.exists_pushedNumbering`: the numbering of the middle.
* `FloerTheory.BorderedUniqueness.isStep_of_pushed`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Qw : Set (GluedSurface L H)}
  {c : Fin H.genus → Circle → GluedSurface L H}
  {U : L.Surface → Set (GluedSurface L H)}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The points of a generator of a node are off the interior of the left core. -/
private theorem disjoint_right_generator (h : IsRightNode L H Qw c)
    (hU : ∀ p ∈ crossings L, U p ⊆ interior (leftCore L H)) (y : h.diagram.Generator) {p : L.Surface}
    (hp : p ∈ crossings L) : Disjoint (U p) (right L H '' y.1) := by
  refine disjoint_left.2 fun w hw => ?_
  rintro ⟨v, hv, rfl⟩
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 (generator_subset h.diagram y hv).2
  refine disjoint_left.1 h.system.notMem
    (leftCore_subset_fixedSide (interior_subset (hU p hp hw))) (mem_iUnion.2 ⟨j, s, ?_⟩)
  rw [← hs]
  exact ((right L H).right_inv (h.system.mem_target j s).1).symm

/-- **Without a push** the generator over a pair is its pushed pair. -/
theorem isPushedPair_of_range (h : IsRightNode L H Qw c)
    (hU : ∀ p ∈ crossings L, left L H p ∈ U p ∧ U p ⊆ interior (leftCore L H))
    (hUd : (crossings L).Pairwise (Disjoint on U))
    {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {hd : IsDiagramFamily (gluedBased L H) b}
    {hx : CurveFamily.Crosses (gluedBased L H).lower b}
    (z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
    (x : L.Generator) (y : h.diagram.Generator)
    (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
      range t = left L H '' x.1 ∪ right L H '' y.1) :
    IsPushedPair L H U z.1 x.1 y.1 := by
  intro t ht
  have hr := hz t ht
  obtain ⟨⟨s, hs, hsz⟩, -⟩ := z.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff s t).1 (hsz.trans ht.symm)
  have hinj : Injective t := hσ ▸ Injective.comp (fun i j he => by
    by_contra hne
    exact disjoint_left.1 ((gluedBased L H).lower_disjoint hne) (hs i) (he ▸ hs j)) σ.injective
  refine ⟨fun p hp => ?_, fun w hw => hr.ge (Or.inr hw), fun k => ?_⟩
  · have hpc := generator_subset L x hp
    obtain ⟨k, hk⟩ := hr.ge (Or.inl ⟨p, hp, rfl⟩)
    refine ⟨k, show t k ∈ U p from hk.symm ▸ (hU p hpc).1, fun k' (hk' : t k' ∈ U p) => hinj ?_⟩
    rcases hr.le (mem_range_self k') with ⟨q, hq, hqk⟩ | hy
    · have hqp : q = p := by
        by_contra hne
        exact disjoint_left.1 (hUd (generator_subset L x hq) hpc hne)
          (hU q (generator_subset L x hq)).1 (hqk.symm ▸ hk')
      rw [← hqk, hqp, hk]
    · exact absurd hy (disjoint_left.1 (disjoint_right_generator h (fun p hp => (hU p hp).2) y hpc)
        hk')
  · exact (hr.le (mem_range_self k)).imp (fun ⟨q, hq, hqk⟩ =>
      ⟨q, hq, hqk ▸ (hU q (generator_subset L x hq)).1⟩) id

/-- The right part of a pushed pair is determined. -/
private theorem right_eq (h : IsRightNode L H Qw c)
    (hU : ∀ p ∈ crossings L, U p ⊆ interior (leftCore L H))
    {z : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d} {x x' : L.Generator}
    {y y' : h.diagram.Generator} (hz : IsPushedPair L H U z x.1 y.1)
    (hz' : IsPushedPair L H U z x'.1 y'.1) : y.1 ⊆ y'.1 := fun v hv => by
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z
  obtain ⟨k, hk⟩ := (hz t ht).2.1 ⟨v, hv, rfl⟩
  rcases (hz' t ht).2.2 k with ⟨q, hq, hkq⟩ | ⟨v', hv', hvk⟩
  · exact absurd ⟨v, hv, hk.symm⟩
      (disjoint_left.1 (disjoint_right_generator h hU y (generator_subset L x' hq)) hkq)
  · have hsrc : ∀ {w}, w ∈ crossings h.diagram → w ∈ (right L H).source := fun {w} hw => by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hw.2
      exact (right L H).map_target (h.system.mem_target j s).1
    rwa [(right L H).injOn (hsrc (generator_subset h.diagram y hv))
      (hsrc (generator_subset h.diagram y' hv')) (hk.symm.trans hvk.symm)]

/-- **The numbering of the middle.**  When each pair has one pushed pair the pairs of different
generators have different ones. -/
theorem exists_pushedNumbering (h : IsRightNode L H Qw c)
    (hU : ∀ p ∈ crossings L, U p ⊆ interior (leftCore L H))
    (hUd : (crossings L).Pairwise (Disjoint on U))
    {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {hd : IsDiagramFamily (gluedBased L H) b}
    {hx : CurveFamily.Crosses (gluedBased L H).lower b}
    (hnum : ∀ (x : L.Generator) (y : h.diagram.Generator), leftIdem L x = rightIdem h.diagram y →
      ∃! z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator,
        IsPushedPair L H U z.1 x.1 y.1)
    {A : Type} {eL : A → L.Generator} (heL : Injective eL) :
    ∃ eA : {p : A × MatchedGenerator L h.diagram eL //
        chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
        (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator,
      Injective eA ∧ ∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1 := by
  choose eA heA using fun p : {p : A × MatchedGenerator L h.diagram eL //
    chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} => (hnum (eL p.1.1) p.1.2.1 p.2).exists
  refine ⟨eA, fun p q hpq => ?_, heA⟩
  have hq : IsPushedPair L H U (eA p).1 (eL q.1.1).1 q.1.2.1.1 := hpq ▸ heA q
  refine Subtype.ext (Prod.ext (heL (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_)))
  · exact subset_antisymm
      ((heA p).left_eq hUd (generator_subset L _) (generator_subset L _)
        (fun r hr => disjoint_right_generator h hU q.1.2.1 hr) hq)
      (hq.left_eq hUd (generator_subset L _) (generator_subset L _)
        (fun r hr => disjoint_right_generator h hU p.1.2.1 hr) (heA p))
  · exact subset_antisymm (right_eq h hU (heA p) hq) (right_eq h hU hq (heA p))

/-- **An upper step through a pushed node.** -/
theorem isStep_of_pushed {a₀ a₁ a₂ : Fin H.genus → Circle → GluedSurface L H}
    (h₀ : IsRightNode L H Qw a₀) (h₁ : IsRightNode L H Qw a₁) (h₂ : IsRightNode L H Qw a₂)
    {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hB : IsLeftBands L H B) {v : ℝ}
    (hU : ∀ p ∈ crossings L, left L H p ∈ U p ∧ U p ⊆ interior (leftCore L H))
    (hUd : (crossings L).Pairwise (Disjoint on U))
    (hxx₁ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₀ a₁)
    (h3₁ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₀ ∩ circleSet a₁ = ∅)
    (hxx₂ : CurveFamily.Crosses (S := (gluedBased L H).Surface) a₁ a₂)
    (h3₂ : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a₁ ∩ circleSet a₂ = ∅)
    (hd₀ : IsDiagramFamily (gluedBased L H) (pushedWith L H B 0 a₀))
    (hx₀ : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B 0 a₀))
    (hd₁ : IsDiagramFamily (gluedBased L H) (pushedWith L H B v a₁))
    (hx₁ : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v a₁))
    (hd₂ : IsDiagramFamily (gluedBased L H) (pushedWith L H B 0 a₂))
    (hx₂ : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B 0 a₂))
    (hnum : ∀ (x : L.Generator) (y : h₁.diagram.Generator),
      leftIdem L x = rightIdem h₁.diagram y →
      ∃! z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₁ hx₁).Generator,
        IsPushedPair L H U z.1 x.1 y.1)
    (θ₁ θ₂ : Fin H.genus → GluedSurface L H)
    {R₁ R₂ S₀ S₂ : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop}
    (htri₁ : HasTriangleUnits h₀ h₁ hxx₁ h3₁ θ₁ R₁)
    (htri₂ : HasTriangleUnits h₁ h₂ hxx₂ h3₂ θ₂ R₂)
    (hpair₀ : HasPairUnits h₀ S₀) (hpair₂ : HasPairUnits h₂ S₂)
    {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator) (heL : Injective eL)
    (dA : Matrix A A (ZMod 2))
    (hs₀ : HasSplitCounts L h₀.diagram eL dA) (hs₂ : HasSplitCounts L h₂.diagram eL dA)
    (hmap₁ : ∀ eA eA', (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      HasUpperMap h₀ h₁ hxx₁ h3₁ hd₀ hx₀ hd₁ hx₁ θ₁ eL eA eA')
    (hmap₂ : ∀ eA eA', (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      HasUpperMap h₁ h₂ hxx₂ h3₂ hd₁ hx₁ hd₂ hx₂ θ₂ eL eA eA')
    (hequiv : ∀ [Fintype (MatchedGenerator L h₀.diagram eL)]
      [DecidableEq (MatchedGenerator L h₀.diagram eL)]
      [Fintype (MatchedGenerator L h₁.diagram eL)]
      [Fintype (MatchedGenerator L h₂.diagram eL)]
      [DecidableEq (MatchedGenerator L h₂.diagram eL)]
      (G : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₁.diagram eL) (ZMod 2))
      (G' : Matrix (MatchedGenerator L h₁.diagram eL) (MatchedGenerator L h₂.diagram eL) (ZMod 2))
      (dR₀ : Matrix (MatchedGenerator L h₀.diagram eL) (MatchedGenerator L h₀.diagram eL)
        (ZMod 2))
      (dR₂ : Matrix (MatchedGenerator L h₂.diagram eL) (MatchedGenerator L h₂.diagram eL)
        (ZMod 2)),
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₁.diagram) G →
      IsIdemCompatible (matchedIdem L h₁.diagram) (matchedIdem L h₂.diagram) G' →
      IsIdemCompatible (matchedIdem L h₀.diagram) (matchedIdem L h₀.diagram) dR₀ →
      IsIdemCompatible (matchedIdem L h₂.diagram) (matchedIdem L h₂.diagram) dR₂ →
      IsTriangleCount h₀ h₁ θ₁ R₁ eL G → IsTriangleCount h₁ h₂ θ₂ R₂ eL G' →
      IsDiscCount h₀ S₀ eL dR₀ → IsDiscCount h₂ S₂ eL dR₂ →
      dR₀ * dR₀ = 0 → dR₂ * dR₂ = 0 → dR₀ * (G * G') = (G * G') * dR₂ →
      IsMatrixEquivalence (matchedIdem L h₀.diagram) dR₀ (matchedIdem L h₂.diagram) dR₂
        (G * G')) :
    IsStep L h₀.diagram h₂.diagram eL dA univ := by
  obtain ⟨eA₁, hinj, heA₁⟩ := exists_pushedNumbering h₁ (fun p hp => (hU p hp).2) hUd hnum heL
  exact isStep_of_twoMaps h₀ h₁ h₂ hxx₁ h3₁ hxx₂ h3₂ hd₀ hx₀ hd₁ hx₁ hd₂ hx₂
    (range_pushedWith_zero hB) (range_pushedWith_zero hB) θ₁ θ₂ htri₁ htri₂ hpair₀ hpair₂ eL dA
    hs₀ hs₂ eA₁ hinj
    (fun eA he => hmap₁ eA eA₁ (fun p => isPushedPair_of_range h₀ hU hUd (eA p) (eL p.1.1)
      p.1.2.1 (he p)) heA₁)
    (fun eA he => hmap₂ eA₁ eA heA₁ fun p => isPushedPair_of_range h₂ hU hUd (eA p) (eL p.1.1)
      p.1.2.1 (he p))
    hequiv

end FloerTheory.BorderedUniqueness

end
