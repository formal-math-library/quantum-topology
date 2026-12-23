/-
A tuple over a pair of generators is the pair of their points in the two pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.SplitGenerators

/-!
# Tuples over pairs of generators

A generator of the glued lower circles and a pushed family over a pair of generators of the two
pieces splits as a tuple of the right core, which runs over the points of the right generator,
and one of the left core, with one point near each point of the left one.  So the arc of the
splitting is occupied by the right generator and the other arc by the left one.

## Main results

* `FloerTheory.BorderedUniqueness.IsPushedPair.exists_eq_glue`: the splitting over a pair.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerAnalysis.Isotopy (bandCurve)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The points of a tuple are the values of an ordering. -/
private theorem mem_points_mk_iff {S : Type*} [TopologicalSpace S] {n : ℕ} (f : Fin n → S)
    {s : S} :
    s ∈ points (SymmetricProductSpace.mk f) ↔ s ∈ range f := by
  rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn, Set.mem_range]

/-- **A tuple over a pair of generators is the pair of their points in the two parts.**  On the
arc of the splitting the right tuple runs over the right generator; the left one is determined
by the sets of the points of the left generator. -/
theorem IsPushedPair.exists_eq_glue {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c) {v : ℝ}
    (hv : |v| < 1 / 2) {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c)}
    {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c)}
    (hn : H.genus + L.genus = (gluedBased L H).d) {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U))
    (hleft : ∀ i, ∀ z ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)),
      ∃ x : L.Generator, Fin.rev i ∈ L.occupied x ∧ ∀ t, SymmetricProductSpace.mk t = z →
        (∀ p ∈ x.1, ∃! k, t k ∈ U p) ∧ ∀ k, ∃ p ∈ x.1, t k ∈ U p)
    {z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator} {x : L.Generator}
    {y : h.diagram.Generator} (hz : IsPushedPair L H U z.1 x.1 y.1) :
    ∃ (i : Fin 2) (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      i ∈ h.diagram.occupied y ∧ Fin.rev i ∈ L.occupied x ∧
      gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c) ∧
      gL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
      (∀ t, SymmetricProductSpace.mk t = gR → range t = right L H '' y.1) ∧
      z.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) ∧
      ∀ {ps : Fin L.genus → L.Surface} {xs : Fin L.genus → GluedSurface L H},
        range ps = x.1 → Injective ps →
        (∀ p ∈ L.alphaSet ∩ L.betaSet, (circleSet (leftLower L H i) ∩
          circleSet (bandCurve GB (v, 0)) ∩ U p).Subsingleton) →
        (∀ l, xs l ∈ circleSet (leftLower L H i) ∩ circleSet (bandCurve GB (v, 0)) ∩ U (ps l)) →
        gL = SymmetricProductSpace.mk xs := by
  obtain ⟨i, gR, gL, hgR, hgL, ⟨y', hy'i, hy'⟩, heq⟩ :=
    exists_glue_eq_pushedGenerator hGL h hv hd hx hn z
  obtain ⟨x', hx'i, hx'⟩ := hleft i gL hgL
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
  obtain ⟨tR, rfl⟩ := SymmetricProductSpace.mk_surjective gR
  obtain ⟨tL, rfl⟩ := SymmetricProductSpace.mk_surjective gL
  obtain ⟨hz1, hz2, hz3⟩ := hz t ht
  obtain ⟨hx1, hx2⟩ := hx' tL rfl
  have htR := hy' tR rfl
  -- the points of the pair
  have hpts : ∀ s, s ∈ range t ↔ s ∈ range tR ∨ s ∈ range tL := fun s => by
    have hp := (congrArg points (ht.trans heq)).trans
      ((points_castTuple hn _).trans (points_gluePair _ _))
    refine (mem_points_mk_iff t).symm.trans (((congrArg (s ∈ ·) hp).to_iff).trans ?_)
    refine Multiset.mem_add.trans ((or_congr ?_ (mem_points_mk_iff tL)))
    refine Multiset.mem_map.trans ⟨?_, fun hs => ⟨s, (mem_points_mk_iff tR).2 hs, rfl⟩⟩
    rintro ⟨r, hr, rfl⟩
    exact (mem_points_mk_iff tR).1 hr
  -- the two cores
  have hcores : Disjoint (leftCore L H) (rightCore L H) :=
    (disjoint_leftPart_rightPart L H).mono (cores_subset_parts L H).1 (cores_subset_parts L H).2
  have hsrc : ∀ q : h.diagram.Generator, ∀ r ∈ q.1,
      r ∈ (right L H).source ∧ right L H r ∈ rightCore L H := fun q r hr => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (q.2.1 hr).2
    obtain ⟨h1, h2⟩ := h.system.mem_target j s
    exact ⟨(right L H).map_target h1,
      ⟨_, notMem_disc H (fun h' => h2 (subset_closure h')) (ball_subset_ball (by norm_num)), rfl⟩⟩
  have htLc : ∀ k, tL k ∈ leftCore L H := fun k => by
    obtain ⟨p, hp, hk⟩ := hx2 k
    exact interior_subset ((hU p ⟨(x'.2.1 hp).1.1, (x'.2.1 hp).2⟩).2.2 hk)
  have hC : ∀ {q : L.Generator}, q.1 ⊆ L.alphaSet ∩ L.betaSet := fun {q} p hp =>
    ⟨(q.2.1 hp).1.1, (q.2.1 hp).2⟩
  have hnot : ∀ p ∈ x.1, ∀ r ∈ y.1, right L H r ∉ U p := fun p hp r hr hrU =>
    disjoint_left.1 hcores (interior_subset ((hU p (hC hp)).2.2 hrU)) (hsrc y r hr).2
  -- the right points
  have hyR : right L H '' y.1 = right L H '' y'.1 := by
    rw [← htR]
    refine Subset.antisymm (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨r, hr, rfl⟩ := hs
      refine ((hpts _).1 (hz2 ⟨r, hr, rfl⟩)).resolve_right fun ⟨k, hk⟩ => ?_
      exact disjoint_left.1 hcores (hk ▸ htLc k) (hsrc y r hr).2
    · obtain ⟨k, hk⟩ := (hpts s).2 (Or.inl hs)
      obtain ⟨r, hr, hrs⟩ := (htR ▸ hs : s ∈ right L H '' y'.1)
      rcases hz3 k with ⟨p, hp, hkp⟩ | hy
      · rw [hk] at hkp
        exact absurd (hsrc y' r hr).2 fun hr' => disjoint_left.1 hcores
          (interior_subset ((hU p (hC hp)).2.2 hkp)) (hrs ▸ hr')
      · exact hk ▸ hy
  obtain rfl : y = y' := Subtype.ext (((right L H).injOn.image_eq_image_iff
    (fun r hr => (hsrc y r hr).1) fun r hr => (hsrc y' r hr).1).1 hyR)
  -- the left points
  have hleftpt : ∀ k, ∃ p ∈ x.1, tL k ∈ U p := fun k => by
    obtain ⟨l, hl⟩ := (hpts _).2 (Or.inr ⟨k, rfl⟩)
    rcases hz3 l with ⟨p, hp, hlp⟩ | ⟨r, hr, hrl⟩
    · exact ⟨p, hp, hl ▸ hlp⟩
    · exact absurd (hsrc y r hr).2 fun hr' => disjoint_left.1 hcores (htLc k)
        (by rwa [hrl, hl] at hr')
  have heqp : ∀ {p p' : L.Surface} {s : GluedSurface L H}, p ∈ L.alphaSet ∩ L.betaSet →
      p' ∈ L.alphaSet ∩ L.betaSet → s ∈ U p → s ∈ U p' → p = p' := fun hp hp' hs hs' => by
    by_contra hne
    exact disjoint_left.1 (hUd hp hp' hne) hs hs'
  obtain rfl : x = x' := Subtype.ext <| Subset.antisymm (fun p hp => by
      obtain ⟨l, hl, -⟩ := hz1 p hp
      rcases (hpts _).1 ⟨l, rfl⟩ with hlR | ⟨k, hk⟩
      · obtain ⟨r, hr, hrl⟩ := (htR ▸ hlR : t l ∈ right L H '' y.1)
        exact absurd (hrl ▸ hl) (hnot p hp r hr)
      · obtain ⟨p', hp', hkp⟩ := hx2 k
        exact (heqp (hC hp') (hC hp) hkp (hk ▸ hl)) ▸ hp')
    fun p hp => by
      obtain ⟨k, hk, -⟩ := hx1 p hp
      obtain ⟨p', hp', hkp⟩ := hleftpt k
      exact (heqp (hC hp') (hC hp) hkp hk) ▸ hp'
  refine ⟨i, _, _, hy'i, hx'i, hgR, hgL, hy', heq, fun {ps xs} hps hpi hsub hxs => ?_⟩
  -- the left tuple is the given one
  have hone : ∀ l, ps l ∈ x.1 := fun l => hps ▸ mem_range_self l
  choose f hf using fun l => hx1 (ps l) (hone l)
  have hfb : Bijective f := Finite.injective_iff_bijective.1 fun a b hab => hpi
    (heqp (hC (hone a)) (hC (hone b)) (hf a).1 (hab ▸ (hf b).1))
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨Equiv.ofBijective f hfb, funext fun l => ?_⟩
  refine Eq.symm ?_
  refine hsub (ps l) (hC (hone l)) ⟨⟨?_, ?_⟩, (hf l).1⟩ (hxs l)
  · obtain ⟨s, hs, hst⟩ := hgL.1
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hst.symm
    refine mem_iUnion.2 ⟨π.symm (f l), ?_⟩
    have h1 : s (π.symm (f l)) = tL (f l) :=
      (congrFun hπ _).trans (congrArg tL (π.apply_symm_apply _))
    exact h1 ▸ hs _
  · obtain ⟨s, hs, hst⟩ := hgL.2
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hst.symm
    refine mem_iUnion.2 ⟨π.symm (f l), ?_⟩
    have h1 : s (π.symm (f l)) = tL (f l) :=
      (congrFun hπ _).trans (congrArg tL (π.apply_symm_apply _))
    exact h1 ▸ hs _

end FloerTheory.BorderedUniqueness

end
