/-
The generators of the lower circles and a pushed family split over the two pieces.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed

/-!
# Generators of pushed families

The pushed left circles are in the left core and the right circles of a node in the right core.  So
in a generator with them the α-circles of each piece take a point of its own circles, and by the
numbers of circles one arc takes one of the left and the other one of the right.  The generator is
the pair of a generator of the capped piece of the second arc and one of the left circles.

## Main results

* `FloerTheory.BorderedUniqueness.exists_glue_eq_pushedGenerator`: the splitting.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerAnalysis.Isotopy (bandCurve)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A renumbered ordered tuple. -/
private theorem castTuple_mk {S : Type*} [TopologicalSpace S] {n n' : ℕ} (h : n = n') (f : Fin n → S) :
    castTuple h (SymmetricProductSpace.mk f) = SymmetricProductSpace.mk (f ∘ finCongr h.symm) := by
  subst h
  rfl

/-- **Generators split**: every generator of the glued lower circles and a pushed family is a
tuple of the capped piece of an arc and one of the left piece of the same arc. -/
theorem exists_glue_eq_pushedGenerator {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw c) {v : ℝ}
    (hv : |v| < 1 / 2) (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v c))
    (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v c))
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) :
    ∃ (i : Fin 2) (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus),
      gR ∈ torus (range ∘ (cappedBased L H i).lower) ∩ torus (range ∘ c) ∧
      gL ∈ torus (range ∘ leftLower L H i) ∩ torus (range ∘ bandCurve GB (v, 0)) ∧
      (∃ y : h.diagram.Generator, i ∈ h.diagram.occupied y ∧
        ∀ t, SymmetricProductSpace.mk t = gR → range t = right L H '' y.1) ∧
      z.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) := by
  classical
  obtain ⟨t, ht, htz⟩ : ∃ t : Fin (L.genus + H.genus) → GluedSurface L H,
      (∀ k, t k ∈ range (lowerCircle L H (lowerIndex L H k))) ∧
        SymmetricProductSpace.mk t = z.1 := z.2.1
  obtain ⟨p, hp, hpz⟩ : ∃ p : Fin (L.genus + H.genus) → GluedSurface L H,
      (∀ k, p k ∈ range (pushedWith L H GB v c k)) ∧ SymmetricProductSpace.mk p = z.1 := z.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t p).1 (htz.trans hpz.symm)
  set band : Fin L.genus → Circle → GluedSurface L H := bandCurve GB (v, 0)
  -- the circles in the two cores
  have hdisj : Disjoint (leftCore L H) (rightCore L H) :=
    (disjoint_leftPart_rightPart L H).mono (cores_subset_parts L H).1 (cores_subset_parts L H).2
  have hband : ∀ l, range (band l) ⊆ leftCore L H := fun l => by
    rw [hGL.bands.range_bandCurve]
    rintro _ ⟨s, rfl⟩
    exact interior_subset (not_not.1 (hGL.bands.notMem l _ ((Isotopy.abs_wave_le _ s).trans_lt
      (by simpa using hv.trans one_half_lt_one))))
  have hc : ∀ j, range (c j) ⊆ rightCore L H := fun j => by
    rintro _ ⟨s, rfl⟩
    obtain ⟨h1, h2⟩ := h.system.mem_target j s
    exact ⟨_, notMem_disc H (fun h' => h2 (subset_closure h')) (ball_subset_ball (by norm_num)),
      (right L H).right_inv h1⟩
  -- the point on each lower circle and the circle above it
  let T : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 → GluedSurface L H :=
    fun q => t ((lowerIndex L H).symm q)
  let e : (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin 2 ≃ Fin L.genus ⊕ Fin H.genus :=
    (lowerIndex L H).symm.trans (σ.symm.trans (upperIndex L H))
  have hlow : ∀ q, T q ∈ range (lowerCircle L H q) := fun q => by
    have := ht ((lowerIndex L H).symm q)
    rwa [Equiv.apply_symm_apply] at this
  have hup : ∀ q, T q ∈ range (Sum.elim band c (e q)) := fun q => by
    set k := σ.symm ((lowerIndex L H).symm q) with hk
    have h1 : p k = T q := by rw [hσ, comp_apply, hk, Equiv.apply_symm_apply]
    exact h1 ▸ (hp k : p k ∈ range (pushedWith L H GB v c k))
  have hsideL : ∀ q, (e q).isLeft → T q ∈ leftCore L H := fun q hq => by
    obtain ⟨l, hl⟩ := Sum.isLeft_iff.1 hq
    exact hband l (by simpa [hl] using hup q)
  have hsideR : ∀ q, (e q).isLeft = false → T q ∈ rightCore L H := fun q hq => by
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (by simpa using hq)
    exact hc j (by simpa [hj] using hup q)
  have hal : ∀ a, (e (.inl (.inl a))).isLeft = true := fun a => by
    by_contra hne
    obtain ⟨s, hs⟩ := hlow (.inl (.inl a))
    exact disjoint_left.1 hdisj
      ⟨_, notMem_disc L (alpha_notMem L a s) (ball_subset_ball (by norm_num)), hs⟩
      (hsideR _ (by simpa using hne))
  have har : ∀ a, (e (.inl (.inr a))).isLeft = false := fun a => by
    by_contra hne
    obtain ⟨s, hs⟩ := hlow (.inl (.inr a))
    exact disjoint_left.1 hdisj (hsideL _ (by simpa using hne))
      ⟨_, notMem_disc H (alpha_notMem H a s) (ball_subset_ball (by norm_num)), hs⟩
  -- one arc is on each side
  have hcount : ∑ q, (if (e q).isLeft then 1 else 0 : ℕ) = L.genus := by
    rw [e.sum_comp (fun s => if s.isLeft then 1 else 0), Fintype.sum_sum_type]
    simp
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 2, (e (.inr i)).isLeft = false ∧
      (e (.inr (Fin.rev i))).isLeft = true := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two] at hcount
    simp only [hal, har] at hcount
    cases h0 : (e (.inr 0)).isLeft <;> cases h1 : (e (.inr 1)).isLeft <;>
      simp [h0, h1, AnalyticBorderedDiagram.genus] at hcount
    all_goals first
      | exact ⟨0, h0, h1⟩
      | exact ⟨1, h1, h0⟩
      | omega
  have hleft : ∀ k, ∃ l, e (lowerPlace L H i (.inl k)) = Sum.inl l := fun k => by
    apply Sum.isLeft_iff.1
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    rcases u with u | a <;> simp [lowerPlace, hi', hal]
  have hright : ∀ k, ∃ j, e (lowerPlace L H i (.inr k)) = Sum.inr j := fun k => by
    refine Sum.isRight_iff.1 (Sum.not_isLeft.1 ?_)
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
    rcases u with u | a <;> simp [lowerPlace, cappedIndex, hi, har]
  choose f hf using hleft
  choose g hg using hright
  have hfb : Bijective f := Finite.injective_iff_bijective.1 fun a b hab => Sum.inl_injective
    ((lowerPlace_bijective L H i).1 (e.injective (by rw [hf, hf, hab])))
  have hgb : Bijective g := Finite.injective_iff_bijective.1 fun a b hab => Sum.inr_injective
    ((lowerPlace_bijective L H i).1 (e.injective (by rw [hg, hg, hab])))
  let fe := Equiv.ofBijective f hfb
  let ge := Equiv.ofBijective g hgb
  let tL : Fin L.genus → GluedSurface L H := fun k => T (lowerPlace L H i (.inl k))
  let tR : Fin H.genus → GluedSurface L H := fun k => T (lowerPlace L H i (.inr k))
  have htL : SymmetricProductSpace.mk tL ∈ torus (range ∘ leftLower L H i) ∩
      torus (range ∘ band) := by
    refine ⟨⟨tL, fun k => hlow _, rfl⟩, tL ∘ fe.symm, fun l => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨fe.symm, rfl⟩).symm⟩
    have := hup (lowerPlace L H i (.inl (fe.symm l)))
    rwa [hf, Sum.elim_inl, show f (fe.symm l) = l from fe.apply_symm_apply l] at this
  have htR : SymmetricProductSpace.mk tR ∈ torus (range ∘ (cappedBased L H i).lower) ∩
      torus (range ∘ c) := by
    refine ⟨⟨tR, fun k => hlow _, rfl⟩, tR ∘ ge.symm, fun j => ?_,
      ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ge.symm, rfl⟩).symm⟩
    have := hup (lowerPlace L H i (.inr (ge.symm j)))
    rwa [hg, Sum.elim_inr, show g (ge.symm j) = j from ge.apply_symm_apply j] at this
  -- the generator of the right diagram
  obtain ⟨G, hG⟩ := exists_cappedGenerator_equiv L h.diagram i
  have hu := upper_cappedBased_rightDiagram h.system h.crosses i
  let zR : (cappedBased L h.diagram i).Generator :=
    ⟨SymmetricProductSpace.mk tR, htR.1, by rw [hu]; exact htR.2⟩
  refine ⟨i, _, _, htR, htL, ⟨(G zR).1, (G zR).2, fun s hs => hG zR s hs⟩, ?_⟩
  rw [gluePair_mk, castTuple_mk, ← htz]
  have key : ∀ j : Fin (H.genus + L.genus), Fin.append (Cap.inclusion L H ∘ tR) tL j =
      t ((lowerIndex L H).symm (lowerPlace L H i (finSumFinEquiv.symm j).swap)) := fun j => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp [tL, tR, T, Cap.inclusion]
  exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(finCongr hn).symm.trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans
      ((Equiv.ofBijective _ (lowerPlace_bijective L H i)).trans (lowerIndex L H).symm))),
    funext fun k => key _⟩

end FloerTheory.BorderedUniqueness

end
