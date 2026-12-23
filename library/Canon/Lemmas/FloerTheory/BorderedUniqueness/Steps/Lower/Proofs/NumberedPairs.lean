/-
Lemmas only: the glued pairs over right tuples.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Numbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.WaveNumbering

/-!
# Glued pairs over right tuples

A right generator occupies one arc, and its points form a tuple of the capped piece of that arc.
A left generator with the same idempotent occupies the other arc, so beside this tuple its points
form one of the piece left to it, and the glued pair is the two tuples glued.  Different pairs give
different glued generators, as the two cores are disjoint.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.numberedPairs`: the glued pairs, split into the two tuples.
-/

open Set Function HeegaardFloer
open BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Numbered pairs.**  Glued pairs over right tuples with the points of their right generators are
told apart, their right tuples are generators of the capped pieces, and the left tuples lie beside
them. -/
theorem numberedPairs {A : Type} {eL : A → L.Generator} (heL : Injective eL)
    {r : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
    (hr : ∀ y, (r y).1 ∈ H.occupied y.1 ∧
      ∀ t, SymmetricProductSpace.mk t = (r y).2 → range t = right L H '' y.1.1)
    {e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (gluedBased L H).Generator}
    (he : ∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) :
    Injective e ∧
    (∀ y y' : MatchedGenerator L H eL, (r y).1 = (r y').1 →
      matchedIdem L H y = matchedIdem L H y') ∧
    (∀ y, (r y).2 ∈ torus (range ∘ cappedSelect (gluedBased L H).lower (r y).1) ∩
      torus (range ∘ (cappedBased L H (r y).1).upper)) ∧
    ∀ p, ∃ gL : Fin L.genus → GluedSurface L H,
      (∀ l, gL l ∈ range (leftSelect (gluedBased L H).lower (r p.1.2).1 l)) ∧
      SymmetricProductSpace.mk gL ∈ torus (range ∘ leftUpper L H) ∧
      (∀ l, gL l ∈ interior (leftCore L H)) ∧ range gL = left L H '' (eL p.1.1).1 ∧
      (e p).1 = pieceGlue (r p.1.2).2 (SymmetricProductSpace.mk gL) := by
  classical
  -- tuples with the same points
  have hrangeEq : ∀ {d : ℕ} {a b : Fin d → GluedSurface L H},
      SymmetricProductSpace.mk a = SymmetricProductSpace.mk b → range a = range b := fun h => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact (σ.surjective.range_comp _).symm
  have hperm : ∀ {d : ℕ} {a b : Fin d → GluedSurface L H}, Injective a → range a = range b →
      SymmetricProductSpace.mk a = SymmetricProductSpace.mk b := fun {d a b} ha h => by
    choose f hf using fun k => (h ▸ mem_range_self k : a k ∈ range b)
    have hbij : Bijective f := Finite.injective_iff_bijective.1 fun i j hij =>
      ha ((hf i).symm.trans ((congrArg b hij).trans (hf j)))
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(Equiv.ofBijective f hbij).symm,
      funext fun k => ((hf _).symm.trans
        (congrArg b ((Equiv.ofBijective f hbij).apply_symm_apply k))).symm⟩
  -- the arc of a right tuple is the one its generator occupies
  have harc : ∀ y, H.occupied y.1 = {(r y).1} := fun y => by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)
    have h : (r y).1 = i := Finset.mem_singleton.1 (hi ▸ (hr y).1)
    rw [hi, h]
  -- the tuple of a right generator
  have hright : ∀ y : MatchedGenerator L H eL,
      (r y).2 ∈ torus (range ∘ cappedSelect (gluedBased L H).lower (r y).1) ∩
        torus (range ∘ (cappedBased L H (r y).1).upper) ∧
      ∃ t, SymmetricProductSpace.mk t = (r y).2 ∧ range t = right L H '' y.1.1 ∧
        range t ⊆ interior (rightCore L H) := fun y => by
    obtain ⟨e', he'⟩ := exists_cappedGenerator_equiv L H (r y).1
    obtain ⟨⟨t, ht, htz⟩, u, hu, huz⟩ := (e'.symm ⟨y.1, (hr y).1⟩).2
    have hinj : Injective t := fun a b hab => by_contra fun hne =>
      disjoint_left.1 ((cappedBased L H (r y).1).lower_disjoint hne) (ht a) (hab ▸ ht b)
    have hrange : range t = right L H '' y.1.1 :=
      (he' _ t htz).trans (by rw [Equiv.apply_symm_apply])
    obtain ⟨s, hs⟩ := SymmetricProductSpace.mk_surjective (r y).2
    have heq : SymmetricProductSpace.mk t = (r y).2 :=
      (hperm hinj (hrange.trans ((hr y).2 s hs).symm)).trans hs
    refine ⟨⟨⟨t, fun k => ?_, heq⟩, ⟨u, hu, (huz.trans htz.symm).trans heq⟩⟩, t, heq, hrange,
      (hrangeEq (huz.trans htz.symm)).symm.trans_subset (range_subset_iff.2 fun k =>
        (isSplitPiece_cappedBased L H (r y).1).upper_subset k (hu k))⟩
    show t k ∈ range ((gluedBased L H).lower (pieceLower L H (r y).1 (.inr k)))
    rw [lower_pieceLower]
    exact ht k
  have hupL : ∀ l, range (leftUpper L H l) ⊆ interior (leftCore L H) := fun l =>
    (congrArg range (upper_pieceUpper L H (.inl l)).symm).trans_subset
      ((isSplitPiece_cappedBased L H 0).upper_left l)
  -- the tuple of a left generator beside it
  have hleft : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
      ∃ gL : Fin L.genus → GluedSurface L H,
      (∀ l, gL l ∈ range (leftSelect (gluedBased L H).lower (r p.1.2).1 l)) ∧
      SymmetricProductSpace.mk gL ∈ torus (range ∘ leftUpper L H) ∧
      (∀ l, gL l ∈ interior (leftCore L H)) ∧ range gL = left L H '' (eL p.1.1).1 := fun p => by
    have hocc : Fin.rev (r p.1.2).1 ∈ L.occupied (eL p.1.1) := by
      have h := p.2
      have hy := (hr p.1.2).1
      simp only [chosenIdem, matchedIdem, leftIdem, rightIdem] at h
      have h1 := mem_occupied_iff_notMem (eL p.1.1) (i := 1) (j := 0) (by decide)
      have h2 := mem_occupied_iff_notMem p.1.2.1 (i := 1) (j := 0) (by decide)
      generalize (r p.1.2).1 = i at hy
      fin_cases i <;> by_cases h3 : (0 : Fin 2) ∈ L.occupied (eL p.1.1) <;>
        by_cases h4 : (1 : Fin 2) ∈ H.occupied p.1.2.1 <;> simp_all
    obtain ⟨e', he'⟩ := exists_leftGenerator_equiv L H (r p.1.2).1
    obtain ⟨⟨t, ht, htz⟩, u, hu, huz⟩ := (e'.symm ⟨eL p.1.1, hocc⟩).2
    refine ⟨t, fun l => ?_, ⟨u, hu, huz.trans htz.symm⟩, fun l => ?_,
      (he' _ t htz).trans (by rw [Equiv.apply_symm_apply])⟩
    · show t l ∈ range ((gluedBased L H).lower (pieceLower L H (r p.1.2).1 (.inl l)))
      rw [show (gluedBased L H).lower (pieceLower L H (r p.1.2).1 (.inl l)) =
        lowerCircle L H (lowerPlace L H (r p.1.2).1 (.inl l)) from
          congrArg (lowerCircle L H) (Equiv.apply_symm_apply (lowerIndex L H) _)]
      exact ht l
    · obtain ⟨l', hl'⟩ := (hrangeEq (huz.trans htz.symm)).superset (mem_range_self l)
      exact hl' ▸ hupL l' (hu l')
  refine ⟨fun p p' h => ?_, fun y y' h => ?_, fun y => (hright y).1, fun p => ?_⟩
  · -- the points determine the pair
    obtain ⟨w, -, hw⟩ := (e p).2.1
    have heq := (he p w hw).symm.trans (he p' w (hw.trans (congrArg Subtype.val h)))
    have hLsub : ∀ p : {p : A × MatchedGenerator L H eL //
        chosenIdem L eL p.1 = matchedIdem L H p.2},
        left L H '' (eL p.1.1).1 ⊆ interior (leftCore L H) := fun p => by
      obtain ⟨g, -, -, hg, hgr⟩ := hleft p
      exact hgr ▸ range_subset_iff.2 hg
    have hRsub : ∀ y : MatchedGenerator L H eL,
        right L H '' y.1.1 ⊆ interior (rightCore L H) := fun y => by
      obtain ⟨-, g, -, hgr, hg⟩ := hright y
      exact hgr ▸ hg
    have hcores : Disjoint (interior (leftCore L H)) (interior (rightCore L H)) :=
      ((disjoint_leftPart_rightPart L H).mono (cores_subset_parts L H).1
        (cores_subset_parts L H).2).mono interior_subset interior_subset
    have h1 := congrArg (· ∩ interior (leftCore L H)) heq
    have h2 := congrArg (· ∩ interior (rightCore L H)) heq
    simp only [union_inter_distrib_right, inter_eq_left.2 (hLsub p), inter_eq_left.2 (hLsub p'),
      ((hcores.mono_right (hRsub p.1.2)).symm).inter_eq,
      ((hcores.mono_right (hRsub p'.1.2)).symm).inter_eq, union_empty] at h1
    simp only [union_inter_distrib_right, inter_eq_left.2 (hRsub p.1.2),
      inter_eq_left.2 (hRsub p'.1.2), (hcores.mono_left (hLsub p)).inter_eq,
      (hcores.mono_left (hLsub p')).inter_eq, empty_union] at h2
    have hsrc : ∀ x : L.Generator, x.1 ⊆ (left L H).source := fun x q hq => mem_piece L H
      (notMem_disc L (crossings_notMem L (generator_subset L x hq))
        (Metric.ball_subset_ball (by norm_num)))
    have hsrc' : ∀ y : H.Generator, y.1 ⊆ (right L H).source := fun y q hq => mem_piece' L H
      (notMem_disc H (crossings_notMem H (generator_subset H y hq))
        (Metric.ball_subset_ball (by norm_num)))
    refine Subtype.ext (Prod.ext (heL (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_)))
    · exact ((left L H).injOn.image_eq_image_iff (hsrc _) (hsrc _)).1 h1
    · exact ((right L H).injOn.image_eq_image_iff (hsrc' _) (hsrc' _)).1 h2
  · -- one arc, one idempotent
    simp only [matchedIdem, rightIdem, harc y, harc y', h]
  · -- the glued tuples
    obtain ⟨gL, hgLl, hgLu, hgLc, hgLr⟩ := hleft p
    obtain ⟨-, t, ht, htr, -⟩ := hright p.1.2
    refine ⟨gL, hgLl, hgLu, hgLc, hgLr, ?_⟩
    obtain ⟨w, hwl, hw⟩ := (e p).2.1
    have hinj : Injective w := fun a b hab => by_contra fun hne =>
      disjoint_left.1 ((gluedBased L H).lower_disjoint hne) (hwl a) (hab ▸ hwl b)
    rw [← hw, ← ht]
    refine (hperm hinj ((he p w hw).trans ?_)).trans
      (mk_elim_symm (add_comm H.genus L.genus) (pieceLower L H (r p.1.2).1) gL t)
    exact (((Equiv.surjective _).range_comp _).trans ((Set.Sum.elim_range gL t).trans
      (congrArg₂ (· ∪ ·) hgLr htr))).symm

end FloerTheory.BorderedUniqueness.Lower

end
