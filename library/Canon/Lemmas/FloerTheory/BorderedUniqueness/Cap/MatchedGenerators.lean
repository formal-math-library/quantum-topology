/-
The matched generators of a right system as generators of its two capped pieces.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness

/-!
# Matched generators of a system

The generators of the right diagram of a system whose idempotent is that of a chord-free left
generator are the generators with the system of the capped pieces of the arcs with those
idempotents, so numberings of the capped generators number these.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_matched_equiv`: the bijection.
* `FloerTheory.BorderedUniqueness.Cap.exists_matchedCapped_equiv`: the bijection for a system.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {c : Fin H.genus → Circle → GluedSurface L H}

/-- The idempotent of the generators that occupy an arc of the right piece. -/
theorem rightIdem_eq_iff (y : H.Generator) (i : Fin 2) :
    rightIdem H y = ((i : ℕ) : ZMod 2) + 1 ↔ i ∈ H.occupied y := by
  have h := mem_occupied_iff_notMem y (i := 1) (j := 0) (by decide)
  unfold rightIdem
  fin_cases i
  · by_cases h1 : (1 : Fin 2) ∈ H.occupied y
    · simp [h1, h.1 h1]
    · simp [h1, not_not.1 fun h0 => h1 (h.2 h0)]
  · by_cases h1 : (1 : Fin 2) ∈ H.occupied y
    · simp [h1, CharTwo.add_self_eq_zero]
    · simp [h1, CharTwo.add_self_eq_zero]

/-- **The matched generators** of a right diagram are the generators of the capped pieces of the
arcs whose idempotents the chord-free left generators have. -/
theorem exists_matched_equiv (L : AnalyticBorderedDiagram W.reverse)
    (H : AnalyticBorderedDiagram W) {A : Type} (eL : A → L.Generator) :
    ∃ f : (Σ i : {i : Fin 2 // ∃ a, chosenIdem L eL a = ((i : ℕ) : ZMod 2) + 1},
        (cappedBased L H i.1).Generator) ≃ MatchedGenerator L H eL,
      ∀ p, matchedIdem L H (f p) = ((p.1.1 : ℕ) : ZMod 2) + 1 ∧
        ∀ t, SymmetricProductSpace.mk t = p.2.1 → range t = right L H '' (f p).1.1 := by
  classical
  choose g hg using fun i => exists_cappedGenerator_equiv L H i
  let f : (Σ i : {i : Fin 2 // ∃ a, chosenIdem L eL a = ((i : ℕ) : ZMod 2) + 1},
      (cappedBased L H i.1).Generator) → MatchedGenerator L H eL := fun p => ⟨(g p.1.1 p.2).1,
    p.1.2.imp fun a ha => ha.trans ((rightIdem_eq_iff _ _).2 (g p.1.1 p.2).2).symm⟩
  have hidem : ∀ p, matchedIdem L H (f p) = ((p.1.1 : ℕ) : ZMod 2) + 1 := fun p =>
    (rightIdem_eq_iff _ _).2 (g p.1.1 p.2).2
  refine ⟨Equiv.ofBijective f ⟨fun p q hpq => ?_, fun y => ?_⟩, fun p => ⟨hidem p, fun t ht => ?_⟩⟩
  · obtain ⟨⟨i, hi⟩, z⟩ := p
    obtain ⟨⟨j, hj⟩, z'⟩ := q
    have he := (hidem ⟨⟨i, hi⟩, z⟩).symm.trans ((congrArg _ hpq).trans (hidem ⟨⟨j, hj⟩, z'⟩))
    obtain rfl : i = j := by
      exact (show ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = (b : ℕ) → a = b by decide) i j
        (add_right_cancel he)
    exact congrArg (Sigma.mk _) ((g i).injective (Subtype.ext (congrArg Subtype.val hpq :)))
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y.1)
    have hiy : i ∈ H.occupied y.1 := hi ▸ Finset.mem_singleton_self i
    refine ⟨⟨⟨i, y.2.imp fun a ha => ha.trans ((rightIdem_eq_iff y.1 i).2 hiy)⟩,
      (g i).symm ⟨y.1, hiy⟩⟩, Subtype.ext ?_⟩
    show (g i ((g i).symm ⟨y.1, hiy⟩)).1 = y.1
    rw [Equiv.apply_symm_apply]
  · exact hg p.1.1 p.2 t ht

/-- **The matched generators of a system** are the generators with it of the capped pieces of the
arcs whose idempotents the chord-free left generators have. -/
theorem exists_matchedCapped_equiv {A : Type} (eL : A → L.Generator) (h : IsRightNode L H Q c)
    (hd : ∀ i, IsDiagramFamily (cappedBased L H i) c)
    (hx : ∀ i, CurveFamily.Crosses (cappedBased L H i).lower c) :
    ∃ f : (Σ i : {i : Fin 2 // ∃ a, chosenIdem L eL a = ((i : ℕ) : ZMod 2) + 1},
        (withCircles (isDiagramFamily_lower (cappedBased L H i.1)) (hd i.1) (hx i.1)).Generator) ≃
          MatchedGenerator L h.diagram eL,
      ∀ p, matchedIdem L h.diagram (f p) = ((p.1.1 : ℕ) : ZMod 2) + 1 ∧
        ∀ t, SymmetricProductSpace.mk t = p.2.1 → range t = right L H '' (f p).1.1 := by
  obtain ⟨f, hf⟩ := exists_matched_equiv L h.diagram eL
  let u : ∀ i, (withCircles (isDiagramFamily_lower (cappedBased L H i)) (hd i) (hx i)).Generator ≃
      (cappedBased L h.diagram i).Generator := fun i =>
    Equiv.setCongr (by rw [upper_cappedBased_rightDiagram h.system h.crosses i]; rfl)
  let g := Equiv.sigmaCongrRight
    fun i : {i : Fin 2 // ∃ a, chosenIdem L eL a = ((i : ℕ) : ZMod 2) + 1} => u i.1
  refine ⟨Equiv.trans g f, fun ⟨i, z⟩ => ?_⟩
  obtain ⟨hi, hr⟩ := hf ⟨i, u i.1 z⟩
  exact ⟨hi, fun t ht => hr t ht⟩

end FloerTheory.BorderedUniqueness.Cap

end
