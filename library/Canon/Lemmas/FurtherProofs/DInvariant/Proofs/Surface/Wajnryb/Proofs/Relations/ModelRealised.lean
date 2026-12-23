import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelPants

/-!
# The named curves on the standard surface

For the standard configuration, with the image in the lower sheet of the round circle as the
other circle, the witness words of the presentation name the other circle, the curves of a lantern
and the last curve of the chain, and the word of the hyperelliptic involution is the class of the
half turn.

## Main result

* `FurtherProofs.DInvariant.Canon.StandardSurface.TwistPairs.isRealised`
-/

noncomputable section

open Set Function

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open Canon.HandlebodyProfile Canon.RegularFunction

open _root_.Surface (IsotopicWithCompactSupport IsNamedConjugate)

open FurtherProofs.DInvariant.Surface.Wajnryb (generator holesMover IsRealised)
open _root_.Surface.Wajnryb (otherMover otherWord skipMover shiftMover widenMover lanternWord
  holesWord hyperWord)

variable {g : ℕ}

namespace TwistPairs

variable (D : TwistPairs g)

/-- The homomorphism from the free group on the generators that the twists give. -/
def twistHom :
    FreeGroup (Fin (2 * g + 1)) →*
      _root_.Surface.HomeoMod (leftOrientation g) (∅ : Set (Surface g)) :=
  FreeGroup.lift fun i : Fin (2 * g + 1) => D.twist i

/-- It sends the generator of each label to the twist of that label. -/
theorem twistHom_comp_generator : D.twistHom ∘ generator g = D.twist :=
  funext fun i => by
    simp only [Function.comp_apply, twistHom, generator, FreeGroup.lift_apply_of]
    exact congrArg (pairClass g) (D.pair_mod i).symm

/-- A conjugate of `x 0` names the curve to which its mover carries the round circle. -/
theorem isNamedConjugate_conj {a : Set (Surface g)} (u : FreeGroup (Fin (2 * g + 1)))
    (ha : ∀ h : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)),
      QuotientGroup.mk h = D.twistHom u →
      IsotopicWithCompactSupport ((h : Surface g ≃ₜ Surface g) '' roundCircle g 0 2) a) :
    IsNamedConjugate (leftOrientation g) (fun i : Fin (2 * g + 1) => stdCurve g i) D.twistHom a
      (u * generator g 0 * u⁻¹) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (D.twistHom u)
  exact ⟨u, Fin.ofNat _ 0, h, rfl, hh.symm, ha h hh⟩

/-- **The named curves on the model.** For the standard configuration, with the circle of the
lower sheet as the other circle, the named curves of the presentation exist. -/
theorem isRealised (hg : 3 ≤ g) :
    IsRealised (leftOrientation g) g (stdCurve g) (otherCurve g) D.twistHom := by
  have := (closedOriented g).isOfType.compactSpace
  have hgen := D.twistHom_comp_generator
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact D.isNamedConjugate_conj _ fun h hh => D.other hg (hh.trans (by
      rw [← hgen]; simp [otherMover]))
  · obtain ⟨t0, t1, t2⟩ := D.isLeftDehnTwist_lantern hg
    have hconj : ∀ j : Fin 3, lanternWord (generator g) j =
        ![shiftMover (generator g), skipMover (generator g), widenMover (generator g)] j *
          generator g 0 *
          (![shiftMover (generator g), skipMover (generator g), widenMover (generator g)] j)⁻¹ :=
      fun j => by fin_cases j <;> rfl
    refine ⟨![roundCircle g 1 3, skipCurve g (by omega), lanternRim g], lanternRegion g,
      fun j => lanternWord D.twist j, fun j => ⟨?_, ?_, ?_⟩, ?_,
      ⟨isPantsCut_roundCircle (i := 0) hg (by norm_num),
        isPantsCut_roundCircle (i := 1) hg le_rfl, isPantsCut_skipCurve hg⟩, ?_⟩
    · fin_cases j
      exacts [isSimpleClosedCurve_roundCircle (by norm_num) hg,
        (isSimpleClosedCurve_roundCircle (by norm_num) hg).image
          (pairTurn g (by omega)).toHomeomorph.isEmbedding,
        isSimpleClosedCurve_lanternRim hg]
    · fin_cases j
      exacts [t0, t1, t2.of_isotopic (isotopic_roundCircle_lanternRim hg)]
    · rw [hconj]
      refine D.isNamedConjugate_conj _ fun h hh => ?_
      fin_cases j
      · exact D.shift hg (hh.trans (by rw [← hgen]; simp [shiftMover, skipMover]))
      · exact D.skip hg (hh.trans (by rw [← hgen]; simp [skipMover]))
      · exact (D.widen hg (hh.trans (by rw [← hgen]; simp [widenMover]))).trans
          (isotopic_roundCircle_lanternRim hg)
    · rw [show stdCurve g 1 = rimCircle g 0 from stdCurve_odd g 0,
        show stdCurve g 3 = rimCircle g 1 from stdCurve_odd g 1,
        show stdCurve g 5 = rimCircle g 2 from stdCurve_odd g 2]
      exact isLanternPiece_lanternRegion hg
    · simp only [show ∀ i, D.twistHom (generator g i) = D.twist i from congrFun hgen]
      exact D.lantern hg
  · refine ⟨roundCircle g 0 g, isCurveChain_stdCurve_last (by omega), ?_,
      halfTurnHomeo g, ?_, isotopic_halfTurn_last (by omega)⟩
    · rw [Surface.Wajnryb.holesWord_eq_conj _ g (by omega)]
      refine D.isNamedConjugate_conj _ fun h hh => (D.holes (by omega) g (by omega) le_rfl).2
        (by omega) h (hh.trans ?_)
      rw [Surface.Wajnryb.map_holesMover, hgen]
    · rw [_root_.Surface.Wajnryb.map_hyperWord, hgen]
      exact D.hyperWord_eq (by omega)
  · refine ⟨halfTurnHomeo g, isHyperelliptic_halfTurnHomeo g, ?_⟩
    rw [_root_.Surface.Wajnryb.map_hyperWord, hgen]
    exact D.hyperWord_eq (by omega)

end TwistPairs

end FurtherProofs.DInvariant.Canon.StandardSurface

end
