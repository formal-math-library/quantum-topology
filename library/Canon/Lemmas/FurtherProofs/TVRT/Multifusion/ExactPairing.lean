/-
The coevaluation and the evaluation of a multifusion category are an exact pairing in every reading.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Main
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.Reading

/-!
# The standard pairing of a multifusion category is exact

In a monoidal reading over an algebraically closed field, the coevaluation and the evaluation of a
semisimple tensor category, with no correction, satisfy both triangle identities. The unit object
need not be simple.

* `FurtherProofs.TVRT.Multifusion.zigzagSnd_eq_id`: the zigzag is the identity.
* `FurtherProofs.TVRT.Multifusion.exists_exactPairing`: the exact pairing.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory MonoidalCategory TensorCat FieldTheoryResults.Spherical

open FusionFieldTheory FusionFieldTheory.Dualizable

open TensorCat.FinTensorCat (vect)

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

variable {W : Type u} [Category.{v} W] [MonoidalCategory W]
  (R : MonoidalReading k W) {C E : FinTensorCat.{w, w, w + 1} k}
  (P : FinTensorCat.Product C C.mop E) [IsAlgClosed k] [IsSemisimple C.carrier]

include R in
/-- **The zigzag of the standard pairing is the identity.** -/
theorem zigzagSnd_eq_id :
    zigzagSnd (R.copairing P.swap P.swap.coevaluation) (R.pairing P P.evaluation) =
      𝟙 (R.pt C) := by
  obtain ⟨n, hn, -⟩ := exists_evaluation_transitive P
  obtain ⟨m, hm, -⟩ := exists_coevaluation_transitive P.swap
  obtain ⟨Z, hZ⟩ := R.exists_one
    (zigzagSnd (R.copairing P.swap P.swap.coevaluation) (R.pairing P P.evaluation))
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite (vectRegular C) Z
  have hQ : R.one (vectRegular C) = R.one Q := by rw [R.one_comp c, hZ, one_comp_zigzagSnd]
  let o : (vectRegular C).carrier := 𝟙_ C.carrier
  have : (MonoidalRightAction.actionLeft C.carrier o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso C.carrier).symm
      (Functor.isEquivalence_refl (C := C.carrier))
  obtain ⟨q, hq⟩ := exists_actionLeft_of_equivalence (R.one_eq_iff.1 hQ).some o
  obtain ⟨z, hz⟩ := exists_free_right_of_composite c q
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite Z (regularVect C)
  let o' : (regularVect C).carrier := 𝟙_ C.carrier
  have : (MonoidalLeftAction.actionRight C.carrier o').IsEquivalence :=
    FusionFieldTheory.isEquivalence_actionRight_regularVect C
  obtain ⟨Ψ, hΨ⟩ := R.exists_one (R.unit.inv ≫ R.copairing P.swap P.swap.coevaluation ≫
    R.pt C.mop ◁ (R.one (regularVect C) ≫ R.unit.inv) ≫ (ρ_ _).hom)
  obtain ⟨u, hu⟩ := R.exists_free_copairing_fst m hm _ o' Ψ hΨ
  obtain ⟨q', hq'⟩ := R.exists_free_pairing_fst n hn Ψ u Q' (by
    rw [R.one_comp c', hZ, hΨ, ← cancel_mono R.unit.inv, Category.assoc, zigzagSnd_comp]
    simp)
  obtain ⟨z', hz'⟩ := exists_free_left_of_composite c' q'
  rw [← R.one_regular, ← hZ, eq_comm, R.one_eq_iff]
  refine nonempty_equivalence_regular_of_fixes_modules Z ⟨z, hz⟩ ⟨z', hz'⟩ fun M => ?_
  obtain ⟨N, ⟨d⟩⟩ := FinBimodCat.exists_composite M Z
  exact ⟨N, ⟨d⟩, R.one_eq_iff.1 (by rw [R.one_comp d, hZ, one_comp_zigzagSnd])⟩

include R in
/-- **The standard pairing is exact**, with the coevaluation and the evaluation as they are. -/
theorem exists_exactPairing :
    ∃ p : ExactPairing (R.pt C.mop) (R.pt C),
      p.coevaluation' = R.copairing P.swap P.swap.coevaluation ∧
        p.evaluation' = R.pairing P P.evaluation := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_evaluation_transitive P
  obtain ⟨m, hm₁, hm₂⟩ := exists_coevaluation_transitive P.swap
  have := C.isSemisimple_mop
  obtain ⟨p, -, hp, -⟩ := R.exists_exactPairing_correction P P.swap P.evaluation
    P.swap.coevaluation n hn₁ hn₂ m hm₁ hm₂
  refine ⟨p, hp, ?_⟩
  have h₀ := p.coevaluation_evaluation'
  rw [hp] at h₀
  have h : zigzagSnd (R.copairing P.swap P.swap.coevaluation) p.evaluation' =
      zigzagSnd (R.copairing P.swap P.swap.coevaluation) (R.pairing P P.evaluation) := by
    rw [zigzagSnd_eq_id R P]
    simp only [zigzagSnd, reassoc_of% h₀]
    simp
  simp only [zigzagSnd] at h
  rw [show R.copairing P.swap P.swap.coevaluation = p.coevaluation' from hp.symm] at h
  refine (tensorRightHomEquiv (R.pt C) (R.pt C.mop) (R.pt C) (𝟙_ W)).injective ?_
  simpa [tensorRightHomEquiv, ExactPairing.coevaluation, cancel_mono, ← Category.assoc] using h

end FurtherProofs.TVRT.Multifusion
