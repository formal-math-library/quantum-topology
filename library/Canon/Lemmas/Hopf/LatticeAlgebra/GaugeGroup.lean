/-
The local characters of the links for gauge transformations with values in `ℤ/2 × ℤ/2`.
-/
import Canon.Lemmas.Hopf.GaugeData.GaugeGroup
import Canon.Lemmas.Hopf.LatticeAlgebra.CharData

/-!
# The charges of links

For the gauge group `ℤ/2 × ℤ/2` the local character of a link with label `I` is `(-1)^{⟨I, g⟩}`
at both ends and trivial elsewhere (`Hopf.LatticeAlgebra.localChar_signData`).
-/

open TensorProduct

noncomputable section

namespace Hopf.LatticeAlgebra

variable {S L : Type*} [DecidableEq S] (Γ : Combinatorics.CiliatedLinkGraph S L)

/-- The additive character of a link and a label at a vertex: the pairing with the label at the
two ends, `0` elsewhere. -/
def localCharge (i : L) (I : ZMod 2 × ZMod 2) (z : S) : ZMod 2 × ZMod 2 →+ ZMod 2 :=
  if z = Γ.target (Γ.reverse i) ∨ z = Γ.target i then pairingHom I else 0

/-- The local charges are additive in the label. -/
theorem localCharge_add (i : L) (I J : ZMod 2 × ZMod 2) :
    localCharge Γ i (I + J) = localCharge Γ i I + localCharge Γ i J := by
  funext z
  simp only [localCharge, Pi.add_apply]
  split_ifs <;> simp [pairingHom_add]

/-- The two orientations of a link have the same charges. -/
theorem localCharge_reverse (i : L) : localCharge Γ (Γ.reverse i) = localCharge Γ i := by
  funext I z
  simp only [localCharge, Γ.reverse_reverse, or_comm]

/-- The local characters of the links are given by the local charges. -/
theorem localChar_signData (i : L) (I : ZMod 2 × ZMod 2) (z : S) :
    localChar Γ (fun I => zsignChar (pairingHom I)) i I z = zsignChar (localCharge Γ i I z) := by
  refine addMonoidAlgebra_algHom_ext fun g => ?_
  rw [zsignChar_single, one_mul, localChar, localCharge]
  split_ifs
  all_goals try simp_all
  all_goals
    change zsignChar (pairingHom I) (HopfAlgebra.antipode ℂ (AddMonoidAlgebra.single g 1)) = _
    simp [AddMonoidAlgebra.antipode_single, neg_eq_self_zmod_two]

end Hopf.LatticeAlgebra
