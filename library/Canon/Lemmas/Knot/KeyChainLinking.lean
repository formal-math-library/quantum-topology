/-
Linking numbers in the key chain.
-/
import Canon.Knot.KeyChain
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.HopfChainWitness
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Linking numbers in the key chain

## Main result

* `Knot.linkingNumber_keyChain_zero_succ`: a key has linking number `1` with the unknot.
-/

noncomputable section

namespace Knot

open scoped Manifold

open HopfChainWitness

/-- Each key has linking number `1` with the unknot. -/
theorem linkingNumber_keyChain_zero_succ (n : ℕ) (i : Fin n) :
    (keyChain n).linkingNumber 0 i.succ = 1 := by
  have h0 : keyChain n 0 = ((pair (2 * Real.pi * (i : ℕ) / n) (1 / 2) (by norm_num)
      (by norm_num)).reorient ![false, true]) 0 := by
    funext t; simp [keyChain, keyChainCurve, pair, pairCurve, Link.flip]
  have h1 : keyChain n i.succ = ((pair (2 * Real.pi * (i : ℕ) / n) (1 / 2) (by norm_num)
      (by norm_num)).reorient ![false, true]) 1 := by
    funext t; simp [keyChain, keyChainCurve, pair, pairCurve, Link.flip]
  have h := (keyChain n).linkingNumber_of_ne (Fin.succ_ne_zero i).symm
  rw [h, h0, h1, Link.linkingIntegral_reorient,
    (pair_isotopic_hopfLink _ _ _).linkingIntegral_eq (by decide),
    linkingIntegral_hopfLink (by decide)]
  simp [round]

end Knot

end
