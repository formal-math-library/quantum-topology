/-
The local identities hold at a root of unity.
-/
import Canon.Lemmas.LMOV.Congruence.Arc
import Canon.Lemmas.LMOV.Congruence.Framing
import Canon.Lemmas.LMOV.Congruence.Local
import Canon.Lemmas.LMOV.Congruence.LocalInstance
import Canon.Lemmas.LMOV.Congruence.Mixed

/-!
# The local identities at a root of unity

Over a principal ideal domain containing `ℚ`, where `t` has order `n` modulo `[n]`, the element of
the power sum exists and the setting with the decoration by it satisfies all the local identities:
the self-crossing, the mixed crossing, the two arcs and the two kinks.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Configuration

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra ℚ R] {s v : Rˣ}
  {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {n : ℕ} {ε : R} {X : Hk s n}

/-- The setting decorated by an element of the power sum satisfies the local identities. -/
theorem IsPowerSumElt.exists_hasLocal (hX : IsPowerSumElt s f ht n X) (hf : Function.Injective f)
    (hs : IsRootParam s n ε) (hv : IsUnit (1 - (v : R) ^ 2)) :
    ∃ (ys ym : Hk s (n + n)) (ya ya' : Hk s (n + 1)) (yf yf' : Hk s n),
      (localSetting s v n ε X).HasLocal ys ym ya ya' yf yf' := by
  classical
  obtain ⟨ya, hya⟩ := exists_arcRight hf hs hX
  obtain ⟨ya', hya'⟩ := exists_arcLeft hf hs hX
  obtain ⟨yf, hyf⟩ := hX.exists_kink hf hs
  obtain ⟨yf', hyf'⟩ := hX.exists_kink_inv hf hs
  obtain ⟨ym, hym⟩ := exists_mixed_crossing hf hs hX fun _ ha =>
    exists_casimir_eq_one s f ht hf hs ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  obtain ⟨ys, hys⟩ := exists_selfCrossing hf hs hX
  exact ⟨ys, ym, ya, ya', yf, yf',
    hasLocal_localSetting hf hs hv hX hys hym hya hya' hyf hyf'⟩

/-- **The local identities hold at a root of unity**, for an element of the power sum. -/
theorem exists_localSetting_hasLocal (hf : Function.Injective f)
    (ht : Admissible (Units.map (f : R →* K) (s ^ 2))) (hs : IsRootParam s n ε)
    (hv : IsUnit (1 - (v : R) ^ 2)) :
    ∃ X : Hk s n, IsPowerSumElt s f ht n X ∧
      ∃ (ys ym : Hk s (n + n)) (ya ya' : Hk s (n + 1)) (yf yf' : Hk s n),
        (localSetting s v n ε X).HasLocal ys ym ya ya' yf yf' := by
  obtain ⟨X, hX⟩ := exists_isPowerSumElt s f ht hs
  exact ⟨X, hX, hX.exists_hasLocal hf hs hv⟩

end LMOV.Congruence
