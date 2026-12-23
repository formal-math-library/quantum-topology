import Canon.Lemmas.FurtherTheorems.BandWordProblem.Join
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Write

/-!
# The program computes the left-canonical form

The specification of the whole statement `main`: from the letters of two words `V` and `W` to the
left-canonical form of the braid of `V⁻¹ * W`, in time quadratic in the length of the words and
linear in the number of strands.
-/

namespace FurtherTheorems.BandWordProblem

open RAM RAM.WordProgram Braid Braid.BraidGroup

variable {n B K : ℕ}

/-- `main` computes the left-canonical form of the braid of `V⁻¹ * W` within
`200 * (N ^ 2 * n) + 15` instructions, for the number `N` of letters of `V` and `W`. -/
theorem main_spec (hn2 : 2 ≤ n) {s : Store} {V W : List ((Fin n × Fin n) × Bool)}
    (hn : s.var 0 = n) (h1 : s.var 1 = (V.length + W.length : ℕ)) (h22 : s.var 22 = V.length)
    (h0 : HoldsWord s 0 (V ++ W)) (hK : (V.length + W.length + 2) * (n + 2) ^ 2 ≤ K)
    (hB : (V.length + W.length + 2) * (n + 2) ^ 2 ≤ B) :
    Runs B (fun _ => K) main s (200 * ((V.length + W.length) ^ 2 * n) + 15) fun s' =>
      ∃ (u : ℤ) (L : List (BraidGroup n)),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n)
          ((bandMk n (FreeGroup.mk V))⁻¹ * bandMk n (FreeGroup.mk W)) u L ∧
        WordProgram.Holds s' 8 0 (u :: (L.length : ℤ) :: formEntries L) ∧
        (formEntries L).length ≤ (V.length + W.length) * (2 * n + 1) ∧
        s'.var 20 = (2 + (formEntries L).length : ℕ) ∧ s'.var 2 = u ∧ s'.var 21 = L.length := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = V.length + W.length := ⟨_, rfl⟩
  have hlen : (FreeGroup.invRev V ++ W).length = N := by simp [hN]
  rw [← hN] at h1 hK hB ⊢
  have e1 : (N + 2) * (n + 2) ^ 2 = N * n * n + 4 * (N * n) + 4 * N + 2 * (n * n) + 8 * n + 8 := by
    ring
  have e2 : (N + 1) * (2 * n + 1) = 2 * (N * n) + N + 2 * n + 1 := by ring
  have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
  refine (Runs.seq (T₁ := N * 29 + 2) (T₂ := N * (N * (95 * n + 18) + 21 * n + 38) + 5 +
    (N * (17 * n + 16) + 8 + 0)) (hN ▸ joinWords_spec (B := B) (K := K) (by rw [← hN]; exact h1) h22
      h0 (by omega) (by omega) (by omega) (by omega)) ?_).weaken ?_ fun _ h => h
  · rintro s₁ ⟨h9, f₁⟩
    refine Runs.seq (hlen ▸ readWord_spec hn2 (by omega) (by omega) ((f₁.1 0 (by decide)).trans hn)
      ((f₁.1 1 (by decide)).trans (by rw [h1, hlen])) h9 (by rw [hlen]; omega)
      (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega)) ?_
    rintro s₂ ⟨L, e, he, hL, hLN, hW, hHL, h5, h2, f₂⟩
    refine Runs.seq (hLN ▸ writeForm_spec hn2 hL.isSimple (((f₂.1 0 (by decide)).trans
      (f₁.1 0 (by decide))).trans hn) (h5.trans (by rw [hLN])) h2 hHL (by rw [hLN]; omega)
        (by rw [hLN]; omega) (by omega)) ?_
    rintro s₃ ⟨h8, h20, h2', h21, -⟩
    refine Runs.skip ⟨_, _, ?_, h8, ?_, h20, h2', h21⟩
    swap
    · exact (length_formEntries_le _).trans (Nat.mul_le_mul_right _
        ((List.length_filter_le _ _).trans hLN.le))
    have hb : (bandMk n (FreeGroup.mk V))⁻¹ * bandMk n (FreeGroup.mk W) =
        dualGarside n ^ (-(e : ℤ)) * L.prod := by
      rw [← hW, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk, map_inv]
    rw [hb]
    exact hL.isLeftCanonicalForm (dualSummitHyp n hn2) _
  · have e3 : N * (N * (95 * n + 18) + 21 * n + 38) = 95 * (N ^ 2 * n) + 18 * N ^ 2 + 21 * (N * n) +
        38 * N := by ring
    have e4 : N * (17 * n + 16) = 17 * (N * n) + 16 * N := by ring
    have h3 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    have h4 : N * n ≤ N ^ 2 * n := Nat.mul_le_mul_right n h3
    have h5 : N ^ 2 * 2 ≤ N ^ 2 * n := Nat.mul_le_mul_left _ hn2
    have h6 : N * 2 ≤ N * n := Nat.mul_le_mul_left _ hn2
    omega

end FurtherTheorems.BandWordProblem
