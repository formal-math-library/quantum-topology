/-
The signature formula for the transfer matrix of a spanning family of loops.
-/
import Canon.Bridge.Proofs.GordonLitherland.ZeroSlope
import Canon.Lemmas.GordonLitherland.CrosscapInertia
import Canon.Lemmas.GordonLitherland.CrosscapTransfer
import Canon.Lemmas.GordonLitherland.SlopeParity
import Canon.Lemmas.FurtherTheorems.GordonLitherland.WindingSpanning

/-!
# The signature formula for a spanning family

A crosscap at a component of the link changes the slope of the component by two and adds an entry
`±1` to the matrix of a winding-spanning family, so the formula comes down to surfaces of zero
slope.  The surface may be disconnected.

## Main results

* `FurtherTheorems.GordonLitherland.isSymm_and_four_mul_signature_eq`.
-/

open scoped Manifold ContDiff
open Set Matrix Knot Knot.GordonLitherland Knot.GordonLitherland.Crosscap

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ}

/-- **The signature formula for a spanning family.**  The matrix of a winding-spanning family of
loops of a spanning surface is symmetric, and its signature differs from that of the link by a
quarter of the sum of the transfer numbers of the components. -/
theorem isSymm_and_four_mul_signature_eq (hn : 0 < n) (L : Link (𝓡 3) E3 n) (F : Set E3)
    (hF : L.IsSpanningSurface F) (m : Fin n → Fin n → ℤ)
    (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) (ι : Type) [Fintype ι]
    [DecidableEq ι] (a : ι → ℝ → E3) (ha : IsWindingSpanning F a) (G : Matrix ι ι ℤ)
    (hG : IsTransferMatrix F a G) :
    G.IsSymm ∧ ∀ σ, IsSignature L σ →
      4 * σ = 4 * (G.map (Int.cast : ℤ → ℝ)).signature - ∑ j, ∑ i, m i j := by
  induction hN : ∑ j, (∑ i, m i j).natAbs using Nat.strong_induction_on
    generalizing L F m ι with
  | _ N ih =>
  by_cases h0 : ∀ j, ∑ i, m i j = 0
  · obtain ⟨hs, hsig⟩ := isSymm_and_signature_eq_of_slope_zero hn hF hm h0 ha.isLinkingSpanning hG
    exact ⟨hs, fun σ hσ => by rw [hsig σ hσ, Finset.sum_eq_zero fun j _ => h0 j, sub_zero]⟩
  push Not at h0
  obtain ⟨j, hj⟩ := h0
  have hfour := four_dvd_sum_transfer hF hm
  set ε : ℤ := if 0 < ∑ i, m i j then -1 else 1 with hε
  have hε' : ε = 1 ∨ ε = -1 := by rw [hε]; split_ifs <;> simp
  obtain ⟨B, hB⟩ := exists_edgeBox hF j (e := -(ε : ℝ)) (by rcases hε' with h | h <;> simp [h])
  obtain ⟨m', hm', hsum⟩ := B.exists_transfer_arcLink hF hm hB
  have hlt : ∑ k, (∑ i, m' i k).natAbs < N := by
    rw [← hN]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rw [hsum]
      split_ifs with hkj
      · subst hkj
        have := hfour k
        rw [hε]; split_ifs <;> omega
      · simp
    · rw [hsum, if_pos rfl]
      have := hfour j
      rw [hε]; split_ifs <;> omega
  obtain ⟨hs, hσ'⟩ := ih _ hlt _ B.surface (B.isSpanningSurface_surface hF) m' hm' (ι ⊕ Unit) _
    (ha.sumElim_push_coreLoop B hF) (fromBlocks G 0 0 (diagonal fun _ : Unit => ε)) (by
      rintro (i | ⟨⟩) (k | ⟨⟩)
      · exact B.isTransferLinkingNumber_push hF (ha.isLoopIn i) (ha.isLoopIn k) (hG i k)
      · exact B.isTransferLinkingNumber_push_coreLoop hF (ha.isLoopIn i)
      · exact B.isTransferLinkingNumber_coreLoop_push hF (ha.isLoopIn k)
      · simpa using B.isTransferLinkingNumber_coreLoop hF hB) rfl
  refine ⟨Matrix.IsSymm.ext fun i k => hs.apply (.inl i) (.inl k), fun σ hσ => ?_⟩
  have h1 := hσ' σ (isSignature_of_isotopicB B.isotopicB_arcLink_kink hσ)
  have h2 := signature_fromBlocks_unit (G.map (Int.cast : ℤ → ℝ)) hε'
  rw [fromBlocks_map, diagonal_map Int.cast_zero, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_zero _ Int.cast_zero, show (fun x : Unit => ((fun _ : Unit => ε) x : ℝ)) =
      fun _ => (ε : ℝ) from rfl, h2] at h1
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  linarith

end FurtherTheorems.GordonLitherland
