import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Data
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Fibres

/-!
# Floer data in the fibres of the slice

## Main result

* `SeidelSmith.sameSigned_of_areJoined`: cohomology with signs is invariant over paths of fibres.
-/

open Set Function Module EmbeddedKahler HeegaardFloer FurtherTheory.SymplecticKhovanov
open SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport
open scoped ContDiff Manifold

namespace SeidelSmith

variable {n : ℕ} {A B A' B' : Set (Slice n)} {a b a' b' : Slice n → ℝ}

/-- **Cohomology with signs is the same** for data of pairs joined over a path of fibres. -/
theorem sameSigned_of_areJoined (hn : 1 ≤ n) {c : ℝ → Fin (2 * n) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    (hA : AreJoined (fibreVolume n) (fun r => fibre n (c r)) A a A' a') (hsA : IsSpherePower n A)
    (hB : AreJoined (fibreVolume n) (fun r => fibre n (c r)) B b B' b') (hsB : IsSpherePower n B)
    {Y Y' : Set (Slice n)} (hY : fibre n (c 0) = Y) (hY' : fibre n (c 1) = Y')
    (D : FloerData Y (fibreVolume n) A a B b) (D' : FloerData Y' (fibreVolume n) A' a' B' b')
    (R : Type) [CommRing R] :
    (Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) ∧ ∀ o, D.differentialOver R o ∘ₗ
      D.differentialOver R o = 0) ∧
      ∀ (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
        (o' : CoherentOrientation {D'.J} D'.firstSet D'.secondSet) (k : ℤ),
        Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' k) := by
  subst hY hY'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hA₀ := areJoined_right hA.symm
  have hB₀ := areJoined_right hB.symm
  rw [sub_self] at hA₀ hB₀
  have hA₁ := areJoined_right hA
  have hB₁ := areJoined_right hB
  obtain ⟨P, hP⟩ := exists_isPairOf_fibre hn (hi 0 h0) hA₀.1 hA₀.2 hsA hB₀.1 hB₀.2 hsB
    fun _ => (0 : ℝ)
  obtain ⟨Q, hQ⟩ := exists_isPairOf_fibre hn (hi 1 h1) hA₁.1 hA₁.2
    (isSpherePower_of_areJoined hA hsA) hB₁.1 hB₁.2 (isSpherePower_of_areJoined hB hsB)
    fun _ => (0 : ℝ)
  have h : P.IsSame univ Q 0 := hP.isSame_fibre hn hc hi hA hB contDiff_const
    (fun _ _ _ _ => trivial) hQ
  have h' := h.sameSigned_floerData (isRegularFibre_fibre hn (hi 0 h0)) contDiff_const
    (mapsTo_univ _ _) hP (isRegularFibre_fibre hn (hi 1 h1)) contDiff_const (mapsTo_univ _ _) hQ D
    D' R
  refine ⟨h'.1, fun o o' k => ?_⟩
  have h := h'.2 o o' k
  rwa [add_zero] at h

end SeidelSmith
