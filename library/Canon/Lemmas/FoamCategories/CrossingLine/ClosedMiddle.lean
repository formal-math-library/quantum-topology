/-
Cochains of a cut web with values in a web in the other order.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedRing
import Canon.Lemmas.FoamCategories.CrossingLine.CutRows
import Canon.Lemmas.FoamCategories.CrossingLine.SplitModules

/-!
# The closed middle

Maps from a cut web into a web in the other order are copies of the closed ring modulo its rows,
with the rows of the cut web acting through the images of those at the middles.  So the cochains
of the cut web with values there are concentrated at the empty set.

## Main results

* `FoamCat.hasConcentratedCochains_cutWeb`: **the concentration**.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

variable {K : Type} [Field K] [CharZero K] {a b : ℕ} (t : CrossingState a b)

/-- **The cochains of a cut web with values in a web in the other order are concentrated.** -/
theorem hasConcentratedCochains_cutWeb (cc : CrossingState b a) (N : ℕ)
    [Algebra (MvPolynomial (Σ x, Fin (cornerColour a b x)) K) (MvPolynomial (cutWeb a b t).Var K)]
    (hQ : ∀ r, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (MvPolynomial (cutWeb a b t).Var K) r = cutInclusion t K r)
    [Algebra (MvPolynomial (Σ x, Fin (cornerColour a b x)) K) (OtherModule K cc)]
    (hWC : ∀ z : K, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (OtherModule K cc) (C z) = Ideal.Quotient.mk _ (C z))
    (hW₀ : ∀ j : Fin a, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (OtherModule K cc) (X ⟨0, j⟩) = Ideal.Quotient.mk _ (X ⟨Sum.inl 1, j⟩))
    (hW₁ : ∀ j : Fin b, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (OtherModule K cc) (X ⟨1, j⟩) = Ideal.Quotient.mk _ (X ⟨Sum.inl 0, j⟩))
    (hW₂ : ∀ j : Fin b, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (OtherModule K cc) (X ⟨2, j⟩) = Ideal.Quotient.mk _ (X ⟨Sum.inl 3, j⟩))
    (hW₃ : ∀ j : Fin a, algebraMap (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      (OtherModule K cc) (X ⟨3, j⟩) = Ideal.Quotient.mk _ (X ⟨Sum.inl 2, j⟩)) :
    Koszul.HasConcentratedCochains (MvPolynomial (Σ x, Fin (cornerColour a b x)) K)
      ((cutWeb a b t).rowLeft K N) ((cutWeb a b t).rowRight K)
      (OtherModule K cc) := by
  obtain ⟨κ, _, e, he⟩ := exists_splitModules K t cc hQ hWC hW₀ hW₁ hW₂ hW₃
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (cutWeb a b t).numRows ≃ Fin ((a + t.1) + (b - t.1)),
      ∀ r, cutRow t (σ r) = r :=
    ⟨(Equiv.ofBijective _ (cutRow_bijective t)).symm,
      Equiv.ofBijective_apply_symm_apply _ (cutRow_bijective t)⟩
  have hu : ∀ r, (cutWeb a b t).rowLeft K N r = cutMiddle t K (middleLeft K _ _ N (σ r)) :=
    fun r => ((cutMiddle_rows t N (σ r)).2.trans (congrArg _ (hσ r))).symm
  have hv : ∀ r, (cutWeb a b t).rowRight K r = cutMiddle t K (middleRight K _ _ (σ r)) :=
    fun r => ((cutMiddle_rows t N (σ r)).1.trans (congrArg _ (hσ r))).symm
  clear hσ
  revert e σ hu hv
  change ∀ e : _ ≃+ _, (∀ x ψ, e (ψ ∘ₗ LinearMap.mulLeft _ (cutMiddle t K x)) = _) → _
  generalize cutMiddle t K = θ
  revert θ
  have hA : a + t.1 = a - cc.1 + (cc.1 + t.1) := by
    have := Nat.lt_succ_iff.1 cc.1.isLt
    omega
  rw [hA]
  intro θ e he σ hu hv
  exact hasConcentratedCochains_of_closedRing N σ _ _ e
    (fun r ψ => by rw [hu]; exact he _ ψ) fun r ψ => by rw [hv]; exact he _ ψ

end FoamCat
