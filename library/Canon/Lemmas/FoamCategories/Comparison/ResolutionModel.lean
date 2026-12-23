/-
Complexes of the homology of tuples of states compute the homology of the tensor product.
-/
import Canon.Lemmas.FoamCategories.Comparison.ComponentComplexes
import Canon.Lemmas.FoamCategories.Comparison.StateRescale

/-!
# Complexes of tuples of states

Let the terms of a complex, read from a degree `a` on, be the homology of the terms of the tuples
of states of split factors, shifted, the differential acting by `δ` with units of the changed place
and the signs of an order of the places.  Then its homology is that of the tensor product of the
factors.

* `FoamCat.nonempty_homology_equiv_totalHomology_of_units`: **the homology**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial CategoryTheory ColouredKR

/-- **A complex of tuples of states with units and signs at the steps has the homology of the
tensor product.** -/
theorem nonempty_homology_equiv_totalHomology_of_units {k σ : Type} [CommRing k] {wt : σ → ℤ} {m : ℕ}
    {F : Fin m → Factor k σ} {S : Fin m → Type} [∀ l, Fintype (S l)]
    (P : ∀ l, StateSplit (F l) (S l))
    (hν : ∀ l (u : S l → S l → kˣ), ∃ ν : S l → kˣ,
      ∀ t t', (P l).degree t' = (P l).degree t + 1 → ν t' = u t t' * ν t)
    {γ : ℤ} (hT : IsTotalComplex F wt γ)
    (hflip : ∀ l g h, (F l).d g h ≠ 0 → (F l).parity h = (F l).parity g + 1)
    (hG : ∀ l, (F l).IsDeltaGraded wt)
    (K : CochainComplex (ModuleCat.{0} k) ℤ) (a : ℤ) (ε : ZMod 2) (j : ℤ)
    (u : ∀ l, S l → S l → kˣ) {π : Fin m → ℕ} (hπ : Function.Injective π)
    (r : (∀ l, S l) → (∀ l, S l) → k)
    (hr : ∀ s s' : ∀ l, S l, ∀ i, (∀ l ≠ i, s' l = s l) →
      (P i).degree (s' i) = (P i).degree (s i) + 1 →
        r s s' = (u i (s i) (s' i) : k) * ((Int.negOnePow
          ((∑ l ∈ Finset.univ.filter (fun l => π l < π i), (P l).degree (s l)) +
            ∑ l ∈ Finset.univ.filter (· < i), (P l).degree (s l)) : ℤ) : k))
    (e : ∀ i, K.X (i + a) ≃ₗ[k] ∀ s, homologyPart (splitTerms P s) wt
      (ε + ∑ l, (P l).parityShift) (i + ∑ l, -(P l).degree (s l))
      (j + ∑ l, -(P l).qShift (s l)))
    (he : ∀ i i', i + 1 = i' → ∀ (y : K.X (i + a)) (x : ∀ s, Total (splitTerms P s)),
      (∀ s, (e i y s : Total (splitTerms P s) ⧸ boundaryPart (splitTerms P s)) =
        Submodule.Quotient.mk (x s)) →
      ∀ s', (e i' (K.d (i + a) (i' + a) y) s' :
          Total (splitTerms P s') ⧸ boundaryPart (splitTerms P s')) =
        Submodule.Quotient.mk (∑ s, r s s' • splitStep P s s' (x s)))
    (i : ℤ) :
    Nonempty (K.homology i ≃ₗ[k] totalHomology F wt ε (i - a) j) := by
  obtain ⟨μ, hμ⟩ := exists_tupleUnits (fun l => (P l).degree) u (fun l => hν l (u l)) hπ
  obtain ⟨e', he'⟩ := exists_splitTerms_rescale hG μ r (fun s s' l hl hd => by
    rw [hμ s s' l hl hd, hr s s' l hl hd, Units.val_mul, Units.val_mul]
    rfl) (offsetComplex K a) ε j e he
  obtain ⟨e₁⟩ := nonempty_homology_offsetComplex K a (i - a)
  rw [sub_add_cancel] at e₁
  exact ⟨e₁.toLinearEquiv.symm.trans
    (nonempty_splitTerms_equiv_totalHomology hT hflip hG _ ε j e' he' (i - a)).some⟩

end FoamCat

end
