import Canon.KnotContact.Augmentation
import Canon.Lemmas.AlgebraicSet.PlaneVanishing
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Torus

/-!
# Hypersurfaces of the torus

A hypersurface without coordinate hyperplanes is the part of codimension one of the closure of its
points in the torus.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact MvPolynomial

/-- A polynomial whose zeros are components of codimension one of the closure of a subset of the
torus is divisible by no variable. -/
theorem not_X_dvd_of_zeroLocus_eq {σ : Type*} [Fintype σ] {d : ℕ} (hd : Fintype.card σ = d + 1)
    {A : MvPolynomial σ ℤ} {V : Set (σ → ℂ)} (hV : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (hne : (purePart ℂ d V).Nonempty)
    (hA : zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) = purePart ℂ d V) (i : σ) :
    ¬ X i ∣ A := fun hi => by
  obtain ⟨g, hg, hX⟩ := exists_mem_not_X_dvd hV
    (fun h => hne.ne_empty (purePart_eq_empty_of_vanishingIdeal_eq_bot hd h)) i
  refine hX (dvd_of_squarefree_of_forall_aeval (X_prime (i := i)).irreducible.squarefree
    fun x hx => purePart_subset_zeroLocus_vanishingIdeal d V (hA ▸ fun f hf => ?_) g hg)
  obtain ⟨c, rfl⟩ := (map_dvd (map (Int.castRingHom ℂ)) hi).trans (Ideal.mem_span_singleton.1 hf)
  rw [map_mul, map_X, hx, zero_mul]

/-- A hypersurface without coordinate hyperplanes is the part of codimension one of the closure of
its points in the torus. -/
theorem purePart_torus {σ K : Type*} [Fintype σ] [Field K] [IsAlgClosed K] {d : ℕ}
    (hd : Fintype.card σ = d + 1) {f : MvPolynomial σ K} (hX : ∀ i, ¬ X i ∣ f) {V : Set (σ → K)}
    (hV : ∀ x, x ∈ V ↔ (∀ i, x i ≠ 0) ∧ aeval x f = 0) :
    zeroLocus K (Ideal.span {f}) = purePart K d V := by
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hf0 : f ≠ 0 := fun e => hX i₀ (e ▸ dvd_zero _)
  have hfV : f ∈ vanishingIdeal K V := mem_vanishingIdeal_iff.2 fun x hx => ((hV x).1 hx).2
  have hne : vanishingIdeal K V ≠ ⊥ := fun h => hf0 (by simpa [h] using hfV)
  refine zeroLocus_eq_purePart_of_forall_ne_zero hd hX (fun x hx => ((hV x).1 hx).1) fun p _ =>
    ⟨fun hp => ?_, fun hp => purePart_subset_zeroLocus_vanishingIdeal _ _ hp f hfV⟩
  obtain ⟨q, hq, hqf, hqp⟩ := exists_prime_dvd_aeval_eq_zero hf0 hp
  refine (mem_purePart_iff_exists_prime hd hne p).2 ⟨q, hq, hqp, fun a ha => ?_⟩
  refine dvd_of_forall_ne_zero hq (fun i hi => hX i
    ((hq.associated_of_dvd (X_prime (i := i)) hi).symm.dvd.trans hqf)) fun y hy hqy => ?_
  obtain ⟨c, rfl⟩ := hqf
  exact ha y ((hV y).2 ⟨hy, by rw [map_mul, hqy, zero_mul]⟩)

/-- A reduced polynomial without variable factors cuts out its zeros in the torus. -/
theorem cutsOut_torus {d : ℕ} {A : MvPolynomial (Fin (d + 1)) ℤ} (hA : ∀ d : ℤ, C d ∣ A → IsUnit d)
    (hs : Squarefree (map (Int.castRingHom ℂ) A)) (hX : ∀ i, ¬ X i ∣ A)
    {V : Set (Fin (d + 1) → ℂ)} (hV : ∀ x, x ∈ V ↔ (∀ i, x i ≠ 0) ∧ aeval x A = 0) :
    CutsOut A d V :=
  ⟨hA, hs, hX, purePart_torus (by simp) (fun i => not_X_dvd_map_of_not_X_dvd (hX i)) fun x => by
    rw [hV]
    simp [aeval_def]⟩

end FurtherTheory.LinkAugmentation
