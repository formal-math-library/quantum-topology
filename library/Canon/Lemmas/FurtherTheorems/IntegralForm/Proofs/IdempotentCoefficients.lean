/-
The Jones-Wenzl idempotents of the colours of banded points are integral and real.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BundleIdempotents
import Canon.Lemmas.FurtherTheorems.IntegralForm.ConjClosed

/-!
# Coefficients of the Jones–Wenzl idempotents at a prime

Let `p` be an odd prime and `A` a primitive `2p`-th root of unity.  For `n ≤ p - 2` the numbers by
which Wenzl's recursion divides are units of the ring `O_p`, and they are real.  So the Jones–Wenzl
idempotent on `n` strands is a combination of planar matchings whose coefficients are real elements
of `O_p`; the straight strands have coefficient one, and a cap on two neighbouring strands kills the
combination.  Reflection in a horizontal line does not change it.

## Main results

* `FurtherTheorems.IntegralForm.exists_idempotent_coefficients`
-/

noncomputable section

open CategoryTheory TemperleyLiebB
open Canon (PlanarMatching)
open Canon.TL (diagram)
open FurtherTheorems.GraphLikeBasis

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ}

/-- **Integral and real coefficients of the Jones–Wenzl idempotents.** -/
theorem exists_idempotent_coefficients (hp : p.Prime) (hodd : Odd p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {n : ℕ} (hn : n + 2 ≤ p) :
    ∃ f : PlanarMatching n n → ℂ, f (PlanarMatching.id n) = 1 ∧
      (∀ D, f D ∈ WRT.integralRing p A) ∧ (∀ D, starRingEnd ℂ (f D) = f D) ∧
      (∀ D : PlanarMatching n n, f D.reflect = f D) ∧
      ∀ (m : ℕ) (h : n = m + 2) (i : Fin (m + 1)),
        (∑ D, f D • diagram δ D) ≫ eqToHom (congrArg (Canon.TLCat.of δ) h) ≫
          diagram δ (PlanarMatching.capAt i) = 0 := by
  have hu : ∀ j < n, IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := fun j hj =>
    isUnit_chebyshevS hp hodd hA hδ (by omega)
  refine ⟨fun D => (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) (Diagram.toMatching.symm D), ?_,
    fun D => ?_, fun D => ?_, fun D => ?_, ?_⟩
  · exact (congrArg _ (Diagram.toMatching.symm_apply_eq.2 Diagram.toMatching_id.symm)).trans
      (eps_jonesWenzl δ n)
  · obtain ⟨d, hd, hud⟩ := exists_loopValue hp hodd hA hδ
    rw [← mapCoeff_jonesWenzl (WRT.integralRing p A).subtype hd fun j hj => hud j (by omega)]
    exact SetLike.coe_mem _
  · have hc : starRingEnd ℂ δ = δ := by
      rw [hδ, map_sub, map_neg, map_pow, map_pow, conj_coe_eq_inv hp.ne_zero hA,
        conj_coe_inv_eq hp.ne_zero hA]
      ring
    exact congrArg (fun J => (TL.basis ℂ δ n).repr J (Diagram.toMatching.symm D))
      (mapCoeff_jonesWenzl (starRingEnd ℂ) hc hu)
  · obtain ⟨E, rfl⟩ := Diagram.toMatching.surjective D
    beta_reduce
    rw [← toMatching_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (congrArg (fun J => (TL.basis ℂ δ n).repr J E.flip) (flip_jonesWenzl hu)).symm.trans
      (Finsupp.mapDomain_apply (Function.LeftInverse.injective Diagram.flip_flip) _ E)
  · rintro m rfl i
    obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj ℂ δ (m + 2) ⟶ TLCat.obj ℂ δ (m + 2), J = jonesWenzl ℂ δ _ :=
      ⟨_, rfl⟩
    have hJi : ∀ r, J ≫ turnback ℂ δ r = 0 := fun r => by
      subst hJ
      exact gen_mul_jonesWenzl hu r _
    have hδ0 : δ ≠ 0 := by
      have h := (isUnit_chebyshevS hp hodd hA hδ (j := 1) (by omega)).ne_zero
      simpa using h
    have e : ∑ D, (TL.basis ℂ δ _).repr (jonesWenzl ℂ δ _) (Diagram.toMatching.symm D) •
        diagram δ D = reading δ _ _ J := by
      rw [reading_eq_sum hJ]
      exact Fintype.sum_equiv Diagram.toMatching.symm _ _ fun D => by rw [Equiv.apply_symm_apply]
    have h := capCup_comp (δ := δ) (i := ⟨i, i.2⟩) (PlanarMatching.capAt i) fun _ => capAt_partner i
    rw [e, eqToHom_refl, Category.id_comp, ← smul_right_inj hδ0, ← Linear.comp_smul, ← h,
      ← reading_turnback, ← Category.assoc, ← reading_comp, hJi, map_zero, Limits.zero_comp,
      smul_zero]

end FurtherTheorems.IntegralForm

end
