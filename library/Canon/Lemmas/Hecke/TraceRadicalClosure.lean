import Canon.Lemmas.Checks.Homfly.FramedPolynomial
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.TraceRadical
import Canon.Lemmas.Homfly.PlaneValue.Closure

/-!
# The radical of the trace by closures of braids

Andersen and Ueno define `N_n^{N,K}` by the pairing of two combinations of braids that closes up
their product and takes its framed Homfly polynomial. This is the radical of the Markov trace.

## Main result

* `HeckeAlgebraB.mem_traceRadical_iff_closure`
-/

namespace HeckeAlgebraB

open Homfly

/-- The Ocneanu trace with parameter `q - (1 + q) η`, as a Markov trace of weight `η`. -/
private theorem isMarkovTrace_liftLinear {q η : ℂ} (hq : 1 + q ≠ 0) :
    IsMarkovTrace q (Limit.liftLinear (q - 1) q (Induced.family (q - (1 + q) * η))
        (Induced.family_incl _)) ∧
      Limit.liftLinear (q - 1) q (Induced.family (q - (1 + q) * η)) (Induced.family_incl _)
        (toLimit (q - 1) q 2 (idem q 0)) = η := by
  have h (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n) :
      Limit.liftLinear (q - 1) q (Induced.family (q - (1 + q) * η)) (Induced.family_incl _)
        (toLimit (q - 1) q n x) = Induced.family (q - (1 + q) * η) n x := rfl
  refine isMarkovTrace_and_apply_idem_iff.2 ⟨?_, fun x y => ?_, fun n x =>
    (apply_mul_idem_iff_apply_mul_T hq η _ n x).2 ?_⟩
  · rw [← map_one (toLimit (q - 1) q 0), h, Induced.family_one]
  · obtain ⟨n, x, y, rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
    rw [← map_mul, ← map_mul, h, h, Induced.family_comm]
  · have e := Induced.family_mid (a := q - 1) (b := q) (q - (1 + q) * η) n x 1
    rw [map_one, mul_one, mul_one] at e
    rw [← toLimit_incl (q - 1) q (Nat.le_succ (n + 1)) x, ← map_mul, h, h, e,
      Induced.family_incl]

/-- **The radical of the trace is the radical of the skein pairing.** Let `t` be a root `q^(1/2N)`,
`q ≠ ±1` and `q^N ≠ 1`. Let `X` be the framed Homfly polynomial with the crossing relation
`q^(1/2N) L₊ - q^(-1/2N) L₋ = (q^(1/2) - q^(-1/2)) L₀` and the value `q^((N² - 1)/2N)` of a positive
kink, and let `φ` map combinations of braids to the Hecke algebra, with `q^((N+1)/2N) σ_i` going to
the generator. Then `φ a` lies in the radical exactly when `X` vanishes on the closures of all
products `a b`. -/
theorem mem_traceRadical_iff_closure {N n : ℕ} {q : ℂ} (t : ℂˣ) (ht : (t : ℂ) ^ (2 * N) = q)
    (hq : q ^ 2 ≠ 1) (hN : q ^ N ≠ 1)
    {X : ClosedSkein Set.univ t⁻¹ (t ^ (N * N))⁻¹ ((t : ℂ) ^ N - ((t : ℂ) ^ N)⁻¹) →ₗ[ℂ] ℂ}
    (hX : IsFramedHomflyPolynomial _ _ _ X)
    (φ : MonoidAlgebra ℂ (Braid.BraidGroup n) →ₐ[ℂ] HeckeAlgebraB ℂ (q - 1) q n)
    (hφ : ∀ i, (t : ℂ) ^ (N + 1) • φ (.of ℂ _ (Braid.BraidGroup.σ i)) = T (q - 1) q i)
    (a : MonoidAlgebra ℂ (Braid.BraidGroup n)) :
    φ a ∈ traceRadical q N n ↔ ∀ b, X (ClosedSkein.pushMap isEmbeddingFamily_id_univ _ _ _
      fun _ => Annulus.closureLin _ _ _ n (a * b)) = 0 := by
  have h1 : 1 + q ≠ 0 := fun h => hq (by linear_combination (q - 1) * h)
  have h2 : q ≠ 1 := fun h => hq (by rw [h, one_pow])
  obtain ⟨s, hst⟩ : ∃ s : ℂˣ, s = t ^ N := ⟨_, rfl⟩
  have hsv : (t : ℂ) ^ N = s := by rw [hst, Units.val_pow_eq_pow_val]
  have hs : (s : ℂ) ^ 2 = q := by rw [← ht, ← hsv, ← pow_mul, mul_comm]
  have hz : (s : ℂ) - (s : ℂ)⁻¹ ≠ 0 := fun h => h2 (by
    rw [← hs]
    linear_combination (s : ℂ) * h + mul_inv_cancel₀ s.ne_zero)
  have hv : (((t ^ (N * N))⁻¹ : ℂˣ) : ℂ) ^ 2 = (q ^ N)⁻¹ := by
    rw [← ht, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, ← pow_mul]
    ring_nf
  have hv1 : (((t ^ (N * N))⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 1 := by rwa [hv, ne_eq, inv_eq_one]
  have hs' : ((s ^ 2 : ℂˣ) : ℂ) = q := by rw [← hs, Units.val_pow_eq_pow_val]
  have hparam : heckeParam (t ^ (N * N))⁻¹ s =
      q - (1 + q) * ((q - q ^ N) / ((1 + q) * (1 - q ^ N))) := by
    have h3 : 1 - q ^ N ≠ 0 := sub_ne_zero.2 (Ne.symm hN)
    have h4 : q ^ N ≠ 0 := pow_ne_zero _ (hs' ▸ (s ^ 2).ne_zero)
    rw [heckeParam, hv, mul_sub, mul_inv_cancel₀ s.ne_zero, ← sq, hs]
    have h5 : 1 - (q ^ N)⁻¹ ≠ 0 := by rwa [sub_ne_zero, ne_comm, ne_eq, inv_eq_one]
    field_simp
    ring
  subst hs'
  have hX' : ∀ L, X (ClosedSkein.mk _ _ _ L) = planeInvariant _ _ _ L :=
    Checks.FramedHomfly.apply_mk (by rw [hsv]; exact hz.isUnit) hX
  have hval (u : MonoidAlgebra ℂ (Braid.BraidGroup n)) := apply_pushMap_closureLin_eq_skeinTrace
    _ _ s _ (by rw [hsv]) hv1 hX' isEmbeddingFamily_id_univ n u
  have ht1 : (t : ℂ) ^ (N + 1) * ((t⁻¹ * s⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [pow_succ', hsv, ← Units.val_mul, ← Units.val_mul, ← mul_inv, mul_inv_cancel, Units.val_one]
  obtain rfl : φ = (skeinToHecke t⁻¹ s n).comp (braidSkeinClass _ _ n) := by
    refine MonoidAlgebra.algHom_ext' (Braid.BraidGroup.monoidHom_ext fun i => ?_)
      (Subsingleton.elim _ _)
    refine smul_right_injective _ (pow_ne_zero (N + 1) t.ne_zero) ((hφ i).trans ?_)
    simp only [MonoidHom.comp_apply, MonoidAlgebra.of_apply, MonoidHom.coe_coe, AlgHom.comp_apply,
      braidSkeinClass_single, one_smul, skeinToHecke_ofBraid, skeinBraidHom_σ, smul_smul]
    rw [ht1, one_smul]
  have hδ : circleValue (t ^ (N * N))⁻¹ s ^ n ≠ 0 := by
    refine pow_ne_zero n (div_ne_zero (fun h => hv1 ?_) hz)
    rw [sq]
    nth_rw 1 [← sub_eq_zero.1 h]
    exact inv_mul_cancel₀ (Units.ne_zero _)
  have hc : Function.Surjective (braidSkeinClass (t⁻¹ : ℂˣ).1⁻¹ ((s : ℂ) - (s : ℂ)⁻¹) n) := by
    have h : braidSkeinClass (t⁻¹ : ℂˣ).1⁻¹ ((s : ℂ) - (s : ℂ)⁻¹) n = RingQuot.mkAlgHom ℂ _ :=
      MonoidAlgebra.algHom_ext' (MonoidHom.ext fun g =>
        (braidSkeinClass_single _ _ g 1).trans (one_smul _ _)) (Subsingleton.elim _ _)
    exact h ▸ RingQuot.mkAlgHom_surjective ℂ _
  rw [mem_traceRadical_iff h1 (isMarkovTrace_liftLinear h1).1 (isMarkovTrace_liftLinear h1).2,
    ((skeinToHecke_surjective t⁻¹ s n).comp hc).forall]
  refine forall_congr' fun b => ?_
  rw [hval, skeinTrace_apply, hparam, mul_eq_zero_iff_left hδ, map_mul (braidSkeinClass _ _ n),
    map_mul (skeinToHecke t⁻¹ s n)]
  exact Iff.rfl

end HeckeAlgebraB
