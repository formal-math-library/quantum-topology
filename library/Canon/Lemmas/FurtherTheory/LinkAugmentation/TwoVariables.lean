import Canon.KnotContact.AugmentationCurve
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Torus
import Canon.Lemmas.KnotContact.AugmentationCurve

/-!
# The two-variable augmentation polynomials

The two-variable augmentation polynomial of Ng is that of Aganagic, Ekholm, Ng and Vafa with the
opposite sign of `μ`.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact MvPolynomial

/-- A quotient by an ideal of the target of a ring isomorphism has the dimension of the quotient by
its inverse image. -/
theorem ringKrullDim_quotient_comap {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : Ideal S) : ringKrullDim (R ⧸ P.comap (e : R →+* S)) = ringKrullDim (S ⧸ P) :=
  ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e
    (Ideal.map_comap_of_surjective (e : R →+* S) e.surjective P).symm)

/-- A change of coordinates carries the part of pure dimension `d` along. -/
theorem purePart_preimage {σ K : Type*} [Field K] (e : MvPolynomial σ K ≃+* MvPolynomial σ K)
    {L : (σ → K) → σ → K} (hL : Function.Surjective L)
    (h : ∀ x f, aeval x (e f) = aeval (L x) f) (d : ℕ) (V : Set (σ → K)) :
    purePart K d (L ⁻¹' V) = L ⁻¹' purePart K d V := by
  set φ : MvPolynomial σ K →+* MvPolynomial σ K := (e : MvPolynomial σ K →+* MvPolynomial σ K)
  have hφ : ∀ f, φ f = e f := fun f => rfl
  have hV : vanishingIdeal K V = (vanishingIdeal K (L ⁻¹' V)).comap φ := by
    ext f
    simp only [Ideal.mem_comap, mem_vanishingIdeal_iff]
    refine ⟨fun hf x hx => (h x f).trans (hf _ hx), fun hf v hv => ?_⟩
    obtain ⟨x, rfl⟩ := hL v
    exact (h x f).symm.trans (hf x hv)
  have hmin : (vanishingIdeal K V).minimalPrimes =
      Ideal.comap φ '' (vanishingIdeal K (L ⁻¹' V)).minimalPrimes := by
    rw [hV, Ideal.comap_minimalPrimes_eq_of_surjective e.surjective]
  have hz : ∀ (x : σ → K) (P : Ideal (MvPolynomial σ K)),
      L x ∈ zeroLocus K (P.comap φ) ↔ x ∈ zeroLocus K P := fun x P => by
    refine ⟨fun hP f hf => ?_, fun hP f hf => (h x f).symm.trans (hP _ hf)⟩
    have := hP (e.symm f) (by rwa [Ideal.mem_comap, hφ, RingEquiv.apply_symm_apply])
    rwa [← h, RingEquiv.apply_symm_apply] at this
  ext x
  rw [Set.mem_preimage, mem_purePart, mem_purePart, hmin]
  constructor
  · rintro ⟨P, hP, hd, hx⟩
    exact ⟨_, ⟨P, hP, rfl⟩, (ringKrullDim_quotient_comap e P).trans hd, (hz x P).2 hx⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, hd, hx⟩
    exact ⟨P, hP, (ringKrullDim_quotient_comap e P).symm.trans hd, (hz x P).1 hx⟩

/-- The change of the sign of the second of two variables. -/
def negSecond (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  have h : (aeval ![X 0, -X 1]).comp (aeval ![X 0, -X 1]) = AlgHom.id R (MvPolynomial (Fin 2) R) :=
    algHom_ext fun i => by fin_cases i <;> simp
  AlgEquiv.ofAlgHom (aeval ![X 0, -X 1]) (aeval ![X 0, -X 1]) h h

/-- The change of sign is a substitution. -/
theorem negSecond_apply {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    negSecond R f = aeval ![X 0, -X 1] f := rfl

/-- The value of a polynomial after the change of sign. -/
theorem aeval_negSecond {R : Type*} [CommRing R] (x : Fin 2 → R) (f : MvPolynomial (Fin 2) R) :
    aeval x (negSecond R f) = aeval ![x 0, -x 1] f := by
  rw [negSecond_apply, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

/-- The change of sign commutes with extending the coefficients. -/
theorem map_negSecond {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) : map φ (negSecond R f) = negSecond S (map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [negSecond_apply]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul]
    fin_cases i <;> simp [negSecond_apply]

/-- The change of sign of a point of the plane is onto. -/
theorem surjective_neg : Function.Surjective fun p : Fin 2 → ℂ => ![p 0, -p 1] := fun p =>
  ⟨![p 0, -p 1], by funext i; fin_cases i <;> simp⟩

/-- The curves of the variety of Ng are those of the slice `Q = 1` with the sign of `μ` changed. -/
theorem purePart_augmentationVariety (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    purePart ℂ 1 (augmentationVariety n w) = (fun p => ![p 0, -p 1]) ⁻¹'
      purePart ℂ 1 {p | ![p 0, p 1, 1, 1] ∈ augmentationSet n w} := by
  rw [← purePart_preimage (negSecond ℂ).toRingEquiv surjective_neg aeval_negSecond,
    augmentationVariety_eq]
  rfl

/-- An automorphism preserves and reflects the lack of repeated factors. -/
theorem squarefree_map_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R} :
    Squarefree (e x) ↔ Squarefree x := by
  refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · have := h (e y) (by rw [← map_mul]; exact map_dvd e hy)
    simpa using this.map e.symm
  · have := h (e.symm y) (by rw [← map_mul, ← e.symm_apply_apply x]; exact map_dvd e.symm hy)
    simpa using this.map e

/-- The polynomial of Ng for the curves of a knot is that of Aganagic, Ekholm, Ng and Vafa with the
opposite sign of `μ`. -/
theorem isTwoVariableAugmentationPolynomial_negSecond_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (hne : (purePart ℂ 1 (augmentationVariety n w)).Nonempty)
    (A : MvPolynomial (Fin 2) ℤ) :
    IsTwoVariableAugmentationPolynomial n w (negSecond ℤ A) ↔
      CutsOut A 1 {p | ![p 0, p 1, 1, 1] ∈ augmentationSet n w} := by
  have hz : zeroLocus ℂ (Ideal.span {negSecond ℂ (map (Int.castRingHom ℂ) A)}) =
      (fun p => ![p 0, -p 1]) ⁻¹' zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) := by
    ext x
    simp only [zeroLocus_span, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      forall_eq, aeval_negSecond]
  have hC : ∀ d : ℤ, C d ∣ negSecond ℤ A ↔ C d ∣ A := fun d => by
    have h : negSecond ℤ (C d) = C d := (negSecond ℤ).commutes d
    simpa only [h] using map_dvd_iff (negSecond ℤ) (a := C d) (b := A)
  have hV := purePart_augmentationVariety n w
  rw [hV] at hne
  obtain ⟨x, hx⟩ := id hne
  have hS : ∀ x ∈ {p : Fin 2 → ℂ | ![p 0, p 1, 1, 1] ∈ augmentationSet n w}, ∀ i, x i ≠ 0 := by
    rintro x ⟨-, l, m, U, V, he, -⟩
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp at e0 e1
    exact Fin.forall_fin_two.2 ⟨e0 ▸ l.ne_zero, e1 ▸ m.ne_zero⟩
  simp only [isTwoVariableAugmentationPolynomial_iff, CutsOut, hw, hV, map_negSecond, hz, hne,
    hne.ne_empty, true_and, false_and, false_or, hC, surjective_neg.preimage_injective.eq_iff]
  exact and_congr_right fun _ => and_congr (squarefree_map_iff (negSecond ℂ).toRingEquiv)
    ⟨fun h => ⟨not_X_dvd_of_zeroLocus_eq (by simp) hS ⟨_, hx⟩ h, h⟩, And.right⟩

/-- The slice `Q = 1` of a knot is cut out by a polynomial. -/
theorem exists_cutsOut_slice {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) :
    ∃ A : MvPolynomial (Fin 2) ℤ, CutsOut A 1 {p | ![p 0, p 1, 1, 1] ∈ augmentationSet n w} := by
  rcases (purePart ℂ 1 (augmentationVariety n w)).eq_empty_or_nonempty with h | h
  · rw [purePart_augmentationVariety, Set.preimage_eq_empty_iff, surjective_neg.range_eq,
      Set.disjoint_univ] at h
    exact ⟨1, fun d hd => by simpa using (isUnit_of_dvd_one hd).map (eval (0 : Fin 2 → ℤ)),
      by simp, fun i hi => X_prime.not_isUnit (isUnit_of_dvd_one hi), by simp [h]⟩
  · obtain ⟨A, hA⟩ := exists_isTwoVariableAugmentationPolynomial hw
    exact ⟨(negSecond ℤ).symm A, (isTwoVariableAugmentationPolynomial_negSecond_iff hw h _).1
      (by rwa [AlgEquiv.apply_symm_apply])⟩

end FurtherTheory.LinkAugmentation
