import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRegular
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights
import Mathlib.RingTheory.Ideal.Operations

/-!
# An obstruction to null-homotopy between webs of a crossing

Kill the bottom corners.  Then the potential is the power sum of the union of the top corners,
whose elementary symmetric polynomials lie in the rows.  If this power sum is a sum of products
`c d` with every `d v` in the killed rows of the source and every `c` killed by a test map of the
target, then `v` is the value at the empty set of an element that is closed up to such `c` and
the bottom.  So a test map that kills the bottom and the rows kills the image of `v` under a
null-homotopic map.

## Main results

* `FoamCat.map_eq_zero_of_isNullHomotopic`: the obstruction.
-/

open MvPolynomial

namespace FoamCat

variable {a b : ℕ} {K : Type} [Field K] {N : ℕ}

/-- The generating polynomial of a corner in the ring of the corners. -/
noncomputable def cornerPoly (a b : ℕ) (K : Type) [Field K] (i : Fin 4) :
    Polynomial (MvPolynomial (Σ i, Fin (cornerColour a b i)) K) :=
  segmentPoly (cornerColour a b) K i

/-- The generating polynomial of a corner in the ring of all segments. -/
theorem map_cornerPoly (t : CrossingState a b) (i : Fin 4) :
    (cornerPoly a b K i).map ((crossingWeb a b t).boundaryInclusion K).toRingHom =
      crossingPoly K t (Sum.inl i) :=
  map_segmentPoly _ i (coeff_zero_segmentPoly _ _ _)
    (natDegree_segmentPoly_le (crossingWeb a b t).colour K (Sum.inl i)) fun j => by
      rw [MarkedWeb.boundaryInclusion, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      exact ((coeff_succ_segmentPoly (crossingWeb a b t).colour K (Sum.inl i) j).trans
        (dif_pos j.isLt)).symm

/-- The map that sets the variables of the bottom corners to zero. -/
noncomputable def killBottom (K : Type) [Field K] (t : CrossingState a b) :
    MvPolynomial (crossingWeb a b t).Var K →ₐ[K] MvPolynomial (crossingWeb a b t).Var K :=
  aeval fun v => Sum.elim (fun i : Fin 4 => if (i : ℕ) < 2 then 0 else X v) (fun _ => X v) v.1

/-- The bottom corners are killed. -/
theorem map_crossingPoly_killBottom_bottom (t : CrossingState a b) {i : Fin 4}
    (hi : (i : ℕ) < 2) :
    (crossingPoly K t (Sum.inl i)).map (killBottom K t).toRingHom = 1 :=
  map_segmentPoly _ _ Polynomial.coeff_one_zero (by simp) fun j => by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killBottom, aeval_X]
    exact (if_pos hi).trans
      ((Polynomial.coeff_one).trans (if_neg (Nat.succ_ne_zero _))).symm

/-- Killing the bottom is a map of the kind that keeps the rows regular. -/
theorem crossingRowMap_killBottom (t : CrossingState a b) :
    CrossingRowMap t (killBottom K t).toRingHom := by
  refine ⟨fun s h₀ h₁ => map_segmentPoly _ _ (coeff_zero_segmentPoly _ _ _)
    (natDegree_segmentPoly_le _ _ _) fun j => ?_, ?_,
    Or.inr (map_crossingPoly_killBottom_bottom t Nat.one_lt_two)⟩
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killBottom, aeval_X]
    refine Eq.trans ?_ ((coeff_succ_segmentPoly (crossingWeb a b t).colour K s j).trans
      (dif_pos j.isLt)).symm
    rcases s with i | i
    · refine if_neg fun hi => ?_
      fin_cases i
      · exact h₀ rfl
      · exact h₁ rfl
      · simp at hi
      · simp at hi
    · rfl
  · rw [map_crossingPoly_killBottom_bottom t Nat.two_pos]
    exact one_mem _

/-- Where the rows and the bottom vanish, the union of the top corners is empty. -/
theorem map_top_eq_one (t : CrossingState a b) {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var K →+* A)
    (hrows : ∀ r, φ ((crossingWeb a b t).rowRight K r) = 0)
    (hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t (Sum.inl i)).map φ = 1) :
    (crossingPoly K t (Sum.inl 2)).map φ * (crossingPoly K t (Sum.inl 3)).map φ = 1 := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := (crossing_map_rowRight_eq_zero_iff t φ).1 hrows
  rw [e₃, ← mul_assoc, e₂, e₀, hbot 0 Nat.two_pos, one_mul, e₁, hbot 1 Nat.one_lt_two]

/-- Where the rows and the bottom vanish, the elementary symmetric polynomials of the union of
the top corners vanish. -/
theorem map_coeff_top_eq_zero (t : CrossingState a b) {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var K →+* A)
    (hrows : ∀ r, φ ((crossingWeb a b t).rowRight K r) = 0)
    (hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t (Sum.inl i)).map φ = 1) (i : ℕ) :
    (φ.comp ((crossingWeb a b t).boundaryInclusion K).toRingHom)
      ((cornerPoly a b K 2 * cornerPoly a b K 3).coeff (i + 1)) = 0 := by
  rw [← Polynomial.coeff_map, Polynomial.map_mul, ← Polynomial.map_map,
    ← Polynomial.map_map, map_cornerPoly, map_cornerPoly, map_top_eq_one t φ hrows hbot,
    Polynomial.coeff_one, if_neg (Nat.succ_ne_zero i)]

/-- A member of a product of ideals is a finite sum of products. -/
theorem exists_sum_mul_of_mem_mul {R : Type*} [CommRing R] {I J : Ideal R} {p : R}
    (h : p ∈ I * J) :
    ∃ (m : ℕ) (c d : Fin m → R), (∀ i, c i ∈ I) ∧ (∀ i, d i ∈ J) ∧ ∑ i, c i * d i = p := by
  refine Submodule.mul_induction_on h (fun x hx y hy => ⟨1, fun _ => x, fun _ => y, fun _ => hx,
    fun _ => hy, by simp⟩) ?_
  rintro x y ⟨m, c, d, hc, hd, rfl⟩ ⟨m', c', d', hc', hd', rfl⟩
  refine ⟨m + m', Fin.append c c', Fin.append d d', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [hd, hd']
  · simp [Fin.sum_univ_add]

/-- The power sum in elementary symmetric polynomials at elements of two ideals is in their
product if the element of the exponent is. -/
theorem aeval_powerSum_mem_mul {R : Type*} [CommRing R] [Algebra K R] {I J : Ideal R} {m : ℕ}
    (E : Fin m → R) (hI : ∀ i, E i ∈ I) (hJ : ∀ i, E i ∈ J)
    (hN : ∀ i : Fin m, (i : ℕ) = N → E i ∈ I * J) :
    aeval E (powerSumInElementary K m N) ∈ I * J := by
  classical
  have hP := isWeightedHomogeneous_powerSumInElementary K m N
  rw [(powerSumInElementary K m N).as_sum, map_sum]
  refine sum_mem fun μ hμ => ?_
  have hw := hP (mem_support_iff.1 hμ)
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [show μ = 0 from Finsupp.ext hn, map_zero] at hw
    omega
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = Finsupp.single i 1 + ν :=
    ⟨μ - Finsupp.single i 1, (add_tsub_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
  rw [monomial_single_add, map_mul, pow_one, aeval_X]
  by_cases hν : ν = 0
  · subst hν
    rw [add_zero, Finsupp.weight_single, one_smul] at hw
    exact Ideal.mul_mem_right _ _ (hN i (by omega))
  · obtain ⟨j, hj⟩ : ∃ j, ν j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hν (Finsupp.ext hn)
    obtain ⟨ν', rfl⟩ : ∃ ν', ν = Finsupp.single j 1 + ν' :=
      ⟨ν - Finsupp.single j 1, (add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
    rw [monomial_single_add, map_mul, pow_one, aeval_X]
    exact Ideal.mul_mem_mul (hI i) (Ideal.mul_mem_right _ _ (hJ j))

variable [CharZero K]

/-- The power sums at the top are the power sum of the union of the top corners. -/
theorem cornerPower_add_cornerPower (t : CrossingState a b) (N : ℕ) :
    cornerPower a b K N 2 + cornerPower a b K N 3 =
      aeval (fun i : Fin (b + a) =>
          (cornerPoly a b K 2 * cornerPoly a b K 3).coeff ((i : ℕ) + 1))
        (powerSumInElementary K (b + a) N) := by
  set W := crossingWeb a b t with hW
  apply rename_injective (fun v : W.BoundaryVar => (⟨Sum.inl v.1, v.2⟩ : W.Var)) (by
    rintro ⟨i, x⟩ ⟨i', x'⟩ h
    cases h
    rfl)
  show W.boundaryInclusion K _ = W.boundaryInclusion K _
  rw [map_add, boundaryInclusion_cornerPower, boundaryInclusion_cornerPower,
    ← AlgHom.comp_apply, comp_aeval]
  have hl : [(Sum.inl 2 : Fin 4 ⊕ W.Inner), Sum.inl 3].Nodup := by
    exact List.nodup_cons.2 ⟨fun h => absurd (Sum.inl_injective (List.mem_singleton.1 h))
      (by decide), List.nodup_singleton _⟩
  have h := W.aeval_powerSum_unionPoly (K := K) N hl (m := b + a)
    (by simp [MarkedWeb.colour, cornerColour])
  refine (Eq.trans (by simp; rfl) h.symm).trans (congrArg (fun g => aeval g _) (funext fun i => ?_))
  rw [MarkedWeb.esymmUnion_eq, MarkedWeb.unionPoly_pair]
  show ((crossingPoly K t (Sum.inl 2)) * crossingPoly K t (Sum.inl 3)).coeff _ = _
  rw [← map_cornerPoly, ← map_cornerPoly, ← Polynomial.map_mul, Polynomial.coeff_map]
  rfl

omit [CharZero K] in
/-- Killing the bottom kills the power sums there. -/
theorem killBottom_cornerPower (t : CrossingState a b) {i : Fin 4} (hi : (i : ℕ) < 2) :
    killBottom K t ((crossingWeb a b t).boundaryInclusion K (cornerPower a b K N i)) = 0 := by
  rw [cornerPower, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval]
  rw [show (fun j : Fin (cornerColour a b i) => ((killBottom K t).comp
      ((crossingWeb a b t).boundaryInclusion K)) (X ⟨i, j⟩)) = fun _ => 0 from funext fun j => by
    simp [killBottom, MarkedWeb.boundaryInclusion]; omega]
  rw [show (fun _ : Fin (cornerColour a b i) => (0 : MvPolynomial (crossingWeb a b t).Var K)) = 0
    from rfl, aeval_zero]
  refine (congrArg _ ?_).trans (map_zero _)
  refine (isWeightedHomogeneous_powerSumInElementary K _ N).coeff_eq_zero 0 ?_
  rw [map_zero]
  omega

omit [CharZero K] in
/-- A map of rings commutes with the differential with its images as entries. -/
theorem mapRange_differential {P : Type*} [CommRing P] {m : ℕ} (θ : P →+* P) (u v : Fin m → P)
    (x : Finset (Fin m) →₀ P) :
    Finsupp.mapRange θ (map_zero θ) (Koszul.differential u v x) =
      Koszul.differential (θ ∘ u) (θ ∘ v) (Finsupp.mapRange θ (map_zero θ) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add θ.map_add, hx, hy, ← map_add,
      ← Finsupp.mapRange_add θ.map_add]
  | single S c =>
    rw [Finsupp.mapRange_single]
    show Finsupp.mapRange.addMonoidHom θ.toAddMonoidHom _ = _
    simp only [Koszul.differential, Finsupp.linearCombination_single, Finset.smul_sum, map_sum,
      Finsupp.smul_single, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [apply_ite θ]

omit [CharZero K] in
/-- Killing the bottom twice is killing it once. -/
theorem killBottom_killBottom (t : CrossingState a b) (p : MvPolynomial (crossingWeb a b t).Var K) :
    killBottom K t (killBottom K t p) = killBottom K t p := by
  induction p using MvPolynomial.induction_on with
  | C y => simp [killBottom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p y hp =>
    simp only [map_mul, hp]
    congr 1
    simp only [killBottom, aeval_X]
    rcases y with ⟨i | i, l⟩
    · dsimp only [Sum.elim_inl]
      split_ifs with hi
      · exact map_zero _
      · rw [aeval_X]
        exact if_neg hi
    · exact aeval_X _ _

omit [CharZero K] in
/-- An additive map that is linear for a map of the ring of the corners killing the bottom does
not see the bottom. -/
theorem map_mapRange_killBottom {t : CrossingState a b} {A : Type*} [CommRing A]
    (Φ : (crossingWeb a b t).Space K →+ A)
    (δ : MvPolynomial (crossingWeb a b t).BoundaryVar K →+* A)
    (hΦ : ∀ q y, Φ ((crossingWeb a b t).boundaryInclusion K q • y) = δ q * Φ y)
    (hδ : ∀ v : (crossingWeb a b t).BoundaryVar, (v.1 : ℕ) < 2 → δ (X v) = 0)
    (y : (crossingWeb a b t).Space K) :
    Φ (Finsupp.mapRange (killBottom K t) (map_zero _) y) = Φ y := by
  have key : ∀ (S : Finset (Fin (crossingWeb a b t).numRows)) p q,
      Φ (Finsupp.single S (killBottom K t p * q)) = Φ (Finsupp.single S (p * q)) := fun S p => by
    induction p using MvPolynomial.induction_on with
    | C x =>
      intro q
      rw [killBottom, aeval_C]
      rfl
    | add p p' hp hp' =>
      intro q
      rw [map_add, add_mul, add_mul, Finsupp.single_add, Finsupp.single_add, map_add, map_add,
        hp, hp']
    | mul_X p x hp =>
      intro q
      rw [map_mul, mul_assoc, mul_assoc, hp]
      rw [killBottom, aeval_X]
      rcases x with ⟨i | i, l⟩
      · by_cases hi : (i : ℕ) < 2
        · simp only [Sum.elim_inl, if_pos hi, zero_mul, mul_zero, Finsupp.single_zero, map_zero]
          rw [show p * (X ⟨Sum.inl i, l⟩ * q) =
              (crossingWeb a b t).boundaryInclusion K (X ⟨i, l⟩) • (p * q) by
            rw [MarkedWeb.boundaryInclusion, rename_X, smul_eq_mul]; ring,
            ← Finsupp.smul_single, hΦ, hδ ⟨i, l⟩ hi, zero_mul]
        · simp only [Sum.elim_inl, if_neg hi]
      · rfl
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, hy, hz]
  | single S p =>
    rw [Finsupp.mapRange_single]
    simpa using key S p 1

/-- With the bottom killed, the element `v` extends to one that is closed up to members of the
ring of the corners that a test map kills. -/
theorem exists_closed_element {t t' : CrossingState a b} {A : Type*} [CommRing A]
    (ρ : MvPolynomial (crossingWeb a b t').Var K →+* A)
    (hrows : ∀ r, ρ ((crossingWeb a b t').rowRight K r) = 0)
    (hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t' (Sum.inl i)).map ρ = 1)
    (v : MvPolynomial (crossingWeb a b t).Var K)
    (hsplit : ∀ i l, i + l = N + 1 →
      (cornerPoly a b K 2).coeff i * (cornerPoly a b K 3).coeff l ∈
        RingHom.ker (ρ.comp ((crossingWeb a b t').boundaryInclusion K).toRingHom) *
          Ideal.comap ((killBottom K t).toRingHom.comp
              ((crossingWeb a b t).boundaryInclusion K).toRingHom)
            (Submodule.comap (LinearMap.mulRight (MvPolynomial (crossingWeb a b t).Var K) v)
              (Ideal.span
                (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r))))) :
    ∃ (m : ℕ) (c : Fin m → MvPolynomial (crossingWeb a b t).BoundaryVar K)
      (y : Fin m → (crossingWeb a b t).Space K) (x : (crossingWeb a b t).Space K),
      (∀ r, ρ ((crossingWeb a b t').boundaryInclusion K (c r)) = 0) ∧ x ∅ = v ∧
        Koszul.differential (fun r => killBottom K t ((crossingWeb a b t).rowLeft K N r))
            (fun r => killBottom K t ((crossingWeb a b t).rowRight K r)) x =
          ∑ r, killBottom K t ((crossingWeb a b t).boundaryInclusion K (c r)) • y r := by
  set θ := (killBottom K t).toRingHom with hθdef
  set γ := θ.comp ((crossingWeb a b t).boundaryInclusion K).toRingHom with hγdef
  set δ := ρ.comp ((crossingWeb a b t').boundaryInclusion K).toRingHom with hδdef
  set Iv : Ideal (MvPolynomial (crossingWeb a b t).Var K) :=
    Submodule.comap (LinearMap.mulRight (MvPolynomial (crossingWeb a b t).Var K) v)
      (Ideal.span (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r)))
  -- the power sum at the top is a sum of products of the two kinds
  have htop : ∀ i : ℕ, (cornerPoly a b K 2 * cornerPoly a b K 3).coeff (i + 1) ∈
      RingHom.ker δ ∧ (cornerPoly a b K 2 * cornerPoly a b K 3).coeff (i + 1) ∈ Iv.comap γ := by
    intro i
    refine ⟨map_coeff_top_eq_zero t' ρ hrows hbot i, ?_⟩
    let I := Ideal.span (Set.range fun r => θ ((crossingWeb a b t).rowRight K r))
    have h := map_coeff_top_eq_zero t ((Ideal.Quotient.mk I).comp θ)
      (fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩))
      (fun l hl => by
        rw [← Polynomial.map_map, map_crossingPoly_killBottom_bottom t hl, Polynomial.map_one]) i
    exact Ideal.mul_mem_right v _ (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hp : cornerPower a b K N 2 + cornerPower a b K N 3 ∈ RingHom.ker δ * Iv.comap γ := by
    rw [cornerPower_add_cornerPower t]
    refine aeval_powerSum_mem_mul _ (fun i => (htop i).1) (fun i => (htop i).2) fun i hi => ?_
    rw [Polynomial.coeff_mul, hi]
    exact sum_mem fun x hx => hsplit x.1 x.2 (Finset.mem_antidiagonal.1 hx)
  obtain ⟨m, c, d, hc, hd, hcd⟩ := exists_sum_mul_of_mem_mul hp
  -- a morphism from the factorization of that sum
  let _ := γ.toAlgebra
  have hw' : ∑ r, θ ((crossingWeb a b t).rowLeft K N r) * θ ((crossingWeb a b t).rowRight K r) =
      γ (cornerPower a b K N 2 + cornerPower a b K N 3) := by
    simp only [← map_mul]
    rw [← map_sum, sum_rowLeft_mul_rowRight_crossingWeb, cornerPotential, hγdef,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub,
      map_add _ (cornerPower a b K N 0), map_add, hθdef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [map_add, killBottom_cornerPower t (i := 0) Nat.two_pos,
      killBottom_cornerPower t (i := 1) Nat.one_lt_two, add_zero, sub_zero]
  let f₀R : MvPolynomial (Σ i, Fin (cornerColour a b i)) K →ₗ[MvPolynomial
      (Σ i, Fin (cornerColour a b i)) K] MvPolynomial (crossingWeb a b t).Var K :=
    LinearMap.toSpanSingleton _ _ v
  obtain ⟨F, -, hF0, hFcomm⟩ := Koszul.exists_morphism (a := c) (b := d)
    (w := cornerPower a b K N 2 + cornerPower a b K N 3)
    (a' := fun r => θ ((crossingWeb a b t).rowLeft K N r))
    ((crossingRowMap_killBottom t).isExact (K := K)) hcd hw' f₀R (fun p hp' => by
      have h : p ∈ Iv.comap γ := Ideal.span_le.2 (Set.range_subset_iff.2 hd) hp'
      simp only [f₀R, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
      exact h)
  refine ⟨m, c, fun r => F (Finsupp.single (symmDiff ∅ {r}) 1), F (Finsupp.single ∅ 1), hc,
    by rw [hF0, Finsupp.single_eq_same]; simp [f₀R], ?_⟩
  refine (hFcomm _).symm.trans ?_
  rw [Koszul.differential, Finsupp.linearCombination_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.notMem_empty, if_false, Finset.filter_empty, Finset.card_empty, pow_zero,
    one_mul]
  conv_lhs => rw [← mul_one (c r), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Finsupp.ext fun S => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, Algebra.smul_def]
    rfl

omit [CharZero K] in
/-- An idempotent map of rings does not distinguish a differential from that with the images of
its entries. -/
theorem mapRange_differential_idem {P : Type*} [CommRing P] {m : ℕ} (θ : P →+* P)
    (hθ : ∀ p, θ (θ p) = θ p) (u v : Fin m → P) (x : Finset (Fin m) →₀ P) :
    Finsupp.mapRange θ (map_zero θ) (Koszul.differential u v x) =
      Finsupp.mapRange θ (map_zero θ) (Koszul.differential (θ ∘ u) (θ ∘ v) x) := by
  rw [mapRange_differential, mapRange_differential]
  congr 2
  · exact funext fun r => (hθ _).symm
  · exact funext fun r => (hθ _).symm

/-- **Obstruction.** -/
theorem map_eq_zero_of_isNullHomotopic {t t' : CrossingState a b} {j : ℤ}
    {f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    {f₀ : MvPolynomial (crossingWeb a b t).Var K → MvPolynomial (crossingWeb a b t').Var K}
    (hf₀ : ∀ x, f x ∅ = f₀ (x ∅)) (hnull : MarkedWeb.IsNullHomotopic N f j)
    {A : Type*} [CommRing A] (ρ : MvPolynomial (crossingWeb a b t').Var K →+* A)
    (hrows : ∀ r, ρ ((crossingWeb a b t').rowRight K r) = 0)
    (hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t' (Sum.inl i)).map ρ = 1)
    (v : MvPolynomial (crossingWeb a b t).Var K)
    (hsplit : ∀ i l, i + l = N + 1 →
      (cornerPoly a b K 2).coeff i * (cornerPoly a b K 3).coeff l ∈
        RingHom.ker (ρ.comp ((crossingWeb a b t').boundaryInclusion K).toRingHom) *
          Ideal.comap ((killBottom K t).toRingHom.comp
              ((crossingWeb a b t).boundaryInclusion K).toRingHom)
            (Submodule.comap (LinearMap.mulRight (MvPolynomial (crossingWeb a b t).Var K) v)
              (Ideal.span
                (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r))))) :
    ρ (f₀ v) = 0 := by
  obtain ⟨m, c, y, x, hc, hxv, hDx⟩ := exists_closed_element (t := t) (N := N) ρ hrows hbot v hsplit
  obtain ⟨h, hlin, -, hfh⟩ := hnull
  let Φ : (crossingWeb a b t).Space K →+ A :=
    ρ.toAddMonoidHom.comp ((Finsupp.applyAddHom ∅).comp h.toAddMonoidHom)
  let δ : MvPolynomial (crossingWeb a b t).BoundaryVar K →+* A :=
    ρ.comp ((crossingWeb a b t').boundaryInclusion K).toRingHom
  have hΦ : ∀ q y, Φ ((crossingWeb a b t).boundaryInclusion K q • y) = δ q * Φ y := fun q y => by
    show ρ (h _ ∅) = _
    rw [hlin, Finsupp.smul_apply, smul_eq_mul, map_mul]
    rfl
  have hδ : ∀ w : (crossingWeb a b t).BoundaryVar, (w.1 : ℕ) < 2 → δ (X w) = 0 := fun w hw => by
    have h₁ := congrArg (Polynomial.coeff · ((w.2 : ℕ) + 1)) (hbot w.1 hw)
    rw [← map_cornerPoly t', Polynomial.map_map, Polynomial.coeff_map, cornerPoly,
      coeff_succ_segmentPoly, dif_pos w.2.isLt, Polynomial.coeff_one,
      if_neg (Nat.succ_ne_zero _)] at h₁
    exact h₁
  have hkill := map_mapRange_killBottom Φ δ hΦ hδ
  have hzero : Φ ((crossingWeb a b t).differential K N x) = 0 := by
    have hsame : Φ ((crossingWeb a b t).differential K N x) =
        Φ (Koszul.differential (fun r => killBottom K t ((crossingWeb a b t).rowLeft K N r))
          (fun r => killBottom K t ((crossingWeb a b t).rowRight K r)) x) := by
      have e := mapRange_differential_idem (killBottom K t).toRingHom (killBottom_killBottom t)
        ((crossingWeb a b t).rowLeft K N) ((crossingWeb a b t).rowRight K) x
      exact (hkill _).symm.trans ((congrArg Φ e).trans (hkill _))
    rw [hsame, hDx, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← hkill, show Finsupp.mapRange (killBottom K t) (map_zero _)
        (killBottom K t ((crossingWeb a b t).boundaryInclusion K (c r)) • y r) =
      Finsupp.mapRange (killBottom K t) (map_zero _)
        ((crossingWeb a b t).boundaryInclusion K (c r) • y r) from
      Finsupp.ext fun S => by simp [killBottom_killBottom], hkill, hΦ,
      show δ (c r) = 0 from hc r, zero_mul]
  rw [← hxv, ← hf₀, hfh, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Finsupp.add_apply, map_add, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    show ρ (h ((crossingWeb a b t).differential K N x) ∅) = 0 from hzero, zero_add]
  have hle : Ideal.span (Set.range ((crossingWeb a b t').rowRight K)) ≤ RingHom.ker ρ :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hrows)
  refine hle ?_
  show (Koszul.differential ((crossingWeb a b t').rowLeft K N) ((crossingWeb a b t').rowRight K)
    (h x)) ∅ ∈ _
  rw [Koszul.differential_eq, LinearMap.add_apply, Finsupp.add_apply]
  refine add_mem ?_ (Koszul.lowering_apply_empty_mem _ _)
  rw [Koszul.AtLeast.raising (i := 0) (fun S hS => absurd hS (Nat.not_lt_zero _)) _ ∅ (by simp)]
  exact zero_mem _

end FoamCat
