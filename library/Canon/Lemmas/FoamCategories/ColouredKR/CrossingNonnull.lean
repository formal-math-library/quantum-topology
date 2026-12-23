import Canon.Lemmas.FoamCategories.ColouredKR.CrossingMorphisms
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingObstruction
import Canon.Lemmas.FoamCategories.ColouredKR.InverseSeries
import Canon.Lemmas.FoamCategories.ColouredKR.TopPower

/-!
# A step of a crossing is not null-homotopic

For colours at most `N` the obstruction is read off at a test point with trivial bottom.
Downwards the upper rung is empty, the right middle has an alphabet with a short inverse series
and the tested element is a power of the top elementary symmetric polynomial of the right middle.
Upwards the lower rung and both middles are empty, the top left corner has such an alphabet and
the tested element is a power of its top elementary symmetric polynomial.

## Main results

* `FoamCat.not_isNullHomotopic_stepMorphism`.
-/

open Polynomial

namespace FoamCat

variable {a b N : ℕ} {K : Type} [Field K]

/-- A coefficient past the first factor of a product, times an element that kills the positive
coefficients of the second. -/
theorem coeff_mul_mul_eq_zero {A : Type*} [CommRing A] {U W : A[X]} {l : ℕ} {z : A}
    (hU : U.natDegree < l) (hW : ∀ y, 1 ≤ y → z * W.coeff y = 0) :
    (U * W).coeff l * z = 0 := by
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.2 with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (p := U) (by omega), zero_mul, zero_mul]
  · rw [mul_assoc, mul_comm _ z, hW _ h, mul_zero]

/-- The coefficient below a power of the variable as modulus. -/
theorem topCoeff_X_pow {A : Type*} [CommRing A] (m : ℕ) (p : A[X]) :
    topCoeff (X ^ (m + 1)) m p = p.coeff m := by
  conv_rhs => rw [← modByMonic_add_div p (X ^ (m + 1) : A[X])]
  rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero, topCoeff_apply]

/-- The root polynomial of an empty alphabet. -/
theorem rootPoly_one {A : Type*} [CommRing A] (m : ℕ) :
    rootPoly (1 : A[X]).coeff m = X ^ m := by
  rw [rootPoly, Finset.sum_eq_single 0 (fun i _ hi => by simp [coeff_one, hi])
    (fun h => absurd (by simp) h)]
  simp

/-- A coefficient of a root polynomial. -/
theorem coeff_rootPoly {A : Type*} [CommRing A] (e : ℕ → A) {m i : ℕ} (hi : i ≤ m) :
    (rootPoly e m).coeff i = (-1) ^ (m - i) * e (m - i) := by
  rw [rootPoly, finsetSum_coeff, Finset.sum_eq_single (m - i) (fun j hj hne => by
    rw [coeff_C_mul_X_pow, if_neg]
    have := Finset.mem_range.1 hj
    omega) (fun h => absurd (Finset.mem_range.2 (by omega)) h), coeff_C_mul_X_pow,
    if_pos (by omega)]

/-- The image of the root polynomial of a segment. -/
theorem map_segmentRoots {t : CrossingState a b} {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var K →+* A) {s : Fin 4 ⊕ Fin 4} {Q : A[X]}
    (h : (crossingPoly K t s).map φ = Q) :
    (segmentRoots K t s).map φ = rootPoly Q.coeff ((crossingWeb a b t).colour s) := by
  rw [segmentRoots, map_rootPoly, ← h]
  congr 1
  funext i
  rw [coeff_map]
  rfl

/-- The image of a coefficient at a corner. -/
theorem map_boundaryInclusion_cornerPoly {t : CrossingState a b} {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var K →+* A) (i : Fin 4) (j : ℕ) :
    φ ((crossingWeb a b t).boundaryInclusion K ((cornerPoly a b K i).coeff j)) =
      ((crossingPoly K t (Sum.inl i)).map φ).coeff j := by
  rw [← map_cornerPoly, coeff_map, coeff_map]
  rfl

/-- The equations of the rows with the bottom killed. -/
theorem killed_equations (t : CrossingState a b) :
    ∃ q : MvPolynomial (crossingWeb a b t).Var K →+*
        MvPolynomial (crossingWeb a b t).Var K ⧸
          Ideal.span (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r)),
      q = (Ideal.Quotient.mk _).comp (killBottom K t).toRingHom ∧
      (crossingPoly K t (Sum.inr 1)).map q = (crossingPoly K t (Sum.inr 0)).map q ∧
      (crossingPoly K t (Sum.inr 0)).map q * (crossingPoly K t (Sum.inr 2)).map q = 1 ∧
      (crossingPoly K t (Sum.inl 2)).map q * (crossingPoly K t (Sum.inr 3)).map q =
        (crossingPoly K t (Sum.inr 1)).map q ∧
      (crossingPoly K t (Sum.inl 3)).map q =
        (crossingPoly K t (Sum.inr 3)).map q * (crossingPoly K t (Sum.inr 2)).map q := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨e₀, e₁, e₂, e₃⟩ := (crossing_map_rowRight_eq_zero_iff t
    ((Ideal.Quotient.mk (Ideal.span (Set.range fun r =>
      killBottom K t ((crossingWeb a b t).rowRight K r)))).comp (killBottom K t).toRingHom)).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have hb : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t (Sum.inl i)).map
      ((Ideal.Quotient.mk (Ideal.span (Set.range fun r =>
        killBottom K t ((crossingWeb a b t).rowRight K r)))).comp (killBottom K t).toRingHom) = 1 :=
    fun i hi => by
      rw [← Polynomial.map_map, map_crossingPoly_killBottom_bottom t hi, Polynomial.map_one]
  rw [hb 0 Nat.two_pos, one_mul] at e₀
  rw [hb 1 Nat.one_lt_two] at e₁
  exact ⟨e₀, e₁, e₂, e₃⟩

/-- The condition on an element of the ring of the corners, read in the quotient. -/
theorem mem_colon_of_mul_eq_zero {t : CrossingState a b}
    {q : MvPolynomial (crossingWeb a b t).Var K →+* MvPolynomial (crossingWeb a b t).Var K ⧸
      Ideal.span (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r))}
    (hq : q = (Ideal.Quotient.mk _).comp (killBottom K t).toRingHom)
    {v : MvPolynomial (crossingWeb a b t).Var K} (hv : killBottom K t v = v)
    {z : MvPolynomial (crossingWeb a b t).BoundaryVar K}
    (h : q ((crossingWeb a b t).boundaryInclusion K z) * q v = 0) :
    z ∈ Ideal.comap ((killBottom K t).toRingHom.comp
          ((crossingWeb a b t).boundaryInclusion K).toRingHom)
        (Submodule.comap (LinearMap.mulRight (MvPolynomial (crossingWeb a b t).Var K) v)
          (Ideal.span
            (Set.range fun r => killBottom K t ((crossingWeb a b t).rowRight K r)))) := by
  rw [← map_mul, hq, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul] at h
  rw [show (killBottom K t).toRingHom v = v from hv] at h
  exact h

/-- A coefficient of a segment away from the bottom is not changed by killing the bottom. -/
theorem killBottom_coeff (t : CrossingState a b) {s : Fin 4 ⊕ Fin 4}
    (h₀ : s ≠ Sum.inl 0) (h₁ : s ≠ Sum.inl 1) (n c : ℕ) :
    killBottom K t ((crossingPoly K t s).coeff n ^ c) = (crossingPoly K t s).coeff n ^ c := by
  rw [map_pow]
  congr 1
  have h := congrArg (coeff · n) ((crossingRowMap_killBottom (K := K) t).map_eq s h₀ h₁)
  simp only [coeff_map] at h
  exact h

variable [CharZero K]

/-- **A step downwards is not null-homotopic.** -/
theorem not_isNullHomotopic_down {t t' : CrossingState a b} (h : (t'.1 : ℕ) + 1 = t.1)
    (hN : a + t.1 ≤ N) {f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    (hf : IsStepMorphism N true t t' f) : ¬ MarkedWeb.IsNullHomotopic N f 1 := by
  intro hnull
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have hat' := t'.2
  set n := b - (t.1 : ℕ) with hn
  obtain ⟨A, _, _, E, R, hE0, hEd, hR0, hRd, hER, hne⟩ := exists_short_inverse K n (t'.1 : ℕ)
  have hA : Nontrivial A := nontrivial_of_ne _ _ (hne 0 0 (Nat.zero_le _) (by simp))
  let Q : Fin 4 ⊕ Fin 4 → A[X] := Sum.elim ![1, 1, R, E] ![R, R, E, 1]
  set ρ := (segmentHom (k := K) t' Q).toRingHom with hρdef
  have hmap : ∀ s, (crossingPoly K t' s).map ρ = Q s := by
    intro s
    rcases s with i | i <;> fin_cases i
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' hR0 (hRd.trans (show (t'.1 : ℕ) ≤ b by omega))
    · exact map_crossingPoly_segmentHom t' hE0 (hEd.trans (show n ≤ a by omega))
    · exact map_crossingPoly_segmentHom t' hR0 hRd
    · exact map_crossingPoly_segmentHom t' hR0 (hRd.trans (Nat.le_add_left _ a))
    · exact map_crossingPoly_segmentHom t' hE0 (hEd.trans (show n ≤ b - t'.1 by omega))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
  have hrows : ∀ r, ρ ((crossingWeb a b t').rowRight K r) = 0 := by
    refine (crossing_map_rowRight_eq_zero_iff t' ρ).2 ?_
    simp only [hmap]
    exact ⟨(one_mul R).symm, (mul_comm R E).trans hER, mul_one R, (one_mul E).symm⟩
  have hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t' (Sum.inl i)).map ρ = 1 := by
    intro i hi
    fin_cases i
    · exact hmap _
    · exact hmap _
    · simp at hi
    · simp at hi
  set v := (crossingPoly K t (Sum.inr 2)).coeff n ^ (t.1 : ℕ) with hv
  have key := map_eq_zero_of_isNullHomotopic (f₀ := stepMap K true t t') hf.2.2 hnull ρ hrows hbot v
    fun i l hil => by
      by_cases hla : a < l
      · rw [coeff_eq_zero_of_natDegree_lt (p := cornerPoly a b K 3)
          ((natDegree_segmentPoly_le (cornerColour a b) K 3).trans_lt hla), mul_zero]
        exact zero_mem _
      by_cases hlc : l ≤ a + t.1 - b
      · rw [coeff_eq_zero_of_natDegree_lt (p := cornerPoly a b K 2)
          ((natDegree_segmentPoly_le (cornerColour a b) K 2).trans_lt
            (show b < i by omega)), zero_mul]
        exact zero_mem _
      refine Ideal.mul_mem_mul ?_ ?_
      · rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_boundaryInclusion_cornerPoly, hmap]
        exact coeff_eq_zero_of_natDegree_lt (hRd.trans_lt (show (t'.1 : ℕ) < i by omega))
      · obtain ⟨q, hq, -, e₁, -, e₃⟩ := killed_equations (K := K) t
        refine mem_colon_of_mul_eq_zero hq (killBottom_coeff t (by decide) (by decide) _ _) ?_
        rw [map_boundaryInclusion_cornerPoly, e₃, map_pow, ← coeff_map]
        refine coeff_mul_mul_eq_zero
          (natDegree_map_le.trans_lt ((natDegree_crossingPoly_le t _).trans_lt
            (show a + t.1 - b < l by omega))) fun y hy => ?_
        have h1 := topPow_mul_coeff_eq (P := (crossingPoly K t (Sum.inr 2)).map q)
          (Q := (crossingPoly K t (Sum.inr 0)).map q) (n := n) (c := t.1)
          (natDegree_map_le.trans (natDegree_crossingPoly_le t _))
          (natDegree_map_le.trans (natDegree_crossingPoly_le t _))
          (by rw [coeff_map, coeff_zero_crossingPoly, map_one])
          (fun i hi => by rw [mul_comm, e₁, coeff_one, if_neg (by omega)]) y
        rw [h1, mul_comm ((crossingPoly K t (Sum.inr 2)).map q), e₁, coeff_one,
          if_neg (by omega), mul_zero]
  obtain ⟨s, hs⟩ : ∃ s, (t.1 : ℕ) = s + 1 := ⟨t.1 - 1, by omega⟩
  set P := rootPoly E.coeff n with hP
  have hσ : (segmentHom (k := K) t (downImage K t t') v).map ρ = C ((-1) ^ n) ^ (t.1 : ℕ) *
      P ^ (t.1 : ℕ) := by
    rw [hv, map_pow, Polynomial.map_pow, ← mul_pow]
    congr 1
    have h₁ := congrArg (coeff · n) (map_crossingPoly_down (k := K) h (Sum.inr 2))
    simp only [coeff_map] at h₁
    rw [show segmentHom (k := K) t (downImage K t t') ((crossingPoly K t (Sum.inr 2)).coeff n) =
      (removeRoot t' (Sum.inr 2) n).coeff n from h₁, removeRoot, coeff_truncPoly n.lt_succ_self]
    refine (map_dropRoot (A := (MvPolynomial (crossingWeb a b t').Var K)[X]) (B := A[X])
      (mapRingHom ρ) X _ n).trans ?_
    rw [coe_mapRingHom, map_X, show (Polynomial.map ρ ∘ fun i =>
        C ((crossingPoly K t' (Sum.inr 2)).coeff i)) = ⇑C ∘ E.coeff from funext fun i => by
      rw [Function.comp_apply, map_C, ← coeff_map, hmap]; rfl,
      dropRoot_eq_eval, ← map_rootPoly, eval_map, eval₂_C_X, map_pow, map_neg, map_one]
  have hW : (segmentRoots K t' (Sum.inr 2)).map ρ = X * P := by
    refine (map_segmentRoots ρ (hmap _)).trans ?_
    show rootPoly E.coeff (b - (t'.1 : ℕ)) = X * P
    rw [show b - (t'.1 : ℕ) = n + 1 by omega, rootPoly_succ,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hEd n.lt_succ_self)]
    simp [hP]
  obtain ⟨G, hG⟩ : X ∣ P ^ s - C (P.coeff 0 ^ s) :=
    X_dvd_iff.2 (by rw [coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero,
      coeff_zero_eq_eval_zero, eval_pow, sub_self])
  have hPm : P.Monic := (monic_rootPoly hE0 n).1
  have hXm : (X * P).Monic := monic_X.mul hPm
  have hval : topCoeff (X * P) n (P ^ (t.1 : ℕ)) = P.coeff 0 ^ s := by
    rw [hs, pow_succ, show P ^ s * P = C (P.coeff 0 ^ s) * P + X * P * G by
      linear_combination P * hG, map_add, topCoeff_mul_self hXm, add_zero, topCoeff_C_mul,
      topCoeff_apply, (modByMonic_eq_self_iff hXm).2 ?_]
    · rw [hP, coeff_rootPoly _ le_rfl]
      simp [hE0]
    · rw [hP, X_mul]
      exact degree_lt_degree_mul_X hPm.ne_zero
  have := key
  rw [stepMap, if_pos rfl, downMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply, map_topCoeff ρ (monic_segmentRoots t' _), hW, hσ,
    ← map_pow C, topCoeff_C_mul, hval, hP, coeff_rootPoly _ (Nat.zero_le n), Nat.sub_zero,
    mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, ← pow_add] at this
  refine hne s 0 (Nat.zero_le _) (by simp; omega) ?_
  rw [hE0, mul_one]
  exact ((isUnit_neg_one (α := A)).pow _).mul_right_eq_zero.1 this

/-- **A step upwards is not null-homotopic.** -/
theorem not_isNullHomotopic_up {t t' : CrossingState a b} (h : (t.1 : ℕ) + 1 = t'.1)
    (hN : a + t'.1 ≤ N) {f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    (hf : IsStepMorphism N false t t' f) : ¬ MarkedWeb.IsNullHomotopic N f 1 := by
  intro hnull
  have hb : (t'.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t'.1.isLt
  have hat := t.2
  set c := a + (t.1 : ℕ) - b with hc
  obtain ⟨A, _, _, E, R, hE0, hEd, hR0, hRd, hER, hne⟩ := exists_short_inverse K b (c + 1)
  have hA : Nontrivial A := nontrivial_of_ne _ _ (hne 0 0 (Nat.zero_le _) (by simp))
  let Q : Fin 4 ⊕ Fin 4 → A[X] := Sum.elim ![1, 1, E, R] ![1, 1, 1, R]
  set ρ := (segmentHom (k := K) t' Q).toRingHom with hρdef
  have hmap : ∀ s, (crossingPoly K t' s).map ρ = Q s := by
    intro s
    rcases s with i | i <;> fin_cases i
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' hE0 hEd
    · exact map_crossingPoly_segmentHom t' hR0 (hRd.trans (show c + 1 ≤ a by omega))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' coeff_one_zero (natDegree_one.trans_le (Nat.zero_le _))
    · exact map_crossingPoly_segmentHom t' hR0 (hRd.trans (show c + 1 ≤ a + t'.1 - b by omega))
  have hrows : ∀ r, ρ ((crossingWeb a b t').rowRight K r) = 0 := by
    refine (crossing_map_rowRight_eq_zero_iff t' ρ).2 ?_
    simp only [hmap]
    exact ⟨(one_mul 1).symm, one_mul 1, hER, (mul_one R).symm⟩
  have hbot : ∀ i : Fin 4, (i : ℕ) < 2 → (crossingPoly K t' (Sum.inl i)).map ρ = 1 := by
    intro i hi
    fin_cases i
    · exact hmap _
    · exact hmap _
    · simp at hi
    · simp at hi
  set v := (crossingPoly K t (Sum.inl 2)).coeff b ^ c with hv
  have key := map_eq_zero_of_isNullHomotopic (f₀ := stepMap K false t t') hf.2.2 hnull ρ hrows
    hbot v fun i l hil => by
      by_cases hib : b < i
      · rw [coeff_eq_zero_of_natDegree_lt (p := cornerPoly a b K 2)
          ((natDegree_segmentPoly_le (cornerColour a b) K 2).trans_lt hib), zero_mul]
        exact zero_mem _
      by_cases hit : i ≤ (t.1 : ℕ)
      · rw [coeff_eq_zero_of_natDegree_lt (p := cornerPoly a b K 3)
          ((natDegree_segmentPoly_le (cornerColour a b) K 3).trans_lt
            (show a < l by omega)), mul_zero]
        exact zero_mem _
      rw [mul_comm ((cornerPoly a b K 2).coeff i)]
      refine Ideal.mul_mem_mul ?_ ?_
      · rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_boundaryInclusion_cornerPoly, hmap]
        exact coeff_eq_zero_of_natDegree_lt (hRd.trans_lt (show c + 1 < l by omega))
      · obtain ⟨q, hq, e₀, -, e₂, -⟩ := killed_equations (K := K) t
        refine mem_colon_of_mul_eq_zero hq (killBottom_coeff t (by decide) (by decide) _ _) ?_
        rw [map_boundaryInclusion_cornerPoly, map_pow, ← coeff_map, mul_comm]
        have hdeg : ((crossingPoly K t (Sum.inl 2)).map q *
            (crossingPoly K t (Sum.inr 3)).map q).natDegree ≤ t.1 := by
          rw [e₂, e₀]
          exact natDegree_map_le.trans (natDegree_crossingPoly_le t _)
        rw [topPow_mul_coeff_eq (P := (crossingPoly K t (Sum.inl 2)).map q)
          (Q := (crossingPoly K t (Sum.inr 3)).map q) (n := b) (c := c)
          (natDegree_map_le.trans (natDegree_crossingPoly_le t _))
          (natDegree_map_le.trans (natDegree_crossingPoly_le t _))
          (by rw [coeff_map, coeff_zero_crossingPoly, map_one])
          (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)) i,
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
  have hσ : (segmentHom (k := K) t (upImage K t t') v).map ρ = C (E.coeff b ^ c) := by
    rw [hv, map_pow, Polynomial.map_pow, map_pow]
    congr 1
    have h₁ := congrArg (coeff · b) (map_crossingPoly_up (k := K) h (Sum.inl 2))
    simp only [coeff_map] at h₁
    rw [show segmentHom (k := K) t (upImage K t t') ((crossingPoly K t (Sum.inl 2)).coeff b) =
      ((crossingPoly K t' (Sum.inl 2)).map C).coeff b from h₁, coeff_map, map_C, ← coeff_map, hmap]
    rfl
  have hW : (segmentRoots K t' (Sum.inr 0)).map ρ = X ^ ((t.1 : ℕ) + 1) := by
    refine (map_segmentRoots ρ (hmap _)).trans ?_
    show rootPoly (1 : A[X]).coeff (t'.1 : ℕ) = _
    rw [rootPoly_one, h]
  have hM : (segmentRoots K t' (Sum.inl 2)).map ρ = rootPoly E.coeff b := by
    rw [map_segmentRoots ρ (hmap _)]
    rfl
  have := key
  rw [stepMap, if_neg Bool.false_ne_true, upMap, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, LinearMap.mulRight_apply,
    map_topCoeff ρ (monic_segmentRoots t' _), Polynomial.map_mul, hW, hσ, hM, topCoeff_C_mul,
    topCoeff_X_pow, coeff_rootPoly _ (show (t.1 : ℕ) ≤ b by omega), mul_left_comm] at this
  refine hne c (b - t.1) (Nat.sub_le _ _) (by rw [if_neg (by omega)]) ?_
  exact ((isUnit_neg_one (α := A)).pow _).mul_right_eq_zero.1 this

/-- **A step between colours at most `N` is not null-homotopic.** -/
theorem not_isNullHomotopic_stepMorphism {positive : Bool} {t t' : CrossingState a b}
    (h : CrossingStep positive t t') (hN : a + t.1 ≤ N) (hN' : a + t'.1 ≤ N)
    {f : (crossingWeb a b t).Space K →ₗ[K] (crossingWeb a b t').Space K}
    (hf : IsStepMorphism N positive t t' f) : ¬ MarkedWeb.IsNullHomotopic N f 1 := by
  cases positive
  · exact not_isNullHomotopic_up h hN' hf
  · exact not_isNullHomotopic_down h hN hf

end FoamCat
