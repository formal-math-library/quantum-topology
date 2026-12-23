/-
The classes below a level of Υ as staircase cycles of CF⁻.
-/
import Canon.Lemmas.Homology.StaircaseCycle
import Canon.Lemmas.KnotFloer.Upsilon.Infinity

/-!
# Classes below a level as staircase cycles

A class of grading zero of `CFK^∞` below the level `s` of `t` is `U ^ (-N)` times a cycle of `CF⁻`
of grading `-2 N` that no power of `U` bounds, and that is the total `∑ U ^ j y j` of a staircase
cycle with `y j` in the Alexander level `σ j`, for a staircase `σ` under the line
`(t / 2) r - j ≤ s - N`.  So the classes are seen through single Alexander levels of `CF⁻`.

## Main results

* `KnotFloer.IsUpsilon.infTerms_mem_range_iff`: the boundaries of `CFK^∞`.
* `KnotFloer.IsUpsilon.exists_isStaircaseCycle_of_hasClassBelow`: the staircase cycle of a class.
* `KnotFloer.IsUpsilon.hasClassBelow_of_isStaircaseCycle`: the class of a staircase cycle.
-/

open HeegaardFloer MvPolynomial Homology

namespace KnotFloer.IsUpsilon

variable {G : Type*}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {M : G → ℤ} {A : G → Fin 1 → ℚ}

/-- The coefficient of a multiple by a power of `U`. -/
theorem coeff_pow_smul (j : ℕ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) (x : G)
    (k : Fin 1 →₀ ℕ) :
    coeff k (((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j • c) x) =
      if j ≤ k 0 then coeff (Finsupp.single 0 (k 0 - j)) (c x) else 0 := by
  rw [Finsupp.smul_apply, smul_eq_mul, X_pow_eq_monomial, coeff_monomial_mul']
  simp only [Finsupp.le_def, Fin.forall_fin_one, Finsupp.single_eq_same, one_mul]
  refine if_congr Iff.rfl (congrArg (fun m => coeff m (c x)) (Finsupp.ext fun i => ?_)) rfl
  rw [Subsingleton.elim i 0, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]

/-- Removing one power of `U`. -/
theorem single_add_sub_one (k : Fin 1 →₀ ℕ) :
    Finsupp.single (0 : Fin 1) ((Finsupp.single (0 : Fin 1) 1 + k : Fin 1 →₀ ℕ) 0 - 1) = k :=
  Finsupp.ext fun i => by simp [Subsingleton.elim i 0]

/-- A multiple by a power of `U` lowers every power of `U^{-1}`. -/
theorem infTerms_pow_smul (i : ℤ) (j : ℕ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infTerms i ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j • c) = infTerms (i - j) c := by
  rw [X_pow_eq_monomial, infTerms_monomial_smul, one_smul, Finsupp.single_eq_same]

/-- `U^{-i}` times a chain bounds in `CFK^∞` exactly if a power of `U` times it bounds. -/
theorem infTerms_mem_range_iff (i : ℤ) (z : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infTerms i z ∈ LinearMap.range (IsUpsilon.infDifferential δ) ↔
      ∃ j : ℕ, (X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j • z ∈ LinearMap.range δ := by
  rw [infDifferential_eq_infMap]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨B, hB⟩ := (b.support.image Prod.snd).bddAbove
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (le_max_left i B))
    obtain ⟨b', rfl⟩ := exists_infTerms_eq (max i B) b fun e he =>
      (hB (Finset.mem_image_of_mem _ he)).trans (le_max_right _ _)
    refine ⟨j, b', infTerms_injective (max i B) ?_⟩
    rw [← infMap_infTerms, hb, infTerms_pow_smul, ← hj, sub_sub_cancel]
  · rintro ⟨j, b, hb⟩
    exact ⟨infTerms (i + j) b, by rw [infMap_infTerms, hb, infTerms_pow_smul, add_sub_cancel_right]⟩

/-- The chains of a staircase of levels. -/
theorem coeff_bound_of_mem_alexanderLevel {σ : ℚ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (h : c ∈ alexanderLevel id A fun _ => σ) {x : G} {k : Fin 1 →₀ ℕ} (hk : coeff k (c x) ≠ 0) :
    A x 0 - (k 0 : ℚ) ≤ σ :=
  mem_alexanderLevel_iff.1 h x k hk

/-- **The staircase cycle of a class.**  The square of `δ` only has to vanish at the generators
that occur in cycles. -/
theorem exists_isStaircaseCycle_of_hasClassBelow
    (hA : ∀ s, ∀ c ∈ alexanderLevel id A s, δ c ∈ alexanderLevel id A s)
    (hdd : ∀ c, δ c = 0 → ∀ x, c x ≠ 0 → δ (δ (Finsupp.single x 1)) = 0)
    {t s : ℝ} (h : IsUpsilon.HasClassBelow δ M A t s) :
    ∃ N : ℤ, ∀ σ : ℕ → ℚ, (∀ j, σ j + 1 ≤ σ (j + 1)) →
      (∀ x (j : ℕ), M x - 2 * (j : ℤ) = -2 * N → t / 2 * (A x 0 : ℝ) - j ≤ s - N →
        A x 0 ≤ σ j) →
      ∃ n y z, IsStaircaseCycle δ (X 0 : MvPolynomial (Fin 1) (ZMod 2))
          (fun j => alexanderLevel id A fun _ => σ j)
          (fun j => alexanderLevel id A fun _ => σ j + 1) n y z ∧
        staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y ∈ maslovPiece M (-2 * N) ∧
        ∀ j : ℕ, (X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j •
          staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y ∉
          LinearMap.range δ := by
  classical
  obtain ⟨c, hc, hcd, hcr⟩ := h
  obtain ⟨N, hN⟩ := (c.support.image Prod.snd).bddAbove
  obtain ⟨c', rfl⟩ := exists_infTerms_eq N c fun e he => hN (Finset.mem_image_of_mem _ he)
  refine ⟨N, fun σ hσ hP => ?_⟩
  have hmon : ∀ x k, coeff k (c' x) ≠ 0 → M x - 2 * (k 0 : ℤ) = -2 * N ∧
      t / 2 * (A x 0 : ℝ) - (k 0 : ℕ) ≤ s - N := fun x k hk => by
    obtain ⟨h1, h2⟩ := hc (Finsupp.mem_support_iff.2 ((infTerms_apply_sub N c' x k).trans_ne hk))
    refine And.intro ?_ ?_
    · simp only [IsUpsilon.degree] at h1
      omega
    · simp only [IsUpsilon.level, Int.cast_sub, Int.cast_natCast] at h2
      linarith
  -- the layers by the power of `U`
  let y : ℕ → G →₀ MvPolynomial (Fin 1) (ZMod 2) := fun j =>
    c'.mapRange (fun p => C (coeff (Finsupp.single 0 j) p)) (by simp)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x k, coeff k (c' x) ≠ 0 → k 0 < n := by
    obtain ⟨B, hB⟩ := (c'.support.biUnion fun x => (c' x).support.image fun k => k 0).bddAbove
    refine ⟨B + 1, fun x k hk => Nat.lt_succ_of_le (hB (Finset.mem_biUnion.2 ⟨x,
      Finsupp.mem_support_iff.2 fun h => hk (by simp [h]), Finset.mem_image.2
        ⟨k, mem_support_iff.2 hk, rfl⟩⟩))⟩
  have hyn : ∀ j, n ≤ j → y j = 0 := fun j hj => Finsupp.ext fun x => by
    by_contra hne
    have h1 : coeff (Finsupp.single 0 j) (c' x) ≠ 0 := fun h0 => hne (by simp [y, h0])
    simpa using (hn x _ h1).trans_le hj
  have htot : staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y = c' := by
    refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun k => ?_
    have e : ∀ j, coeff k (((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j • y j) x) =
        if k 0 = j then coeff k (c' x) else 0 := fun j => by
      rw [coeff_pow_smul]
      simp only [y, Finsupp.mapRange_apply, coeff_C, eq_comm (a := (0 : Fin 1 →₀ ℕ)),
        Finsupp.single_eq_zero]
      by_cases hkj : k 0 = j
      · subst hkj
        simp only [le_refl, if_true, tsub_self]
        exact congrArg (fun m => coeff m (c' x)) (Finsupp.ext fun i => by
          rw [Subsingleton.elim i 0, Finsupp.single_eq_same])
      · rw [if_neg hkj]
        split_ifs <;> first | rfl | omega
    rw [staircaseTotal, Finsupp.finsetSum_apply, coeff_sum, Finset.sum_congr rfl fun j _ => e j,
      Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs with hk
    · rfl
    · by_contra hne
      exact hk (hn x k (Ne.symm hne))
  have hymem : ∀ j, y j ∈ alexanderLevel id A fun _ => σ j := fun j =>
    mem_alexanderLevel_iff.2 fun x k hk => by
      simp only [y, Finsupp.mapRange_apply, coeff_C] at hk
      split_ifs at hk with hk0
      · subst hk0
        have h1 := hmon x _ hk
        rw [Finsupp.single_eq_same] at h1
        simpa using hP x j h1.1 h1.2
      · exact absurd rfl hk
  have hcd' : δ c' = 0 := infTerms_injective N (by
    rw [map_zero, ← infMap_infTerms, ← infDifferential_eq_infMap, hcd])
  have hydd : ∀ j, δ (δ (y j)) = 0 := fun j => by
    rw [← Finsupp.sum_single (y j), map_finsuppSum, map_finsuppSum]
    refine Finset.sum_eq_zero fun x hx => ?_
    change δ (δ (Finsupp.single x (y j x))) = 0
    rw [← Finsupp.smul_single_one, map_smul, map_smul,
      hdd c' hcd' x fun h0 => Finsupp.mem_support_iff.1 hx (by simp [y, h0]), smul_zero]
  obtain ⟨z, hz⟩ := exists_isStaircaseCycle
    (L := fun j => alexanderLevel id A fun _ => σ j)
    (L' := fun j => alexanderLevel id A fun _ => σ j + 1) (d := δ)
    (u := (X 0 : MvPolynomial (Fin 1) (ZMod 2)))
    (fun a ha => Finsupp.ext fun x => MvPolynomial.ext _ _ fun k => by
      have h1 := coeff_pow_smul 1 a x (Finsupp.single 0 1 + k)
      rw [pow_one, ha, single_add_sub_one] at h1
      simpa using h1.symm)
    (fun j a ha => mem_alexanderLevel_iff.2 fun x k hk => by
      have h1 := coeff_bound_of_mem_alexanderLevel ha
        (k := Finsupp.single 0 1 + k) (x := x) (by
          rw [← pow_one (X 0 : MvPolynomial (Fin 1) (ZMod 2)), coeff_pow_smul,
            if_pos (by simp), single_add_sub_one]
          exact hk)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      push_cast at h1
      linarith)
    (fun j a ha => mem_alexanderLevel_iff.2 fun x k hk =>
      (coeff_bound_of_mem_alexanderLevel ha hk).trans (hσ j))
    (fun j => hA _) hydd hymem hyn (by rw [htot, hcd'])
  refine ⟨n, y, z, hz, ?_, fun j hj => ?_⟩
  · rw [htot]
    exact mem_maslovPiece_iff.2 fun x k hk => (hmon x k hk).1
  · rw [htot] at hj
    exact hcr ((infTerms_mem_range_iff N c').2 ⟨j, hj⟩)

/-- **The class of a staircase cycle.** -/
theorem hasClassBelow_of_isStaircaseCycle {t s : ℝ} {N : ℤ} {σ : ℕ → ℚ}
    (hP : ∀ x (j m : ℕ), M x - 2 * (m : ℤ) = -2 * N + 2 * j → A x 0 - m ≤ σ j →
      t / 2 * (A x 0 : ℝ) - m - j ≤ s - N) {n : ℕ}
    {y z : ℕ → G →₀ MvPolynomial (Fin 1) (ZMod 2)} 
    {L' : ℕ → Submodule (MvPolynomial (Fin 1) (ZMod 2)) (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h : IsStaircaseCycle δ (X 0 : MvPolynomial (Fin 1) (ZMod 2))
          (fun j => alexanderLevel id A fun _ => σ j) L' n y z)
    (hy : ∀ j : ℕ, y j ∈ maslovPiece M (-2 * N + 2 * j))
    (hM : staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y ∈ maslovPiece M (-2 * N))
    (hne : ∀ j : ℕ, (X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j •
          staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y ∉
      LinearMap.range δ) :
    IsUpsilon.HasClassBelow δ M A t s := by
  refine ⟨infTerms N (staircaseTotal (X 0 : MvPolynomial (Fin 1) (ZMod 2)) n y), fun e he => ?_, ?_, fun hr => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_of_infTerms_apply_ne_zero (Finsupp.mem_support_iff.1 he)
    refine And.intro ?_ ?_
    · have := mem_maslovPiece_iff.1 hM _ _ hk'
      simp only [IsUpsilon.degree]
      omega
    · rw [staircaseTotal, Finsupp.finsetSum_apply, coeff_sum] at hk'
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk'
      rw [coeff_pow_smul] at hj
      split_ifs at hj with hjk
      · have h1 := coeff_bound_of_mem_alexanderLevel (h.mem j) hj
        rw [Finsupp.single_eq_same] at h1
        have h0 := mem_maslovPiece_iff.1 (hy j) _ _ hj
        rw [Finsupp.single_eq_same] at h0
        have h2 := hP e.1 j (k 0 - j) h0 h1
        simp only [IsUpsilon.level, hk, Int.cast_sub, Int.cast_natCast]
        rw [Nat.cast_sub hjk] at h2
        linarith
      · exact absurd rfl hj
  · rw [infDifferential_eq_infMap, infMap_infTerms, h.differential_total, map_zero]
  · obtain ⟨j, hj⟩ := (infTerms_mem_range_iff N _).1 hr
    exact hne j hj

end KnotFloer.IsUpsilon
