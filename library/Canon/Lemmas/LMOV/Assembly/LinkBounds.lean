/-
The bounds at the roots of unity from those on cumulants of labelled finite sets.
-/
import Canon.Lemmas.LMOV.Assembly.Regularity

/-!
# The root bounds of a family from labelled sets of parts

The cumulant of the parts of a monomial does not depend on how the parts are listed: for any
finite set labelled by parts it is the cumulant of the moments of that set.  So the bounds at the
roots of unity follow from those for the classes `0, …, l - 1` with any components and sizes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.cumulant_moments_eq_partsCumulant`: independence of the listing.
* `LMOV.Assembly.hasRootBounds_of_labelled`: the bounds from those for labelled sets.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly Finset Cumulant

variable {k : ℕ} {ι : Type*}

/-- The part on the component `comp c` of size `b c`. -/
def partOf (comp : ι → Fin k) (b : ι → ℕ) (c : ι) : Fin k × ℕ :=
  (comp c, b c - 1)

/-- The moments of a set labelled by parts. -/
def labelledMoment (W : (Fin k → YoungDiagram) → AQField) (f : ι → Fin k × ℕ) (S : Finset ι) :
    AQField :=
  symmetryFactor partSize (exponentOf f S) * partitionFunction W (exponentOf f S)

/-- **The cumulant of a labelled set is that of the parts of its monomial.** -/
theorem cumulant_moments_eq_partsCumulant [DecidableEq ι]
    {W : (Fin k → YoungDiagram) → AQField} (hW : W (fun _ => ⊥) = 1) (f : ι → Fin k × ℕ)
    {S : Finset ι} (hS : S.Nonempty) :
    cumulant (labelledMoment W f) S = partsCumulant W (exponentOf f S) := by
  obtain ⟨G, hG, hGW⟩ := QuiverSeries.exists_exp_subst_eq
    (show MvPowerSeries.constantCoeff (partitionFunction W) = 1 by
      rw [constantCoeff_partitionFunction, hW])
  have hne : exponentOf f S ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := hS
    rw [← insert_erase hc, exponentOf_insert f (notMem_erase c S)] at h
    simpa using DFunLike.congr_fun h (f c)
  have h1 := cumulant_symmetryFactor_mul_coeff_exp (partSize (k := k)) f hG hS
  have h2 := cumulant_symmetryFactor_mul_coeff_exp (partSize (k := k)) Sigma.fst hG
    (parts_nonempty hne)
  rw [hGW, exponentOf_fst_parts] at h2
  rw [hGW] at h1
  exact h1.trans h2.symm

/-- The factor of the monomial of a labelled set. -/
theorem partsFactor_exponentOf (f : ι → Fin k × ℕ) (S : Finset ι) :
    partsFactor (exponentOf f S) = ∏ c ∈ S,
      ((((AQField.q ^ ((f c).2 + 1))⁻¹ : AQFieldˣ) : AQField) -
        (AQField.q : AQField) ^ ((f c).2 + 1)) := by
  classical
  rw [partsFactor, exponentOf,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  exact prod_congr rfl fun c _ => by simp

/-- The number of parts of the monomial of a labelled set. -/
theorem card_parts_exponentOf (f : ι → Fin k × ℕ) (S : Finset ι) :
    (parts (exponentOf f S)).card = S.card := by
  classical
  rw [card_parts_eq_sum, exponentOf,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp

/-- A common divisor of the sizes of a labelled set. -/
theorem dvd_partsGcd_exponentOf_iff (f : ι → Fin k × ℕ) (S : Finset ι) (o : ℕ) :
    o ∣ partsGcd (exponentOf f S) ↔ ∀ c ∈ S, o ∣ (f c).2 + 1 := by
  classical
  rw [partsGcd, Finset.dvd_gcd_iff]
  refine ⟨fun h c hc => h _ ?_, fun h p hp => ?_⟩
  · rw [Finsupp.mem_support_iff, exponentOf, Finsupp.finsetSum_apply]
    intro h0
    simpa using (sum_eq_zero_iff.1 h0) c hc
  · rw [Finsupp.mem_support_iff, exponentOf, Finsupp.finsetSum_apply] at hp
    obtain ⟨c, hc, hcp⟩ := exists_ne_zero_of_sum_ne_zero hp
    obtain rfl : f c = p := by_contra fun h => hcp (Finsupp.single_eq_of_ne (Ne.symm h))
    exact h c hc

/-- Dividing the parts of a labelled set. -/
theorem divideParts_exponentOf (f : ι → Fin k × ℕ) (S : Finset ι) (o : ℕ) :
    divideParts o (exponentOf f S) =
      exponentOf (fun c => ((f c).1, ((f c).2 + 1) / o - 1)) S := by
  simp only [divideParts, exponentOf, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- Every monomial is that of the classes `0, …, l - 1` with components and sizes. -/
theorem exists_comp_eq (hk : 0 < k) (n : Fin k × ℕ →₀ ℕ) :
    ∃ (l : ℕ) (comp : ℕ → Fin k) (b : ℕ → ℕ),
      (∀ c, 0 < b c) ∧ exponentOf (partOf comp b) (range l) = n := by
  classical
  set L := (parts n).toList.map Sigma.fst with hL
  refine ⟨L.length, fun c => (L.getD c (⟨0, hk⟩, 0)).1, fun c => (L.getD c (⟨0, hk⟩, 0)).2 + 1,
    fun c => Nat.succ_pos _, ?_⟩
  conv_rhs => rw [← exponentOf_fst_parts n, exponentOf, ← sum_map_toList,
    show (parts n).toList.map (fun x => Finsupp.single x.1 1) =
      L.map (fun p => Finsupp.single p (1 : ℕ)) by rw [hL, List.map_map]; rfl]
  rw [exponentOf, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < L.length := by simpa using h2
  simp [partOf]

variable {W : (Fin k → YoungDiagram) → AQField}

/-- A quotient that stays regular under `q ↦ q ^ d` has a numerator that vanishes with its
denominator. -/
theorem adams_numerator {N N' d : ℕ} [NeZero N] [NeZero N'] (hd : 0 < d) (hN' : N' = N / N.gcd d)
    {x : AQField} {j : ℕ} {q r : MvPolynomial (Fin 2) ℚ} (hj : j ≠ 0)
    (hr : x * algebraMap _ AQField (rootPoly N' ^ j * q) = algebraMap _ AQField r)
    (hx : AQField.adams d x ∈ rootRing N) : rootPoly N' ∣ r := by
  obtain ⟨u, v, hv, huv⟩ := (mem_rootRing_iff N).1 hx
  have hroot := expand_rootPoly_dvd_iff (N := N) hd hN'
  have hdvd : rootPoly N ∣ MvPolynomial.expand d r * v := by
    refine Dvd.dvd.trans ((hroot _).2 (Dvd.dvd.mul_right (dvd_pow_self _ hj) q))
      ⟨u, algebraMap_AQField_injective ?_⟩
    rw [map_mul, map_mul, ← adams_algebraMap hd, ← hr, map_mul, ← huv, ← adams_algebraMap hd]
    ring
  exact (hroot r).1 ((prime_rootPoly (NeZero.pos N)).dvd_or_dvd hdvd |>.resolve_right hv)

/-- The converse of `adams_mem_rootRing`. -/
theorem mem_rootRing_of_adams_mem {N N' d : ℕ} [NeZero N] [NeZero N'] (hd : 0 < d)
    (hN' : N' = N / N.gcd d) {x : AQField} (hx : AQField.adams d x ∈ rootRing N) :
    x ∈ rootRing N' := by
  obtain ⟨⟨p, b⟩, hpb⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) x
  obtain ⟨m, q, hq, hqb⟩ := WfDvdMonoid.max_power_factor (nonZeroDivisors.coe_ne_zero b)
    (prime_rootPoly (NeZero.pos N')).irreducible
  rw [hqb] at hpb
  suffices ∀ (j : ℕ) (r : MvPolynomial (Fin 2) ℚ),
      x * algebraMap _ AQField (rootPoly N' ^ j * q) = algebraMap _ AQField r → x ∈ rootRing N' from
    this m p hpb
  intro j
  induction j with
  | zero => exact fun r hr => (mem_rootRing_iff N').2 ⟨r, q, hq, by simpa using hr⟩
  | succ j ih =>
    intro r hr
    obtain ⟨r', rfl⟩ := adams_numerator hd hN' j.succ_ne_zero hr hx
    refine ih r' (mul_left_cancel₀ ((map_ne_zero_iff _ algebraMap_AQField_injective).2
      (prime_rootPoly (NeZero.pos N')).ne_zero) ?_)
    rw [← map_mul, ← hr, pow_succ', map_mul, map_mul, map_mul]
    ring

/-- **The root bounds from those for labelled classes.**  Here the classes are `0, …, l - 1`,
with components and positive sizes; dividing the sizes by a common divisor keeps the
components.  Only the roots with `q²` of order at least two are needed: the pole at `q = ±1`
comes from those with `q²` of order two and three, the sizes multiplied by the order. -/
theorem hasRootBounds_of_labelled (hk : 0 < k) (hW : W (fun _ => ⊥) = 1)
    (h : ∀ (l : ℕ), 0 < l → ∀ (comp : ℕ → Fin k) (b : ℕ → ℕ), (∀ c, 0 < b c) →
      ∀ (N : ℕ) [NeZero N],
        let φ : (ℕ → ℕ) → AQField := fun b => ∏ c ∈ range l,
          ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b c)
        let κ : (ℕ → ℕ) → AQField := fun b =>
          cumulant (labelledMoment W (partOf comp b)) (range l)
        let o := N / N.gcd 2
        (¬N ∣ 2 → ¬(∀ c ∈ range l, o ∣ b c) → κ b / φ b ∈ rootRing N) ∧
        (¬N ∣ 2 → (∀ c ∈ range l, o ∣ b c) →
          κ b / φ b - (o : AQField) ^ (l - 1) *
            AQField.adams o (κ (fun c => b c / o) / φ (fun c => b c / o)) ∈ rootRing N) ∧
        (¬N ∣ 2 → (∀ c ∈ range l, o ∣ b c) →
          AQField.adams o genusVariable ^ 2 * (κ b / φ b) ∈ rootRing N)) :
    HasRootBounds W := by
  classical
  have hb : ∀ {l : ℕ} (comp : ℕ → Fin k) {b : ℕ → ℕ}, (∀ c ∈ range l, 0 < b c) → 0 < l →
      cumulant (labelledMoment W (partOf comp b)) (range l) /
        (∏ c ∈ range l,
          ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b c)) =
      partsCumulant W (exponentOf (partOf comp b) (range l)) /
        partsFactor (exponentOf (partOf comp b) (range l)) := fun {l} comp {b} hb hl => by
    rw [cumulant_moments_eq_partsCumulant hW _ (nonempty_range_iff.2 hl.ne'),
      partsFactor_exponentOf]
    congr 1
    exact prod_congr rfl fun c hc => by simp [partOf, Nat.sub_add_cancel (hb c hc)]
  have key : ∀ n : Fin k × ℕ →₀ ℕ, n ≠ 0 → ∃ (l : ℕ) (comp : ℕ → Fin k) (b : ℕ → ℕ),
      0 < l ∧ (∀ c, 0 < b c) ∧ exponentOf (partOf comp b) (range l) = n ∧
        ∀ o, o ∣ partsGcd n ↔ ∀ c ∈ range l, o ∣ b c := fun n hn => by
    obtain ⟨l, comp, b, hpos, rfl⟩ := exists_comp_eq hk n
    refine ⟨l, comp, b, Nat.pos_of_ne_zero fun h0 => hn (by rw [h0, range_zero, exponentOf_empty]),
      hpos, rfl, fun o => ?_⟩
    simp only [dvd_partsGcd_exponentOf_iff, partOf, Nat.sub_add_cancel (hpos _)]
  refine ⟨fun n hn N _ h2 hdvd => ?_, fun n hn N _ h2 hdvd => ?_, fun n hn N _ h2 => ?_⟩
  · obtain ⟨l, comp, b, hl, hpos, rfl, hiff⟩ := key n hn
    have := (h l hl comp b hpos N).1 h2 fun hd => hdvd ((hiff _).2 hd)
    rwa [hb comp (fun c _ => hpos c) hl] at this
  · obtain ⟨l, comp, b, hl, hpos, rfl, hiff⟩ := key n hn
    have hd := (hiff _).1 hdvd
    have hpos' : ∀ c ∈ range l, 0 < b c / (N / N.gcd 2) := fun c hc =>
      Nat.div_pos (Nat.le_of_dvd (hpos c) (hd c hc)) (Nat.pos_of_dvd_of_pos (hd c hc) (hpos c))
    have := (h l hl comp b hpos N).2.1 h2 hd
    rw [hb comp (fun c _ => hpos c) hl, hb comp hpos' hl] at this
    rw [card_parts_exponentOf, card_range, divideParts_exponentOf]
    unfold partOf at this ⊢
    simpa only [Nat.sub_add_cancel (hpos _)] using this
  · obtain ⟨l, comp, b, hl, hpos, rfl, -⟩ := key n hn
    rw [← hb comp (fun c _ => hpos c) hl]
    obtain ⟨M, o, hM, hMo, hMN, ho⟩ : ∃ M o : ℕ, ¬M ∣ 2 ∧ M / M.gcd 2 = o ∧ N = M / M.gcd o ∧
        2 ≤ o := by
      have : N = 1 ∨ N = 2 := by
        have := Nat.le_of_dvd two_pos h2
        have := NeZero.pos N
        omega
      rcases this with rfl | rfl
      · exact ⟨3, 3, by decide, by decide, by decide, by decide⟩
      · exact ⟨4, 2, by decide, by decide, by decide, by decide⟩
    have : NeZero M := ⟨fun h0 => hM (by subst h0; simp at hMo; omega)⟩
    have ho0 : 0 < o := by omega
    have hall : ∀ c ∈ range l, o ∣ b c * o := fun c _ => dvd_mul_left o (b c)
    obtain ⟨-, h3, h4⟩ := h l hl comp (fun c => b c * o) (fun c => Nat.mul_pos (hpos c) ho0) M
    replace h3 := h3 hM (hMo ▸ hall)
    replace h4 := h4 hM (hMo ▸ hall)
    rw [hMo] at h3 h4
    simp only [Nat.mul_div_cancel _ ho0] at h3
    set X := fun b : ℕ → ℕ => cumulant (labelledMoment W (partOf comp b)) (range l) /
      ∏ c ∈ range l,
        ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b c)
    change genusVariable ^ 2 * X b ∈ rootRing N
    refine mem_rootRing_of_adams_mem (N := M) ho0 hMN ?_
    have hz := adams_mem_rootRing (N := M) ho0 hMN (genusVariable_mem_rootRing N)
    have hm := mul_mem ((rootRing M).algebraMap_mem ((o : ℚ) ^ (l - 1))⁻¹)
      (sub_mem h4 (mul_mem (pow_mem hz 2) h3))
    convert hm using 1
    change _ = algebraMap ℚ AQField _ * (AQField.adams o genusVariable ^ 2 * X _ -
      AQField.adams o genusVariable ^ 2 *
        (X _ - (o : AQField) ^ (l - 1) * AQField.adams o (X b)))
    have ho' : (o : AQField) ≠ 0 := Nat.cast_ne_zero.2 ho0.ne'
    rw [map_mul, map_pow, map_inv₀, map_pow, map_natCast]
    field_simp
    ring

end LMOV.Assembly
