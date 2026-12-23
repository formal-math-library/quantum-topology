import Canon.GukovManolescu.Zhat
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# The Laplace transform as a sum

The Laplace transform `L^{(b)}_{p/r}` sends the monomial `x^u q^v` to `q^{v - r u² / p}` if
`r u - b` is a multiple of `p`, and to zero otherwise. For a series with infinitely many terms this
makes sense if the images of its monomials can be summed, that is, if their exponents tend to
infinity.

## Main results

* `GukovManolescu.isLaplaceDefined_iff_tendsto`: the transform is defined if and only if the
  exponents tend to infinity.
* `GukovManolescu.IsLaplaceDefined.exists_summableFamily`: then it is the sum of the images.
* `GukovManolescu.isLaplaceDefined_iff_exists_summableFamily`: if the exponents have bounded
  denominators, the transform is defined exactly where the images can be summed.
-/

open Filter HahnSeries Set

namespace GukovManolescu

variable {p : ℤ} {r : ℕ} {b : ℚ} {G : ℚ → HahnSeries ℚ ℚ}

/-- The Laplace transform of a series is defined if and only if the exponents of the images of its
monomials tend to infinity. -/
theorem isLaplaceDefined_iff_tendsto :
    IsLaplaceDefined p r b G ↔ Tendsto
      (fun uv : {uv : ℚ × ℚ // (∃ i : ℤ, r * uv.1 - b = p * i) ∧ (G uv.1).coeff uv.2 ≠ 0} =>
        uv.1.2 - r * uv.1.1 ^ 2 / p) cofinite atTop := by
  rw [tendsto_atTop]
  refine forall_congr' fun N => ?_
  rw [eventually_cofinite, ← finite_image_iff Subtype.val_injective.injOn]
  refine iff_of_eq (congrArg Set.Finite (ext fun uv => ?_))
  constructor
  · rintro ⟨hi, h0, hN⟩
    exact ⟨⟨uv, hi, h0⟩, not_le.2 hN, rfl⟩
  · rintro ⟨uv, hN, rfl⟩
    exact ⟨uv.2.1, uv.2.2, not_le.1 hN⟩

open Classical in
/-- **The Laplace transform is a sum**: where it is defined, the images of the monomials of the
series can be summed, and the sum has the coefficients `laplaceCoeff`. -/
theorem IsLaplaceDefined.exists_summableFamily (h : IsLaplaceDefined p r b G) :
    ∃ s : SummableFamily ℚ ℚ (ℚ × ℚ),
      (∀ u v, s (u, v) = if ∃ i : ℤ, r * u - b = p * i then
        single (v - r * u ^ 2 / p) ((G u).coeff v) else 0) ∧
      s.hsum.coeff = laplaceCoeff p r b G := by
  let f (a : ℚ × ℚ) : HahnSeries ℚ ℚ := if ∃ i : ℤ, r * a.1 - b = p * i then
    single (a.2 - r * a.1 ^ 2 / p) ((G a.1).coeff a.2) else 0
  have hf (a : ℚ × ℚ) (e : ℚ) (he : (f a).coeff e ≠ 0) :
      (∃ i : ℤ, r * a.1 - b = p * i) ∧ (G a.1).coeff a.2 ≠ 0 ∧ a.2 - r * a.1 ^ 2 / p = e := by
    by_cases hi : ∃ i : ℤ, r * a.1 - b = p * i
    · simp only [f, if_pos hi, coeff_single] at he
      split_ifs at he with h1
      exacts [⟨hi, he, h1.symm⟩, absurd rfl he]
    · simp [f, if_neg hi] at he
  have hfin (N : ℚ) : {a : ℚ × ℚ | ∃ e < N, (f a).coeff e ≠ 0}.Finite :=
    (h N).subset fun a ⟨e, heN, he⟩ =>
      let ⟨hi, h0, h1⟩ := hf a e he
      ⟨hi, h0, h1.trans_lt heN⟩
  refine ⟨⟨f, ?_, fun e => (hfin (e + 1)).subset fun a ha => ⟨e, by linarith, ha⟩⟩,
    fun u v => rfl, funext fun e => ?_⟩
  · refine isPWO_iff_isWF.2 (isWF_iff_no_descending_seq.2 fun g hg hmem => ?_)
    refine infinite_range_of_injective hg.injective
      (((hfin (g 0 + 1)).image fun a : ℚ × ℚ => a.2 - r * a.1 ^ 2 / p).subset ?_)
    rintro _ ⟨n, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hmem n)
    exact ⟨a, ⟨g n, by linarith [hg.antitone n.zero_le], ha⟩, (hf a _ ha).2.2⟩
  · have hg : Function.Injective fun u : ℚ => (u, e + r * u ^ 2 / p) := fun _ _ h1 =>
      congrArg Prod.fst h1
    have hr (a : ℚ × ℚ) (ha : (f a).coeff e ≠ 0) : a ∈ range fun u : ℚ => (u, e + r * u ^ 2 / p) :=
      ⟨a.1, Prod.ext rfl (by simp [← (hf a e ha).2.2])⟩
    refine SummableFamily.coeff_hsum.trans ?_
    change ∑ᶠ a, (f a).coeff e = _
    rw [laplaceCoeff, ← finsum_mem_univ,
      finsum_mem_inter_support_eq' _ _ _ fun a ha => iff_of_true (mem_univ a) (hr a ha),
      finsum_mem_range hg]
    refine finsum_congr fun u => ?_
    show (f (u, _)).coeff e = _
    simp only [f]
    split_ifs <;> simp

open Classical in
/-- **The Laplace transform is defined exactly where it makes sense**: let the exponents of a series
`∑ G_u(q) x^u` have bounded denominators. Then its transform is defined if and only if the images of
its monomials can be summed to a series in `q`. -/
theorem isLaplaceDefined_iff_exists_summableFamily {d : ℕ} (hd : d ≠ 0)
    (hG : ∀ u v, (G u).coeff v ≠ 0 → (∃ i : ℤ, d * u = i) ∧ ∃ j : ℤ, d * v = j) :
    IsLaplaceDefined p r b G ↔ ∃ s : SummableFamily ℚ ℚ (ℚ × ℚ), ∀ u v, s (u, v) =
      if ∃ i : ℤ, r * u - b = p * i then single (v - r * u ^ 2 / p) ((G u).coeff v) else 0 := by
  refine ⟨fun h => h.exists_summableFamily.imp fun s hs => hs.1, fun ⟨s, hs⟩ N => ?_⟩
  -- the exponents of the images have bounded denominators too
  obtain ⟨D, hD, hDe⟩ : ∃ D : ℚ, 0 < D ∧ ∀ u v, (G u).coeff v ≠ 0 →
      ∃ i : ℤ, (i : ℚ) = D * (v - r * u ^ 2 / p) := by
    rcases eq_or_ne p 0 with rfl | hp
    · refine ⟨d, by positivity, fun u v h => ?_⟩
      obtain ⟨-, j, hj⟩ := hG u v h
      exact ⟨j, by simp [hj]⟩
    · refine ⟨(d * p) ^ 2, by positivity, fun u v h => ?_⟩
      obtain ⟨⟨i, hi⟩, j, hj⟩ := hG u v h
      refine ⟨d * p ^ 2 * j - r * p * i ^ 2, ?_⟩
      push_cast
      rw [← hi, ← hj]
      field_simp
  have hmem (uv : ℚ × ℚ) (hi : ∃ i : ℤ, (r : ℚ) * uv.1 - b = p * i)
      (h0 : (G uv.1).coeff uv.2 ≠ 0) : (s uv).coeff (uv.2 - r * uv.1 ^ 2 / p) ≠ 0 := by
    rw [hs uv.1 uv.2, if_pos hi, coeff_single_same]
    exact h0
  obtain ⟨m, hm⟩ : BddBelow (⋃ a, (s a).support) := by
    rcases (⋃ a, (s a).support).eq_empty_or_nonempty with h | h
    · exact h ▸ bddBelow_empty
    · exact ⟨_, fun e he => s.isPWO_iUnion_support.isWF.min_le h he⟩
  refine ((finite_Icc ⌊D * m⌋ ⌈D * N⌉).biUnion fun i _ => s.finite_co_support (i / D)).subset
    fun uv ⟨hi, h0, hN⟩ => ?_
  obtain ⟨i, h⟩ := hDe uv.1 uv.2 h0
  have hm := hm (mem_iUnion.2 ⟨uv, hmem uv hi h0⟩)
  refine mem_biUnion (x := i) ⟨?_, ?_⟩ ?_
  · exact Int.floor_le_iff.2 (by nlinarith)
  · exact Int.le_ceil_iff.2 (by nlinarith)
  · rw [h, mul_div_cancel_left₀ _ hD.ne']
    exact hmem uv hi h0

end GukovManolescu
