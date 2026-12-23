/-
The class in the skein algebra of a closed curve on the torus.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Examples
import Canon.Lemmas.FurtherNotions.LoopClass.Class
import Canon.Lemmas.FurtherNotions.TorusBracket.Crossing

/-!
# The class of a closed curve on the torus

A generic closed curve of the class `v` of the torus is resolved at a double point into a simple
closed curve, of a class `a`, and a closed curve of the class `v - a`, and into one closed curve of
the class `v - 2 a`.  By the product of the elements `t_v` and induction on the number of double
points its class in the skein algebra is `t_v` up to a sign.

* `FurtherNotions.TorusBracket.mk_range`: the class of a closed curve and a bound for its double points.
-/

open Set Topology MarkedSurface FurtherNotions.LoopClass Skein.TorusProductToSum

namespace FurtherNotions.TorusBracket

variable {c : ℝ → Circle × Circle} {T : ℝ} {v : ℤ × ℤ}

/-- The image of a generic closed curve of the torus is a curve diagram. -/
theorem isCurveDiagram_range (h : IsGenericLoop c T) : IsCurveDiagram ∅ (range c) :=
  h.isCurveDiagram (fun u => Published3.hasPlaneCharts_torus (c u)) fun _ => notMem_empty _

/-- The class of a simple closed curve of the torus is `-2` or the class of a straight curve. -/
theorem mk_range_of_injective (h : IsGenericLoop c T) (hv : HasClass c T v)
    (hi : ∀ u u', c u = c u' → Congruent T u u') : SkeinAlgebra.mk ∅ (range c) =
      ((((v.1 + 1) * (v.2 + 1)).negOnePow : ℤˣ) : ℤ) • thr ℤ straight v ∧ Int.gcd v.1 v.2 ≤ 1 := by
  obtain ⟨γ, hγ, hr, hγv⟩ := exists_isEmbedding h.pos h.continuous h.periodic hv hi
  have hd := isCurveDiagram_range h
  rw [← hr] at hd ⊢
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨B, hB, -⟩ := exists_isDisk hγ (hγv.trans (by ext i; fin_cases i <;> rfl))
    rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hd (isCurveDiagram_empty _)
      ⟨B, _, hB, (empty_union _).symm, inter_empty _, inter_empty _, empty_inter _⟩,
      SkeinAlgebra.mk_empty, thr_zero]
    simp
  · obtain ⟨hco, f, hf, hf0, hf1⟩ := exists_isotopy hγ hγv h0
    have hs := isCurveDiagram_range_powerLoop (Int.isCoprime_iff_gcd_eq_one.1 hco)
    refine ⟨?_, (Int.isCoprime_iff_gcd_eq_one.1 hco).le⟩
    rw [SkeinAlgebra.mk_eq_of_ambientIsotopic hd hs.1 ⟨f, hf, hf0, fun _ _ hx => hx.elim, hf1⟩,
      thr_primitive (fun v _ => straight_neg v) hco]
    have hev : Even ((v.1 + 1) * (v.2 + 1)) := by
      rw [Int.even_mul]
      by_contra! hcon
      rw [Int.even_add_one, Int.even_add_one, not_not, not_not] at hcon
      exact absurd (Int.isUnit_iff.1 (hco.isUnit_of_dvd' hcon.1.two_dvd hcon.2.two_dvd)) (by simp)
    rw [Int.negOnePow_even _ hev, Units.val_one, one_smul]
    rfl

/-- **The class of a closed curve on the torus.** A generic closed curve of class `(p, q)` with `n`
double points has the class `(-1) ^ (n + (p + 1) (q + 1)) t_(p, q)` in the skein algebra, and `p`,
`q` have at most the greatest common divisor `n + 1`. -/
theorem mk_range (h : IsGenericLoop c T) (hv : HasClass c T v) : SkeinAlgebra.mk ∅ (range c) =
      ((({p | IsCrossing ∅ (range c) p}.ncard + (v.1 + 1) * (v.2 + 1) : ℤ).negOnePow : ℤˣ) : ℤ) •
        thr ℤ straight v ∧
      Int.gcd v.1 v.2 ≤ {p | IsCrossing ∅ (range c) p}.ncard + 1 := by
  have hcr : ∀ {c : ℝ → Circle × Circle} {T : ℝ}, IsGenericLoop c T →
      {p | IsCrossing ∅ (range c) p} = {p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t} :=
    fun {c T} h => Set.ext fun p =>
      h.isCrossing_iff (fun u => Published3.hasPlaneCharts_torus (c u)) fun _ => notMem_empty _
  induction hN : {p | IsCrossing ∅ (range c) p}.ncard using Nat.strong_induction_on
    generalizing c T v with
  | _ N ih =>
  by_cases hi : ∀ s t, c s = c t → Congruent T s t
  · have hN0 : N = 0 := by
      rw [← hN, hcr h, ncard_eq_zero h.finite, eq_empty_iff_forall_notMem]
      rintro p ⟨s, t, hs, ht, hn⟩
      exact hn (hi s t (hs.trans ht.symm))
    obtain ⟨h1, h2⟩ := mk_range_of_injective h hv hi
    subst hN0
    exact ⟨by simpa using h1, by simpa using h2⟩
  push Not at hi
  obtain ⟨α, β, γ, T₁, T₂, a, p, ⟨s, t, hs, ht, hst⟩, ⟨hα, hαa, hαi⟩, ⟨hβ, hβb⟩, ⟨hγ, hγc⟩, htr,
    hres⟩ := exists_surgery h hv hi
  have hd := isCurveDiagram_range h
  have hdα := isCurveDiagram_range hα
  have hdβ := isCurveDiagram_range hβ
  have hu := hres.isCurveDiagram_left hd
  obtain ⟨heven, hle⟩ := even_ncard_inter hα hαa hαi hβ hβb htr
  -- the numbers of crossings
  have hp : p ∈ {p | IsCrossing ∅ (range c) p} := hcr h ▸ ⟨s, t, hs, ht, hst⟩
  have hcard : ∀ {K : Set (Circle × Circle)},
      (∀ q, IsCrossing ∅ K q ↔ IsCrossing ∅ (range c) q ∧ q ≠ p) →
      {p | IsCrossing ∅ K p}.ncard + 1 = N := fun {K} hK => by
    have h1 : {p | IsCrossing ∅ K p} = {p | IsCrossing ∅ (range c) p} \ {p} := Set.ext hK
    rw [h1, ncard_sdiff_singleton_add_one hp hd.finite_crossings, hN]
  have h₁ := hcard hres.isCrossing_left
  have h₂ := hcard hres.isCrossing_right
  have h₀ : {p | IsCrossing ∅ (range α) p}.ncard = 0 := by
    rw [hcr hα, ncard_eq_zero hα.finite, eq_empty_iff_forall_notMem]
    rintro p ⟨s, t, hs, ht, hn⟩
    exact hn (hαi s t (hs.trans ht.symm))
  rw [ncard_isCrossing_union hdα hdβ (disjoint_empty _) htr (htr.finite_inter hdα.isCompact
    hdβ.isCompact.isClosed), h₀] at h₁
  obtain ⟨hmα, hgα⟩ := mk_range_of_injective hα hαa hαi
  obtain ⟨hmβ, hgβ⟩ := ih _ (by omega) hβ hβb rfl
  obtain ⟨hmγ, -⟩ := ih _ (by omega) hγ hγc rfl
  constructor
  · have e₁ : ((a.1 + 1) * (a.2 + 1)).negOnePow * ({p | IsCrossing ∅ (range β) p}.ncard +
        ((v - a).1 + 1) * ((v - a).2 + 1) : ℤ).negOnePow =
        (N + (v.1 + 1) * (v.2 + 1) : ℤ).negOnePow := by
      obtain ⟨k, hk⟩ := heven
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      refine ⟨-k - a.1 * (v - a).2, ?_⟩
      rw [← h₁]
      simp only [Prod.fst_sub, Prod.snd_sub] at hk ⊢
      push_cast
      linear_combination -hk
    have e₂ : ({p | IsCrossing ∅ (range γ) p}.ncard + ((v - 2 • a).1 + 1) * ((v - 2 • a).2 + 1) :
        ℤ).negOnePow = -(N + (v.1 + 1) * (v.2 + 1) : ℤ).negOnePow := by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
      refine ⟨-1 - a.2 * (v.1 + 1) - a.1 * (v.2 + 1) + 2 * a.1 * a.2, ?_⟩
      rw [← h₂]
      simp only [two_nsmul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    rw [SkeinAlgebra.mk_eq_add_of_isResolution_of_t2 hd hres,
      SkeinAlgebra.mk_union_of_transverse hdα hdβ hu htr, hmα, hmβ, hmγ, smul_mul_smul_comm,
      thr_mul_thr, ← Units.val_mul, e₁, e₂, add_sub_cancel, show a - (v - a) = -(v - 2 • a) by
        rw [two_smul]; abel, thr_neg fun v _ => straight_neg v, Units.val_neg, neg_smul, smul_add,
      add_neg_cancel_right]
  · by_cases h0 : a = 0
    · subst h0
      rw [sub_zero] at hgβ
      omega
    have hdet : a.2 * (v - a).1 - a.1 * (v - a).2 = a.2 * v.1 - a.1 * v.2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hdet] at hle
    by_cases h3 : a.2 * v.1 - a.1 * v.2 = 0
    · have hg : Int.gcd a.1 a.2 = 1 := le_antisymm hgα (Nat.pos_of_ne_zero fun h => h0
        (Prod.ext (Int.gcd_eq_zero_iff.1 h).1 (Int.gcd_eq_zero_iff.1 h).2))
      obtain ⟨s, t, hst⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
      have hv1 : v.1 = (s * v.1 + t * v.2) * a.1 := by linear_combination (-v.1) * hst + t * h3
      have hv2 : v.2 = (s * v.1 + t * v.2) * a.2 := by linear_combination (-v.2) * hst - s * h3
      generalize s * v.1 + t * v.2 = k at hv1 hv2
      rw [Prod.fst_sub, Prod.snd_sub, hv1, hv2, ← sub_one_mul, ← sub_one_mul, Int.gcd_mul_left, hg]
        at hgβ
      rw [hv1, hv2, Int.gcd_mul_left, hg]
      omega
    · have h4 : (Int.gcd v.1 v.2 : ℤ) ∣ a.2 * v.1 - a.1 * v.2 :=
        dvd_sub ((Int.gcd_dvd_left ..).mul_left _) ((Int.gcd_dvd_right ..).mul_left _)
      have h5 := Nat.le_of_dvd (Int.natAbs_pos.2 h3) (Int.natCast_dvd.1 h4)
      omega

end FurtherNotions.TorusBracket
