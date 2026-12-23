/-
The poles of `x` do not contribute to the topological recursion.
-/
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# Poles of `x` in the topological recursion

At a pole of `x` of order two the function `x` is ramified, but `dx` has no zero there.  The
recursion of a curve of genus zero has no residue at such a point if `y` is regular there, so that
only the zeros of `dx` count as ramification points.

## Main results

* `FurtherNotions.Recursion.analyticAt_apply`: the stable invariants are analytic off the ramification
  points.
* `FurtherNotions.Recursion.hasResidue_pole`: there is no residue at a pole of `x`.
-/

noncomputable section

namespace FurtherNotions.Recursion

open Filter TopologicalRecursion
open scoped Topology

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} {a : ℂ}

/-- The stable invariants are analytic off the ramification points. -/
theorem analyticAt_apply (h : IsGenusZeroInvariants dx dy R σ ω) {g n : ℕ} (hgn : 2 ≤ 2 * g + n)
    {q : ℂ → Fin (n + 1) → ℂ} (hq : ∀ i, AnalyticAt ℂ (fun z => q z i) a) (ha : ∀ i, q a i ∉ R) :
    AnalyticAt ℂ (fun z => ω g (n + 1) (q z)) a := by
  have hdx : ∀ a ∈ R, AnalyticAt ℂ dx a := fun a ha => ((h.1.1 a).1 ha).1
  have hdy : ∀ a ∈ R, AnalyticAt ℂ dy a := fun a ha => (h.1.2.1 a ha).1
  obtain ⟨u, hu, hval⟩ := exists_testInvariant_eq_monomial hdx hdy h.2.1 hgn
  have hne : ∀ᶠ z in 𝓝 a, ∀ i, q z i ∉ R := eventually_all.2 fun i =>
    (hq i).continuousAt.eventually (R.finite_toSet.isClosed.isOpen_compl.eventually_mem (ha i))
  have key : AnalyticAt ℂ (fun z => u (pointTest ∘ q z)) a := by
    clear hval
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨b, hb, rfl⟩ := hu
      refine (Finset.analyticAt_fun_prod Finset.univ fun i _ => ?_ : AnalyticAt ℂ
        (fun z => ∏ i, ((q z i - (b i).1) ^ ((b i).2 + 1))⁻¹) a).congr ?_
      · exact (((hq i).fun_sub analyticAt_const).fun_pow _).fun_inv
          (pow_ne_zero _ (sub_ne_zero.2
            (ne_of_mem_of_not_mem (hb i (Finset.mem_univ i)) (ha i)).symm))
      · filter_upwards [hne] with z hz
        exact Finset.prod_congr rfl fun i _ => (taylorCoeff_pointTest
          (ne_of_mem_of_not_mem (hb i (Finset.mem_univ i)) (hz i)).symm _).symm
    | zero => exact analyticAt_const
    | add u v _ _ hu hv => exact hu.fun_add hv
    | smul c u _ hu => exact analyticAt_const.fun_mul hu
  refine key.congr ?_
  filter_upwards [hne] with z hz
  rw [h.apply_eq_testInvariant hdx hdy h.2.1 hgn hz, hval _ (isAdmissible_pointTest hz)]

/-- The bracket of the recursion at two points near `a`, off the ramification points: it has at
most the double pole of the bidifferential. -/
theorem exists_bracket_eq (h : IsGenusZeroInvariants dx dy R σ ω) (ha : a ∉ R) {s : ℂ → ℂ}
    (hs : AnalyticAt ℂ s a) (hsa : s a = a) (hne : ∀ᶠ z in 𝓝[≠] a, z ≠ s z) (g : ℕ) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i, p i ∉ R) (hpa : ∀ i, a ≠ p i) :
    ∃ (A : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ A a ∧
      ∀ᶠ z in 𝓝[≠] a, bracket ω g p z (s z) = A z + c / (z - s z) ^ 2 := by
  classical
  have hlim : Tendsto s (𝓝 a) (𝓝 a) := by
    have := hs.continuousAt.tendsto
    rwa [hsa] at this
  have hpair : ∀ (m c : ℕ), 1 ≤ 2 * m + c → ∀ (q : Fin c → ℂ), (∀ i, q i ∉ R) → (∀ i, a ≠ q i) →
      ∀ t : ℂ → ℂ, AnalyticAt ℂ t a → t a = a → ∃ A : ℂ → ℂ, AnalyticAt ℂ A a ∧
        ∀ᶠ z in 𝓝 a, ω m (c + 1) (Fin.cons (t z) q) = A z := by
    intro m c hmc q hq hqa t ht hta
    by_cases hst : 2 ≤ 2 * m + c
    · refine ⟨_, analyticAt_apply h hst (q := fun z => Fin.cons (t z) q)
        (Fin.cases ht fun i => analyticAt_const) ?_, Eventually.of_forall fun z => rfl⟩
      exact Fin.cases (by simpa [hta] using ha) hq
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ c = 1 := by omega
      refine ⟨fun z => 1 / (t z - q 0) ^ 2, ?_, ?_⟩
      · refine analyticAt_const.fun_div ((ht.fun_sub analyticAt_const).fun_pow 2)
          (pow_ne_zero 2 (sub_ne_zero.2 ?_))
        rw [hta]
        exact hqa 0
      · have : Tendsto t (𝓝 a) (𝓝 a) := by
          have := ht.continuousAt.tendsto
          rwa [hta] at this
        filter_upwards [this.eventually (eventually_ne_nhds (hqa 0))] with z hz
        rw [h.2.2.1 _ (by simpa using hz)]
        simp
  have hsum : ∀ (m : ℕ) (J : Finset (Fin n)), m ∈ Finset.range (g + 1) → ∃ A : ℂ → ℂ,
      AnalyticAt ℂ A a ∧ ∀ᶠ z in 𝓝 a,
        (if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0
          else ω m (J.card + 1) (Fin.cons z (subTuple p J)) *
            ω (g - m) (Jᶜ.card + 1) (Fin.cons (s z) (subTuple p Jᶜ))) = A z := by
    intro m J hm
    split_ifs with hc
    · exact ⟨0, analyticAt_const, Eventually.of_forall fun _ => rfl⟩
    rw [not_or, not_and, not_and] at hc
    have hm' : m ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hsum : J.card + Jᶜ.card = n := by simp
    have h0 : m = 0 → J.card ≠ 0 := fun hm0 hJ => hc.1 hm0 (Finset.card_eq_zero.1 hJ)
    have hg : m = g → J.card ≠ n := fun hmg hJ =>
      hc.2 hmg (Finset.eq_univ_of_card J (by simpa using hJ))
    obtain ⟨A, hA, hA'⟩ := hpair m J.card (by omega) (subTuple p J) (fun i => hp _) (fun i => hpa _)
      id analyticAt_id rfl
    obtain ⟨B, hB, hB'⟩ := hpair (g - m) Jᶜ.card (by omega) (subTuple p Jᶜ) (fun i => hp _)
      (fun i => hpa _) s hs hsa
    exact ⟨_, hA.fun_mul hB, by filter_upwards [hA', hB'] with z h1 h2; rw [← h1, ← h2]; rfl⟩
  choose! A hA hA' using hsum
  have hrest : AnalyticAt ℂ (fun z => ∑ m ∈ Finset.range (g + 1), ∑ J, A m J z) a :=
    Finset.analyticAt_fun_sum _ fun m hm => Finset.analyticAt_fun_sum _ fun J _ => hA m J hm
  have hrest' : ∀ᶠ z in 𝓝 a, ∀ m ∈ Finset.range (g + 1), ∀ J : Finset (Fin n),
      (if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0
        else ω m (J.card + 1) (Fin.cons z (subTuple p J)) *
          ω (g - m) (Jᶜ.card + 1) (Fin.cons (s z) (subTuple p Jᶜ))) = A m J z :=
    (Finset.eventually_all _).2 fun m hm => eventually_all.2 fun J => hA' m J hm
  have hfirst : ∃ (B : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ B a ∧ ∀ᶠ z in 𝓝[≠] a,
      (if g = 0 then 0 else ω (g - 1) (n + 2) (Fin.cons z (Fin.cons (s z) p))) =
        B z + c / (z - s z) ^ 2 := by
    rcases g with _ | g
    · exact ⟨0, 0, analyticAt_const, by simp⟩
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    by_cases hst : 2 ≤ 2 * g + (n + 1)
    · refine ⟨_, 0, analyticAt_apply h hst (q := fun z => Fin.cons z (Fin.cons (s z) p))
        (Fin.cases analyticAt_id (Fin.cases hs fun i => analyticAt_const)) ?_,
        Eventually.of_forall fun z => by simp⟩
      exact Fin.cases ha (Fin.cases (by simpa [hsa] using ha) hp)
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := by omega
      refine ⟨0, 1, analyticAt_const, ?_⟩
      filter_upwards [hne] with z hz
      rw [h.2.2.1 _ (by simpa using hz)]
      simp
  obtain ⟨B, c, hB, hB'⟩ := hfirst
  refine ⟨_, c, hB.fun_add hrest, ?_⟩
  filter_upwards [hB', mem_nhdsWithin_of_mem_nhds hrest'] with z h1 h2
  rw [bracket, h1, Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun J _ => h2 m hm J]
  ring

/-- **Poles of `x`**: at a pole of `dx` of order at least two, off the ramification points, the
recursion has no residue if `y` is regular there; in particular there is none where `x` has a pole
of order two and is ramified. -/
theorem hasResidue_pole (h : IsGenusZeroInvariants dx dy R σ ω) (ha : a ∉ R) {u s : ℂ → ℂ} {k : ℕ}
    (hk : 2 ≤ k) (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (hdx : ∀ᶠ z in 𝓝[≠] a, dx z = u z / (z - a) ^ k) (hdy : AnalyticAt ℂ dy a) (hya : dy a ≠ 0)
    (hs : AnalyticAt ℂ s a) (hsa : s a = a) (hs' : deriv s a = -1) (g : ℕ) {n : ℕ}
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) (hpa : ∀ i, a ≠ p i) :
    HasResidue (fun z => kernel dx dy (p 0) z (s z) * deriv s z *
      bracket ω g (Fin.tail p) z (s z)) a 0 := by
  have hlim : Tendsto s (𝓝 a) (𝓝 a) := by
    have := hs.continuousAt.tendsto
    rwa [hsa] at this
  have hfac : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f a → f a = 0 → ∃ f₁ : ℂ → ℂ, AnalyticAt ℂ f₁ a ∧
      f₁ a = deriv f a ∧ ∀ z, f z = (z - a) * f₁ z := fun {f} hf hfa =>
    ⟨dslope f a, analyticAt_dslope_self hf, dslope_same f a, fun z => by
      simpa [hfa] using (sub_smul_dslope f a z).symm⟩
  have hds : HasDerivAt s (-1) a := hs' ▸ hs.differentiableAt.hasDerivAt
  obtain ⟨d, hd, hda, hd'⟩ := hfac (f := fun z => z - s z) (analyticAt_id.fun_sub hs)
    (by simp [hsa])
  rw [((hasDerivAt_id' a).fun_sub hds).deriv] at hda
  obtain ⟨G, hG, hGd, hGe⟩ := exists_valueDiff_eq_sub hdy
  have hGs : AnalyticAt ℂ (fun z => G (s z)) a := AnalyticAt.fun_comp (by rwa [hsa]) hs
  obtain ⟨v, hv, hva, hv'⟩ := hfac (f := fun z => G z - G (s z)) (hG.fun_sub hGs) (by simp [hsa])
  have hGa : HasDerivAt G (dy a) a := hGd.self_of_nhds ▸ hG.differentiableAt.hasDerivAt
  have hGsa : HasDerivAt (fun z => G (s z)) (dy a * -1) a :=
    HasDerivAt.comp a (by rwa [hsa]) hds
  rw [(hGa.fun_sub hGsa).deriv] at hva
  have hd0 : d a ≠ 0 := by rw [hda]; norm_num
  have hv0 : v a ≠ 0 := by
    rw [hva, show dy a - dy a * -1 = 2 * dy a by ring]
    exact mul_ne_zero two_ne_zero hya
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ s z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually_ne hd0),
      self_mem_nhdsWithin] with z h1 (h2 : z ≠ a) h3
    have := hd' z
    rw [← h3, sub_self, eq_comm, mul_eq_zero, or_iff_left h1] at this
    exact h2 (sub_eq_zero.1 this)
  obtain ⟨A, c, hA, hA'⟩ := exists_bracket_eq h ha hs hsa hne g (p := Fin.tail p)
    (fun i => hp _) fun i => hpa _
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hp0 : p 0 - a ≠ 0 := sub_ne_zero.2 (hpa 0).symm
  have han : AnalyticAt ℂ (fun z => -d z * deriv s z / (2 * v z * u z * ((p 0 - s z) * (p 0 - z))) *
      ((z - a) ^ (m + 2) * A z + c * (z - a) ^ m / d z ^ 2)) a := by
    have h1 : AnalyticAt ℂ (fun z => z - a) a := analyticAt_id.fun_sub analyticAt_const
    refine ((hd.fun_neg.fun_mul hs.deriv).fun_div
      (((analyticAt_const.fun_mul hv).fun_mul hu).fun_mul ((analyticAt_const.fun_sub hs).fun_mul
        (analyticAt_const.fun_sub analyticAt_id))) ?_).fun_mul
      (((h1.fun_pow _).fun_mul hA).fun_add ((analyticAt_const.fun_mul (h1.fun_pow _)).fun_div
        (hd.fun_pow 2) (pow_ne_zero 2 hd0)))
    simp [hv0, hua, hsa, hp0]
  refine ((hasCircleResidue_analytic han).congr ?_).hasResidue
  have hne0 : ∀ᶠ z in 𝓝 a, d z ≠ 0 ∧ v z ≠ 0 ∧ u z ≠ 0 ∧ p 0 - s z ≠ 0 ∧ p 0 - z ≠ 0 :=
    (hd.continuousAt.eventually_ne hd0).and ((hv.continuousAt.eventually_ne hv0).and
      ((hu.continuousAt.eventually_ne hua).and
        (((hlim.eventually (eventually_ne_nhds (hpa 0))).mono fun z hz => sub_ne_zero.2 hz.symm).and
          ((eventually_ne_nhds (hpa 0)).mono fun z hz => sub_ne_zero.2 hz.symm))))
  filter_upwards [hA', hdx,
    mem_nhdsWithin_of_mem_nhds ((tendsto_id.prodMk_nhds hlim).eventually hGe),
    mem_nhdsWithin_of_mem_nhds hne0, self_mem_nhdsWithin] with z h1 h2 h3 ⟨e1, e2, e3, e4, e5⟩
    (e6 : z ≠ a)
  have e7 := sub_ne_zero.2 e6
  simp only [id] at h3
  have hsz : s z = z - (z - a) * d z := by linear_combination -hd' z
  rw [kernel, h1, h2, h3, hv' z, hd' z, div_sub_div _ _ e4 e5,
    show 1 * (p 0 - z) - (p 0 - s z) * 1 = -((z - a) * d z) by linear_combination -hd' z]
  generalize p 0 - s z = x at *
  generalize p 0 - z = y at *
  generalize z - a = t at *
  field_simp
  ring

end FurtherNotions.Recursion
