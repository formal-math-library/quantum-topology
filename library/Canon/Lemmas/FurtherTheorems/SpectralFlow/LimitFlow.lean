/-
Limits of the flows of growing finite sums of converging local terms.
-/
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Comparison

/-!
# Limits of flows of converging terms

Finite sums of more and more local terms, each converging uniformly in time, with common supports
and bounds, generate flows that converge to a continuous cocycle of automorphisms.  The limit only
depends on the limits of the terms.

* `FurtherTheorems.SpectralFlow.eventually_norm_conj_sub_conj_le`: two such families with the same
  limits of the terms have flows that become equal.
* `FurtherTheorems.SpectralFlow.exists_limit_automorphisms_of_tendsto`: the limit flow.
-/

open Set Filter Finset LatticeDynamics
open scoped Topology

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {κ : Type*}
  {P : Finset V → StarSubalgebra ℂ A} {S : κ → Finset V} {b : κ → ℝ} {F : V → V → ℝ} {K : ℝ}

/-- The unit interval has length one. -/
theorem abs_sub_le_one_of_mem_Icc {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : |t - s| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩

section comparison

variable {κ₁ κ₂ : Type*} {l₁ : Filter κ₁} {l₂ : Filter κ₂} {f : κ₁ → κ → ℝ → A}
  {f' : κ₂ → κ → ℝ → A} {I : κ₁ → Finset κ} {I' : κ₂ → Finset κ} {L : κ → ℝ → A}
  {U : κ₁ → ℝ → ℝ → A} {U' : κ₂ → ℝ → ℝ → A}

/-- **The flows of two families of sums of terms with the same limits become equal** on local
elements, uniformly in both times. -/
theorem eventually_norm_conj_sub_conj_le (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K) (hK : HasPairSums S b F K)
    (hf : ∀ n, IsTermFamily P S b (f n)) (hf' : ∀ n, IsTermFamily P S b (f' n))
    (hI : ∀ i, ∀ᶠ n in l₁, i ∈ I n) (hI' : ∀ i, ∀ᶠ n in l₂, i ∈ I' n)
    (hL : ∀ i, TendstoUniformlyOn (fun n => f n i) (L i) l₁ (Set.Icc 0 1))
    (hL' : ∀ i, TendstoUniformlyOn (fun n => f' n i) (L i) l₂ (Set.Icc 0 1))
    (hU : ∀ n, IsEvolution (fun r => ∑ i ∈ I n, f n i r) (U n))
    (hU' : ∀ n, IsEvolution (fun r => ∑ i ∈ I' n, f' n i r) (U' n)) (X₀ : Finset V) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ q in l₁ ×ˢ l₂, ∀ a ∈ P X₀, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖star (U q.1 s t) * a * U q.1 s t - star (U' q.2 s t) * a * U' q.2 s t‖ ≤ ε * ‖a‖ := by
  obtain ⟨T₀, δ, hδ, h⟩ := exists_forall_norm_conj_sub_le hP hF hb hK0 hK X₀ 1 hε
  have h₁ := (eventually_all_finset T₀).2 fun i _ =>
    (hI i).and (Metric.tendstoUniformlyOn_iff.1 (hL i) _ (half_pos hδ))
  have h₂ := (eventually_all_finset T₀).2 fun i _ =>
    (hI' i).and (Metric.tendstoUniformlyOn_iff.1 (hL' i) _ (half_pos hδ))
  filter_upwards [h₁.prod_mk h₂] with q hq a ha s hs t ht
  refine h _ _ (hf q.1) (hf' q.2) _ _ (fun i hi => (hq.1 i hi).1) (fun i hi => (hq.2 i hi).1) _ _
    (hU q.1) (hU' q.2) a ha s t (abs_sub_le_one_of_mem_Icc hs ht) fun i hi r hr => ?_
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hs ht hr
  rw [← dist_eq_norm]
  refine (dist_triangle_left _ _ (L i r)).trans ?_
  exact (add_le_add ((hq.1 i hi).2 r hr').le ((hq.2 i hi).2 r hr').le).trans_eq (add_halves δ)

end comparison

section limit

variable {f : ℕ → κ → ℝ → A} {I : ℕ → Finset κ} {L : κ → ℝ → A} {U : ℕ → ℝ → ℝ → A}

/-- **The limit flow.** Finite sums of more and more converging terms with common supports and
bounds generate flows that converge to a continuous cocycle of automorphisms. -/
theorem exists_limit_automorphisms_of_tendsto (hP : IsLocalNet P)
    (hD : Dense (⋃ X, (P X : Set A))) (hF : IsSummableWeight F) (hb : ∀ i, 0 ≤ b i) (hK0 : 0 ≤ K)
    (hK : HasPairSums S b F K) (hf : ∀ n, IsTermFamily P S b (f n))
    (hI : ∀ i, ∀ᶠ n in atTop, i ∈ I n)
    (hL : ∀ i, TendstoUniformlyOn (fun n => f n i) (L i) atTop (Set.Icc 0 1))
    (hU : ∀ n, IsEvolution (fun r => ∑ i ∈ I n, f n i r) (U n)) :
    ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ a : A, TendstoUniformlyOn (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2)
        (fun p => α p.1 p.2 a) atTop (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a,
        α s t a = α s r (α r t a)) ∧
      ∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  refine exists_limit_automorphisms (S := Set.Icc (0 : ℝ) 1) (U := U)
    (fun n s _ t _ => (hU n).mem_unitary s t) (fun n s _ => (hU n).self s)
    (fun n r _ s _ t _ => (hU n).cocycle r s t) (fun n => ?_) hD fun a ha => ?_
  · have h0 : Continuous (U n 0) :=
      continuous_iff_continuousAt.2 fun t => ((hU n).hasDerivAt 0 t).continuousAt
    have hc : Continuous fun p : ℝ × ℝ => U n 0 p.2 * star (U n 0 p.1) :=
      (h0.comp continuous_snd).mul (h0.comp continuous_fst).star
    refine hc.continuousOn.congr fun p _ => ?_
    change U n p.1 p.2 = U n 0 p.2 * star (U n 0 p.1)
    conv_rhs => rw [← (hU n).cocycle p.1 0 p.2]
    rw [mul_assoc, Unitary.mul_star_self_of_mem ((hU n).mem_unitary 0 p.1), mul_one]
  · obtain ⟨X₀, ha⟩ := Set.mem_iUnion.1 ha
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    have h := eventually_norm_conj_sub_conj_le hP hF hb hK0 hK hf hf hI hI hL hL hU hU X₀
      (show 0 < ε / (‖a‖ + 1) by positivity)
    rw [prod_atTop_atTop_eq] at h
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 h
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rw [dist_eq_norm]
    refine (hN m n hm hn a ha _ hp.1 _ hp.2).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end limit

omit [DecidableEq V] in
/-- Conjugations that become equal on local elements have the same limits. -/
theorem tendstoUniformlyOn_of_eventually_norm_conj_sub_le {κ₁ κ₂ : Type*} {l₁ : Filter κ₁}
    {l₂ : Filter κ₂} [l₁.NeBot] {U : κ₁ → ℝ → ℝ → A} {U' : κ₂ → ℝ → ℝ → A}
    (hD : Dense (⋃ X, (P X : Set A))) {α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A} {T : Set (ℝ × ℝ)}
    (hUu : ∀ n, ∀ p ∈ T, U n p.1 p.2 ∈ unitary A) (hU'u : ∀ n, ∀ p ∈ T, U' n p.1 p.2 ∈ unitary A)
    (h : ∀ X₀, ∀ ε > 0, ∀ᶠ q in l₂ ×ˢ l₁, ∀ a ∈ P X₀, ∀ p ∈ T,
      ‖star (U' q.1 p.1 p.2) * a * U' q.1 p.1 p.2 - star (U q.2 p.1 p.2) * a * U q.2 p.1 p.2‖ ≤
        ε * ‖a‖)
    (hα : ∀ a : A, TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2) (fun p => α p.1 p.2 a) l₁ T)
    (a : A) : TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => star (U' n p.1 p.2) * a * U' n p.1 p.2) (fun p => α p.1 p.2 a) l₂
      T := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨a', ha', hd⟩ := Metric.mem_closure_iff.1 (hD a) (ε / 4) (by positivity)
  obtain ⟨X₀, ha'⟩ := Set.mem_iUnion.1 ha'
  rw [dist_eq_norm] at hd
  filter_upwards [(h X₀ (ε / 4 / (‖a'‖ + 1)) (by positivity)).curry] with m hm p hp
  obtain ⟨n, hn, hn'⟩ := (hm.and
    (Metric.tendstoUniformlyOn_iff.1 (hα a) (ε / 4) (by positivity))).exists
  have h1 := hn' p hp
  have h2 : ‖star (U' m p.1 p.2) * a' * U' m p.1 p.2 -
      star (U n p.1 p.2) * a' * U n p.1 p.2‖ ≤ ε / 4 := by
    refine (hn a' ha' p hp).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a']
  rw [dist_eq_norm] at h1 ⊢
  calc ‖α p.1 p.2 a - star (U' m p.1 p.2) * a * U' m p.1 p.2‖
      = ‖(α p.1 p.2 a - star (U n p.1 p.2) * a * U n p.1 p.2) +
          star (U n p.1 p.2) * (a - a') * U n p.1 p.2 -
          (star (U' m p.1 p.2) * a' * U' m p.1 p.2 - star (U n p.1 p.2) * a' * U n p.1 p.2) -
          star (U' m p.1 p.2) * (a - a') * U' m p.1 p.2‖ := by
        simp only [mul_sub, sub_mul]
        congr 1
        abel
    _ ≤ ‖α p.1 p.2 a - star (U n p.1 p.2) * a * U n p.1 p.2‖ + ‖a - a'‖ + ε / 4 + ‖a - a'‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_star_mul_mul_le (hUu n p hp) _))) h2))
          (norm_star_mul_mul_le (hU'u m p hp) _))
    _ < ε := by linarith

end FurtherTheorems.SpectralFlow
