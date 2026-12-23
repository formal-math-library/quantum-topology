/-
Peak sections and one-jets of a positive line bundle embed the manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.ChartChange
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Embedding

/-!
# Separation by sections of a positive line bundle

If the large powers of a positive line bundle on a compact manifold have holomorphic sections with
peaks, and holomorphic sections with every one-jet at every point, then these sections embed the
manifold in all large powers: peaks separate distant points, and one-jets separate near ones by the
inverse function theorem.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.HasPeakSections`
* `FurtherTheory.Faithful.PositiveLine.HasOneJets`

## Main result

* `FurtherTheory.Faithful.PositiveLine.eventuallyEmbeds`
-/

open Filter Topology QuantumRep.SUn
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P)

/-- Every large power has a section with norm one at a given point and small norm far from it. -/
def HasPeakSections : Prop :=
  ∀ x, ∀ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ k in atTop, ∃ s ∈ L.holomorphicSections k, ∀ p,
    (L.proj p = x → ‖s p‖ = 1) ∧ (L.proj p ∉ U → ‖s p‖ ≤ ε)

/-- Every large power has sections that vanish at a given point to first order with a given
derivative. -/
def HasOneJets : Prop :=
  ∀ x, ∀ᶠ k in atTop, ∀ l : (Fin m → ℂ) →L[ℂ] ℂ, ∃ s ∈ L.holomorphicSections k,
    L.coeff k s x (L.chart x x) = 0 ∧ HasFDerivAt (L.coeff k s x) l (L.chart x x)

variable {L} {k : ℕ} {s t : P → ℂ} {p q : P}

/-- Two sections that are not proportional at two points separate these. -/
theorem exists_section_separating (hs : s ∈ L.holomorphicSections k)
    (ht : t ∈ L.holomorphicSections k) (h : t q * s p ≠ t p * s q) :
    ∃ F ∈ L.holomorphicSections k, F p = 0 ∧ F q ≠ 0 := by
  refine ⟨s p • t - t p • s, sub_mem (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ hs), ?_,
    fun h0 => h ?_⟩
  · simp [mul_comm]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    linear_combination h0

/-- **One-jets separate near points.** -/
theorem eventually_exists_mul_ne {x : M} {s₀ : P → ℂ} (hs₀ : s₀ ∈ L.holomorphicSections k)
    (h0 : L.coeff k s₀ x (L.chart x x) ≠ 0) {σ : Fin m → P → ℂ}
    (hσ : ∀ a, σ a ∈ L.holomorphicSections k) (hσ0 : ∀ a, L.coeff k (σ a) x (L.chart x x) = 0)
    (hσ1 : ∀ a, HasFDerivAt (L.coeff k (σ a) x)
      (ContinuousLinearMap.proj a : (Fin m → ℂ) →L[ℂ] ℂ) (L.chart x x)) :
    ∃ V ∈ 𝓝 x, ∀ p q, L.proj p ∈ V → L.proj q ∈ V → L.proj p ≠ L.proj q →
      ∃ a, σ a q * s₀ p ≠ σ a p * s₀ q := by
  set c := L.chart x x
  have hc : (L.chart x).target ∈ 𝓝 c :=
    (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
  have hsm : ∀ {u}, u ∈ L.holomorphicSections k → ContDiffAt ℝ ∞ (L.coeff k u x) c := fun hu =>
    (hu.1.2 x).contDiffAt hc
  let f : (Fin m → ℂ) → Fin m → ℂ := fun z a => L.coeff k (σ a) x z * (L.coeff k s₀ x z)⁻¹
  have hf : ContDiffAt ℝ ∞ f c := contDiffAt_pi.2 fun a => (hsm (hσ a)).mul ((hsm hs₀).inv h0)
  let e : (Fin m → ℂ) ≃L[ℝ] (Fin m → ℂ) :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ (inv_ne_zero h0)) :
      (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ))).restrictScalars ℝ
  have hf' : HasFDerivAt f (e : (Fin m → ℂ) →L[ℝ] Fin m → ℂ) c := by
    have h1 : HasFDerivAt f ((L.coeff k s₀ x c)⁻¹ • ContinuousLinearMap.id ℂ (Fin m → ℂ)) c := by
      refine hasFDerivAt_pi'.2 fun a => ?_
      refine ((hσ1 a).mul (((hs₀.2 x).differentiableAt hc).fun_inv h0).hasFDerivAt).congr_fderiv ?_
      ext v
      simp [hσ0 a]
    refine (h1.restrictScalars ℝ).congr_fderiv ?_
    ext v a
    simp [e]
  obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 c, Set.InjOn f V :=
    ⟨_, (hf.toOpenPartialHomeomorph f hf' (by simp)).open_source.mem_nhds
      (hf.mem_toOpenPartialHomeomorph_source hf' (by simp)),
      (hf.toOpenPartialHomeomorph f hf' (by simp)).injOn⟩
  have hne : ∀ᶠ z in 𝓝 c, L.coeff k s₀ x z ≠ 0 := (hsm hs₀).continuousAt.eventually_ne h0
  have hcx : ContinuousAt (L.chart x) x := (L.chart x).continuousAt (L.mem_source x)
  refine ⟨_, inter_mem ((L.chart x).open_source.mem_nhds (L.mem_source x))
    (hcx (inter_mem hV hne)), fun p q hp hq hpq => ?_⟩
  by_contra! h
  refine hpq ((L.chart x).injOn hp.1 hq.1 (hVi hp.2.1 hq.2.1 (funext fun a => ?_)))
  have hfr := fun {p} (hp : L.proj p ∈ (L.chart x).source) =>
    pow_ne_zero k (L.frame_ne_zero x p hp)
  have e := h a
  rw [(hσ a).1.1 x p hp.1, (hσ a).1.1 x q hq.1, hs₀.1.1 x p hp.1, hs₀.1.1 x q hq.1] at e
  have e' : L.coeff k (σ a) x (L.chart x (L.proj q)) * L.coeff k s₀ x (L.chart x (L.proj p)) =
      L.coeff k (σ a) x (L.chart x (L.proj p)) * L.coeff k s₀ x (L.chart x (L.proj q)) :=
    mul_right_cancel₀ (mul_ne_zero (hfr hp.1) (hfr hq.1)) (by linear_combination e)
  show _ * _ = _ * _
  have hp0 : L.coeff k s₀ x (L.chart x (L.proj p)) ≠ 0 := hp.2.2
  have hq0 : L.coeff k s₀ x (L.chart x (L.proj q)) ≠ 0 := hq.2.2
  field_simp
  linear_combination -e'

/-- Products of holomorphic sections are holomorphic, the powers adding up. -/
theorem mul_mem_holomorphicSections {l : ℕ} (hs : s ∈ L.holomorphicSections k)
    (ht : t ∈ L.holomorphicSections l) : s * t ∈ L.holomorphicSections (k + l) := by
  have h : ∀ x, L.coeff (k + l) (s * t) x = fun z => L.coeff k s x z * L.coeff l t x z := fun x =>
    funext fun z => by simp [coeff, pow_add, div_mul_div_comm]
  refine ⟨⟨fun x p hp => ?_, fun x => h x ▸ (hs.1.2 x).mul (ht.1.2 x)⟩, fun x =>
    h x ▸ (hs.2 x).mul (ht.2 x)⟩
  rw [h, Pi.mul_apply, hs.1.1 x p hp, ht.1.1 x p hp]
  ring

variable [TopologicalSpace P] [CompactSpace P] [T2Space M]

/-- **Embedding** by peak sections and one-jets, for a compact space over the manifold on which the
sections are continuous. -/
theorem eventuallyEmbeds (hproj : Continuous L.proj)
    (hcont : ∀ k : ℕ+, ∀ s ∈ L.holomorphicSections k, Continuous s) (hp : L.HasPeakSections)
    (hj : L.HasOneJets) :
    EventuallyEmbeds L.proj fun k : ℕ+ => (L.holomorphicSections k : Set (P → ℂ)) := by
  have htop : Tendsto (fun k : ℕ+ => (k : ℕ)) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨⟨b + 1, b.succ_pos⟩, fun k hk =>
      (Nat.le_succ b).trans hk⟩
  refine eventuallyEmbeds_of_forall_eventually (fun k s hs => hcont k s hs)
    (fun k l s hs t ht => mul_mem_holomorphicSections hs ht) (fun p => ?_) fun p q => ?_
  · filter_upwards [htop.eventually (hp (L.proj p) _ univ_mem 1 one_pos)] with k ⟨s, hs, hsp⟩
    exact ⟨s, hs, fun h0 => by simpa [h0] using (hsp p).1 rfl⟩
  · by_cases hpq : L.proj p = L.proj q
    · filter_upwards [htop.eventually (hp (L.proj p) _ univ_mem 1 one_pos),
        htop.eventually (hj (L.proj p))] with k ⟨s, hs, hsp⟩ hk
      have h0 : L.coeff k s (L.proj p) (L.chart (L.proj p) (L.proj p)) ≠ 0 := fun h0 => by
        have h1 := (hsp p).1 rfl
        rw [hs.1.1 _ p (L.mem_source _), h0, zero_mul, norm_zero] at h1
        exact zero_ne_one h1
      choose σ hσ hσ0 hσ1 using fun a => hk (ContinuousLinearMap.proj a)
      obtain ⟨V, hV, hVs⟩ := eventually_exists_mul_ne hs h0 hσ hσ0 hσ1
      filter_upwards [(hproj.continuousAt.eventually hV).prod_nhds
        (hproj.continuousAt.eventually (hpq ▸ hV))] with r hr hne
      obtain ⟨a, ha⟩ := hVs r.1 r.2 hr.1 hr.2 hne
      exact exists_section_separating hs (hσ a) ha
    · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
      filter_upwards [htop.eventually (hp _ U (hU.mem_nhds hpU) (1 / 2) (by norm_num)),
        htop.eventually (hp _ V (hV.mem_nhds hqV) (1 / 2) (by norm_num))] with k ⟨s, hs, hsp⟩
        ⟨t, ht, htq⟩
      have h1 : t q * s p ≠ t p * s q := fun h => by
        have h2 := congrArg norm h
        rw [norm_mul, norm_mul, (hsp p).1 rfl, (htq q).1 rfl] at h2
        have h3 := (hsp q).2 fun hq => Set.disjoint_left.1 hUV hq hqV
        have h4 := (htq p).2 fun hp => Set.disjoint_left.1 hUV hpU hp
        nlinarith [norm_nonneg (s q), norm_nonneg (t p)]
      have hs' := hcont k s hs
      have ht' := hcont k t ht
      have h2 : ∀ᶠ r : P × P in 𝓝 (p, q), t r.2 * s r.1 ≠ t r.1 * s r.2 :=
        (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds h1
      filter_upwards [h2] with r hr _
      exact exists_section_separating hs ht hr

end FurtherTheory.Faithful.PositiveLine
