/-
The topological recursion on the projective line does not depend on the coordinate.
-/
import Canon.Lemmas.TopologicalRecursion.Reparametrise

/-!
# Change of the coordinate in the topological recursion

The invariants of a spectral curve of genus zero are written in an affine coordinate `s` of the
projective line.  In another coordinate, related to the first by a Möbius map `m`, the invariants
of the curve are `ω (m p₀, …) m'(p₀) ⋯`, as long as no ramification point lies at infinity in one
of the two coordinates.

## Main results

* `FurtherNotions.Recursion.meromorphicAt_integrand`: the integrand of the recursion is meromorphic.
* `FurtherNotions.Recursion.apply_mobius`: the invariants in two coordinates.
-/

noncomputable section

namespace FurtherNotions.Recursion

open Filter Metric TopologicalRecursion
open scoped Topology

/-! ### Möbius maps -/

/-- The Möbius map `s ↦ (α s + β) / (γ s + δ)`. -/
def mobius (α β γ δ s : ℂ) : ℂ := (α * s + β) / (γ * s + δ)

variable {α β γ δ : ℂ}

/-- The derivative of a Möbius map. -/
theorem hasDerivAt_mobius {s : ℂ} (hs : γ * s + δ ≠ 0) :
    HasDerivAt (mobius α β γ δ) ((α * δ - β * γ) / (γ * s + δ) ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℂ => α * s + β) α s := by
    simpa using ((hasDerivAt_id s).const_mul α).add_const β
  have h2 : HasDerivAt (fun s : ℂ => γ * s + δ) γ s := by
    simpa using ((hasDerivAt_id s).const_mul γ).add_const δ
  refine (h1.fun_div h2 hs).congr_deriv ?_
  congr 1
  ring

/-- The difference of two values of a Möbius map. -/
theorem mobius_sub {s t : ℂ} (hs : γ * s + δ ≠ 0) (ht : γ * t + δ ≠ 0) :
    mobius α β γ δ s - mobius α β γ δ t =
      (α * δ - β * γ) * (s - t) / ((γ * s + δ) * (γ * t + δ)) := by
  rw [mobius, mobius, div_sub_div _ _ hs ht]
  congr 1
  ring

/-- A Möbius map is analytic off its pole. -/
theorem analyticAt_mobius {s : ℂ} (hs : γ * s + δ ≠ 0) : AnalyticAt ℂ (mobius α β γ δ) s := by
  unfold mobius
  fun_prop (disch := exact hs)

/-- The integral of `du / (p - u)²` between two points in another coordinate. -/
theorem inv_mobius_sub (hdet : α * δ - β * γ ≠ 0) {p z w : ℂ} (hp : γ * p + δ ≠ 0)
    (hz : γ * z + δ ≠ 0) (hw : γ * w + δ ≠ 0) (hpz : p ≠ z) (hpw : p ≠ w) :
    1 / (p - w) - 1 / (p - z) = deriv (mobius α β γ δ) p *
      (1 / (mobius α β γ δ p - mobius α β γ δ w) - 1 / (mobius α β γ δ p - mobius α β γ δ z)) := by
  have h1 : p - z ≠ 0 := sub_ne_zero.2 hpz
  have h2 : p - w ≠ 0 := sub_ne_zero.2 hpw
  have key : (γ * w + δ) * (p - z) - (γ * z + δ) * (p - w) = (w - z) * (γ * p + δ) := by ring
  rw [(hasDerivAt_mobius hp).deriv, mobius_sub hp hw, mobius_sub hp hz]
  generalize γ * p + δ = u at *
  generalize γ * w + δ = v at *
  generalize γ * z + δ = t at *
  generalize α * δ - β * γ = d at *
  field_simp
  linear_combination -key

/-! ### The difference of `y` in another coordinate -/

/-- The difference of values of a primitive in another coordinate. -/
theorem eventually_valueDiff_comp {f f' ψ : ℂ → ℂ} {b : ℂ} (hψ : AnalyticAt ℂ ψ b)
    (hf : AnalyticAt ℂ f (ψ b)) (hf' : ∀ᶠ z in 𝓝 b, f' z = f (ψ z) * deriv ψ z) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (b, b), valueDiff f' x.1 x.2 = valueDiff f (ψ x.1) (ψ x.2) := by
  have hfan : AnalyticAt ℂ f' b :=
    ((hf.fun_comp hψ).fun_mul hψ.deriv).congr (hf'.mono fun _ h => h.symm)
  obtain ⟨G, hG, hGd, hGe⟩ := exists_valueDiff_eq_sub hf
  obtain ⟨G', hG', hGd', hGe'⟩ := exists_valueDiff_eq_sub hfan
  have hlim : Tendsto ψ (𝓝 b) (𝓝 (ψ b)) := hψ.continuousAt.tendsto
  have hd : ∀ᶠ z in 𝓝 b, HasDerivAt (fun u => G' u - G (ψ u)) 0 z := by
    filter_upwards [hG'.eventually_analyticAt, hlim.eventually hG.eventually_analyticAt,
      hψ.eventually_analyticAt, hGd', hlim.eventually hGd, hf'] with z h1 h2 h3 h4 h5 h6
    have h := h1.differentiableAt.hasDerivAt.fun_sub
      (h2.differentiableAt.hasDerivAt.comp z h3.differentiableAt.hasDerivAt)
    rwa [h4, h5, h6, sub_self] at h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hd
  have hpair : Tendsto (fun x : ℂ × ℂ => (ψ x.1, ψ x.2)) (𝓝 (b, b)) (𝓝 (ψ b, ψ b)) := by
    rw [nhds_prod_eq]
    exact (hlim.comp tendsto_fst).prodMk_nhds (hlim.comp tendsto_snd)
  filter_upwards [hGe', hpair.eventually hGe, (isOpen_ball.prod isOpen_ball).mem_nhds
    (⟨mem_ball_self hε, mem_ball_self hε⟩ : (b, b) ∈ ball b ε ×ˢ ball b ε)] with x h1 h2 h3
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball b ε).isPreconnected
    (fun u hu => (hb (mem_ball.1 hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => (hb (mem_ball.1 hu)).deriv) h3.1 h3.2
  rw [h1, h2]
  linear_combination this

/-! ### The bracket in another coordinate -/

/-- The bracket of differentials in another coordinate. -/
theorem bracket_comp (ω : ℕ → (m : ℕ) → (Fin m → ℂ) → ℂ) (c ψ : ℂ → ℂ) (g : ℕ) {n : ℕ}
    (p : Fin n → ℂ) (z w : ℂ) :
    bracket (fun g m q => (∏ i, c (q i)) * ω g m (ψ ∘ q)) g p z w =
      c z * c w * (∏ i, c (p i)) * bracket ω g (ψ ∘ p) (ψ z) (ψ w) := by
  classical
  have hJ : ∀ J : Finset (Fin n), ∏ i, c (subTuple p J i) = ∏ i ∈ J, c (p i) := fun J => by
    rw [← Finset.prod_coe_sort J fun i => c (p i)]
    exact Fintype.prod_equiv (J.orderIsoOfFin rfl).toEquiv _ _ fun i => rfl
  unfold bracket
  rw [mul_add, Finset.mul_sum]
  congr 1
  · split_ifs with hg
    · rw [mul_zero]
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons]
      ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs
    · rw [mul_zero]
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.comp_cons, hJ]
      rw [← Finset.prod_mul_prod_compl J fun i => c (p i)]
      simp only [subTuple, Function.comp_assoc]
      ring

/-! ### The invariants in two coordinates -/

variable {dx dy dx' dy' : ℂ → ℂ} {R R' : Finset ℂ} {σ σ' : ℂ → ℂ → ℂ}
  {ω ω' : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- The integrand of the recursion is meromorphic at the ramification points. -/
theorem meromorphicAt_integrand (h : IsGenusZeroInvariants dx dy R σ ω) {a : ℂ} (ha : a ∈ R)
    (g : ℕ) {n : ℕ} {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ R) :
    MeromorphicAt (fun z => kernel dx dy (p 0) z (σ a z) * deriv (σ a) z *
      bracket ω g (Fin.tail p) z (σ a z)) a := by
  have hdx : ∀ a ∈ R, AnalyticAt ℂ dx a := fun a ha => ((h.1.1 a).1 ha).1
  have hdy : ∀ a ∈ R, AnalyticAt ℂ dy a := fun a ha => (h.1.2.1 a ha).1
  have hpt := isGenusZeroInvariants_pointInvariant hdx hdy h.2.1 h.1.1
    (fun a ha => (h.1.2.1 a ha).2) h.1.2.2
  refine (meromorphicAt_testIntegrand hdx hdy h.2.1 ha g (isAdmissible_pointTest hp)).congr ?_
  have hlim : Tendsto (σ a) (𝓝 a) (𝓝 a) := by
    have := (h.2.1 a ha).2.1.continuousAt.tendsto
    rwa [(h.2.1 a ha).1] at this
  have hne : ∀ᶠ z in 𝓝 a, ∀ i, z ≠ Fin.tail p i :=
    eventually_all.2 fun i => eventually_ne_nhds fun e =>
        hp i.succ (show Fin.tail p i ∈ R from e ▸ ha)
  filter_upwards [(h.2.1 a ha).eventually_notMem R, (h.2.1 a ha).eventually_ne,
    mem_nhdsWithin_of_mem_nhds (hne.and (hlim.eventually hne))] with z hz hne' hzp
  have hb : bracket ω g (Fin.tail p) z (σ a z) =
      bracket (pointInvariant dx dy R σ) g (Fin.tail p) z (σ a z) :=
    bracket_eq_bracket (R := (R : Set ℂ)) (fun g' n' h1 _ q hq hq' =>
      h.apply_eq hpt (fun _ _ => EventuallyEq.rfl) g' n' h1 q hq fun _ => hq') (fun i => hp _)
      hz.1 hz.2 hne'.1.symm hzp.1 hzp.2
  rw [hb, bracket_pointInvariant]
  have htail : Fin.tail (pointTest ∘ p) = pointTest ∘ Fin.tail p := rfl
  simp only [testIntegrand, kernel, Function.comp_apply, htail]
  simp [pointTest]

/-- The conjugation of the sheets in another coordinate. -/
theorem eventually_conj_comp {s s' ψ : ℂ → ℂ} {b : ℂ} (hψ : AnalyticAt ℂ ψ b)
    (hψ' : deriv ψ b ≠ 0) (hdx : ∀ᶠ z in 𝓝 b, dx' z = dx (ψ z) * deriv ψ z)
    (hs : IsDeckInvolution dx (ψ b) s) (hs' : IsDeckInvolution dx' b s') :
    ∀ᶠ z in 𝓝 b, s (ψ z) = ψ (s' z) := by
  obtain ⟨φ, hφ, hφb, hφ', hl, hr⟩ := exists_localInverse hψ hψ'
  have hlim : Tendsto ψ (𝓝 b) (𝓝 (ψ b)) := hψ.continuousAt.tendsto
  have hlimφ : Tendsto φ (𝓝 (ψ b)) (𝓝 b) := by
    have := hφ.continuousAt.tendsto
    rwa [hφb] at this
  have hlims : Tendsto s' (𝓝 b) (𝓝 b) := by
    have := hs'.2.1.continuousAt.tendsto
    rwa [hs'.1] at this
  have hd : ∀ᶠ t in 𝓝 (ψ b), HasDerivAt (fun t => ψ (s' (φ t)))
      (deriv ψ (s' (φ t)) * (deriv s' (φ t) * deriv φ t)) t := by
    filter_upwards [(hlims.comp hlimφ).eventually hψ.eventually_analyticAt,
      hlimφ.eventually hs'.2.1.eventually_analyticAt, hφ.eventually_analyticAt] with t h1 h2 h3
    exact h1.differentiableAt.hasDerivAt.comp t
      (h2.differentiableAt.hasDerivAt.comp t h3.differentiableAt.hasDerivAt)
  have hone : ∀ᶠ t in 𝓝 (ψ b), deriv ψ (φ t) * deriv φ t = 1 := by
    filter_upwards [hr.eventually_nhds, hlimφ.eventually hψ.eventually_analyticAt,
      hφ.eventually_analyticAt] with t h1 h2 h3
    have h := h2.differentiableAt.hasDerivAt.comp t h3.differentiableAt.hasDerivAt
    exact h.unique ((hasDerivAt_id t).congr_of_eventuallyEq h1)
  have key : IsDeckInvolution dx (ψ b) fun t => ψ (s' (φ t)) := by
    have h2 : AnalyticAt ℂ (fun t => s' (φ t)) (ψ b) :=
      AnalyticAt.fun_comp (by rw [hφb]; exact hs'.2.1) hφ
    refine ⟨by beta_reduce; rw [hφb, hs'.1],
      AnalyticAt.fun_comp (by rw [hφb, hs'.1]; exact hψ) h2, ?_, ?_, hs.2.2.2.2⟩
    · rw [hd.self_of_nhds.deriv, hφb, hs'.1, hs'.2.2.1, hφ']
      field_simp
    · filter_upwards [hd, hone, hr, hlimφ.eventually hdx, hlimφ.eventually hs'.2.2.2.1,
        (hlims.comp hlimφ).eventually hdx] with t h1 h2 h3 h4 h5 h6
      rw [Function.comp_apply] at h6
      rw [h1.deriv]
      rw [h6, h4, h3] at h5
      linear_combination deriv φ t * h5 + dx t * h2
  filter_upwards [hlim.eventually (key.eventually_eq hs), hl] with z h1 h2
  rw [h1, h2]

/-- **The invariants in two coordinates** of the projective line, related by a Möbius map `m`: the
differential of the first is the pullback by `m` of the differential of the second, if no
ramification point lies at infinity in one of the coordinates. -/
theorem apply_mobius (h : IsGenusZeroInvariants dx dy R σ ω)
    (h' : IsGenusZeroInvariants dx' dy' R' σ' ω') (hdet : α * δ - β * γ ≠ 0)
    (hdx : ∀ s, γ * s + δ ≠ 0 → dx' s = dx (mobius α β γ δ s) * deriv (mobius α β γ δ) s)
    (hdy : ∀ s, γ * s + δ ≠ 0 → dy' s = dy (mobius α β γ δ s) * deriv (mobius α β γ δ) s)
    (hR : ∀ a ∈ R, α - γ * a ≠ 0) (hR' : ∀ a ∈ R', γ * a + δ ≠ 0) (g n : ℕ)
    (hgn : 1 ≤ 2 * g + n) (p : Fin (n + 1) → ℂ) (hp : ∀ i, p i ∉ R') (hpole : ∀ i, γ * p i + δ ≠ 0)
    (hd : 2 * g + n = 1 → ∀ i : Fin n, p 0 ≠ p i.succ) :
    ω' g (n + 1) p =
      (∏ i, deriv (mobius α β γ δ) (p i)) * ω g (n + 1) (mobius α β γ δ ∘ p) := by
  set m := mobius α β γ δ with hm
  have hm' : ∀ s, γ * s + δ ≠ 0 → deriv m s ≠ 0 := fun s hs => by
    rw [(hasDerivAt_mobius hs).deriv]
    exact div_ne_zero hdet (pow_ne_zero 2 hs)
  have hinj : ∀ s t, γ * s + δ ≠ 0 → γ * t + δ ≠ 0 → m s = m t → s = t := fun s t hs ht e => by
    have := mobius_sub (α := α) (β := β) hs ht
    rw [← hm, e, sub_self, eq_comm, div_eq_zero_iff,
      or_iff_left (mul_ne_zero hs ht), mul_eq_zero, or_iff_right hdet] at this
    exact sub_eq_zero.1 this
  have hnear : ∀ s, γ * s + δ ≠ 0 → ∀ᶠ z in 𝓝 s, γ * z + δ ≠ 0 := fun s hs =>
    (show ContinuousAt (fun z : ℂ => γ * z + δ) s by fun_prop).eventually_ne hs
  have hmem : ∀ s, γ * s + δ ≠ 0 → (s ∈ R' ↔ m s ∈ R) := fun s hs => by
    have hψ := analyticAt_mobius (α := α) (β := β) hs
    rw [h.1.1, h'.1.1, hdx s hs, mul_eq_zero, or_iff_left (hm' s hs)]
    refine and_congr_left fun _ => ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨φ, hφ, hφb, -, -, hr⟩ := exists_localInverse hψ (hm' s hs)
      have hlimφ : Tendsto φ (𝓝 (m s)) (𝓝 s) := by
        have := hφ.continuousAt.tendsto
        rwa [hφb] at this
      refine ((AnalyticAt.fun_comp (by rwa [hφb]) hφ).fun_div
        (AnalyticAt.fun_comp (g := deriv m) (by rw [hφb]; exact hψ.deriv) hφ)
          (by rw [hφb]; exact hm' s hs)).congr ?_
      filter_upwards [hr, hlimφ.eventually (hnear s hs)] with t h1 h2
      rw [hdx _ h2, mul_div_cancel_right₀ _ (hm' _ h2)]
      exact congrArg dx h1
    · exact ((ha.fun_comp hψ).fun_mul hψ.deriv).congr
        ((hnear s hs).mono fun z hz => (hdx z hz).symm)
  have himage : R'.image m = R := by
    ext a
    rw [Finset.mem_image]
    refine ⟨?_, fun ha => ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact (hmem s (hR' s hs)).1 hs
    · have h1 := hR a ha
      have h2 : γ * ((δ * a - β) / (α - γ * a)) + δ = (α * δ - β * γ) / (α - γ * a) := by
        field_simp
        ring
      have h3 : γ * ((δ * a - β) / (α - γ * a)) + δ ≠ 0 := by
        rw [h2]
        exact div_ne_zero hdet h1
      have h5 : α * ((δ * a - β) / (α - γ * a)) + β = a * (α * δ - β * γ) / (α - γ * a) := by
        rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
        ring
      have h4 : m ((δ * a - β) / (α - γ * a)) = a := by
        rw [hm, mobius, h2, h5, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ hdet]
      exact ⟨_, (hmem _ h3).2 (h4.symm ▸ ha), h4⟩
  induction hL : 2 * g + n using Nat.strong_induction_on generalizing g n with
  | _ L ih =>
  rcases Nat.lt_or_ge L 2 with hlt | hge
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 1 := by omega
    have h01 : p 0 ≠ p 1 := hd (by omega) 0
    have h1 : p 0 - p 1 ≠ 0 := sub_ne_zero.2 h01
    rw [h'.2.2.1 p h01, h.2.2.1 _ fun e => h01 (hinj _ _ (hpole 0) (hpole 1) e)]
    have hprod : ∏ i, deriv m (p i) = deriv m (p 0) * deriv m (p 1) := Fin.prod_univ_two _
    rw [hprod, Function.comp_apply, Function.comp_apply, hm, (hasDerivAt_mobius (hpole 0)).deriv,
      (hasDerivAt_mobius (hpole 1)).deriv, mobius_sub (hpole 0) (hpole 1)]
    have h2 := hpole 0
    have h3 := hpole 1
    generalize γ * p 0 + δ = u at *
    generalize γ * p 1 + δ = v at *
    generalize α * δ - β * γ = d at *
    field_simp
  have hpR : ∀ i, (m ∘ p) i ∉ R := fun i hi => hp i ((hmem _ (hpole i)).2 hi)
  obtain ⟨v, hv, hval⟩ := h.2.2.2 g n (by omega) (m ∘ p) hpR
  obtain ⟨v', hv', hval'⟩ := h'.2.2.2 g n (by omega) p hp
  rw [hval, hval', Finset.mul_sum, ← himage, Finset.sum_image fun s hs t ht e =>
    hinj s t (hR' s hs) (hR' t ht) e]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hγ := hR' a ha
  have ha' : m a ∈ R := (hmem a hγ).1 ha
  have hψ := analyticAt_mobius (α := α) (β := β) hγ
  have hmer := meromorphicAt_integrand h ha' g hpR
  rw [(hv _ ha').unique (hasResidue_residue hmer), ← residue_comp_mul_deriv hψ rfl (hm' a hγ) hmer]
  have hres := (hasResidue_residue ((hmer.comp_analyticAt hψ).mul
    hψ.deriv.meromorphicAt)).const_mul (∏ i, deriv m (p i))
  refine (hv' a ha).unique (hres.congr ?_)
  have hs := h.2.1 _ ha'
  have hs' := h'.2.1 a ha
  have hdxa : ∀ᶠ z in 𝓝 a, dx' z = dx (m z) * deriv m z := (hnear a hγ).mono fun z hz => hdx z hz
  have hdya : ∀ᶠ z in 𝓝 a, dy' z = dy (m z) * deriv m z := (hnear a hγ).mono fun z hz => hdy z hz
  have hconj := eventually_conj_comp hψ (hm' a hγ) hdxa hs hs'
  have hlims : Tendsto (σ' a) (𝓝 a) (𝓝 a) := by
    have := hs'.2.1.continuousAt.tendsto
    rwa [hs'.1] at this
  have hlim : Tendsto m (𝓝 a) (𝓝 (m a)) := hψ.continuousAt.tendsto
  have hne : ∀ᶠ z in 𝓝 a, ∀ i, z ≠ p i := eventually_all.2 fun i => eventually_ne_nhds fun e =>
    hp i (show p i ∈ R' from e ▸ ha)
  have hderiv : ∀ᶠ z in 𝓝 a, deriv (σ (m a)) (m z) * deriv m z =
      deriv m (σ' a z) * deriv (σ' a) z := by
    filter_upwards [hconj.eventually_nhds, hlim.eventually hs.2.1.eventually_analyticAt,
      hs'.2.1.eventually_analyticAt, hψ.eventually_analyticAt,
      hlims.eventually hψ.eventually_analyticAt] with z h1 h2 h3 h4 h5
    exact (h2.differentiableAt.hasDerivAt.comp z h4.differentiableAt.hasDerivAt).unique
      ((h5.differentiableAt.hasDerivAt.comp z h3.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        h1)
  have hdiff := (tendsto_id.prodMk_nhds hlims).eventually
    (eventually_valueDiff_comp hψ (h.1.2.1 _ ha').1 hdya)
  filter_upwards [hs'.eventually_notMem R', hs'.eventually_ne,
    mem_nhdsWithin_of_mem_nhds (hne.and (hlims.eventually hne)),
    mem_nhdsWithin_of_mem_nhds (hconj.and hderiv), mem_nhdsWithin_of_mem_nhds hdiff,
    mem_nhdsWithin_of_mem_nhds ((hnear a hγ).and (hlims.eventually (hnear a hγ)))]
    with z hz hne' hzp ⟨hc, hcd⟩ hV ⟨hγz, hγw⟩
  have hb : bracket ω' g (Fin.tail p) z (σ' a z) =
      bracket (fun g k q => (∏ i, deriv m (q i)) * ω g k (m ∘ q)) g (Fin.tail p) z (σ' a z) :=
    bracket_eq_bracket (R := {s | s ∈ R' ∨ γ * s + δ = 0}) (fun g' n' h1 h2 q hq hq' =>
      ih (2 * g' + n') (by omega) g' n' h1 q (fun i e => hq i (Or.inl e))
        (fun i e => hq i (Or.inr e)) (fun _ => hq') rfl)
      (fun i e => e.elim (hp _) (hpole _)) (fun e => e.elim hz.1 hγz) (fun e => e.elim hz.2 hγw)
      hne'.1.symm (fun i => hzp.1 _) fun i => hzp.2 _
  have hk := inv_mobius_sub (α := α) (β := β) hdet (hpole 0) hγz hγw (hzp.1 0).symm (hzp.2 0).symm
  simp only [id] at hV
  have htail : Fin.tail (m ∘ p) = m ∘ Fin.tail p := rfl
  have hprod : ∏ i, deriv m (p i) = deriv m (p 0) * ∏ i, deriv m (Fin.tail p i) :=
    Fin.prod_univ_succ _
  have h1 := hm' z hγz
  have h2 := hm' _ hγw
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hb, bracket_comp, htail, hc, hprod, kernel, kernel, hk, hV, hdx z hγz,
    show deriv (σ' a) z = deriv (σ (m a)) (m z) * deriv m z / deriv m (σ' a z) by
      rw [hcd, mul_div_cancel_left₀ _ h2]]
  rw [← hm]
  field_simp

end FurtherNotions.Recursion
