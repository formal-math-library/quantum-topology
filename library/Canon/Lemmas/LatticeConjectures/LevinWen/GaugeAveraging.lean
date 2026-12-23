import Canon.Lemmas.Quantum.ErrorCorrection
import Canon.Lemmas.LatticeConjectures.Quantum.SupportEntries
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Averaging over the gauge orbit

A group `K` acts on configurations, with phases, and the states under study are supported on the
admissible configurations and fixed by this monomial action: `ψ (k • c) = phase k c * ψ c`. The
configurations are split into a local part `r c` and the rest `q c`; an operator is local when
its matrix entries vanish between configurations with different rest and depend on the local parts
alone otherwise. Two conditions then make every local operator a scalar on the fixed states:

* two admissible configurations between which the operator has a non-zero entry are joined by a
  local element of `K`, one that keeps the rest and whose phase is read off the local part;
* all local parts of admissible configurations form one orbit of `K`.

For this no property of the phases is needed beyond their absolute value one. When they satisfy
the cocycle identity, an orbit on whose stabiliser they are trivial carries a fixed state.

## Main results

* `exists_inner_apply_eq`: a local operator has the same multiple of the inner product between
  any two fixed states.
* `exists_starProjection_comp_eq`, `exists_starProjection_comp_eq_of_support`: compressed to
  the fixed states, a local operator is a multiple of the projection onto them.
* `exists_ne_zero_fixed`: an orbit with trivial stabiliser phases carries a fixed state.
-/

open scoped ComplexConjugate

namespace LatticeConjectures.GaugeAveraging

variable {C R Q K : Type*} [Fintype C] [Group K]
  {adm : C → Prop} {act : K → C → C} {r : C → R} {q : C → Q}

/-- Summing a weight that is invariant under an action over the configurations with a given local
part gives the same value for every local part in the orbit of an admissible one. -/
theorem sum_fibre_eq [DecidableEq R] [DecidablePred adm]
    (hadm : ∀ k c, adm c → adm (act k c)) (hone : ∀ c, adm c → act 1 c = c)
    (hmul : ∀ a b c, adm c → act (a * b) c = act a (act b c))
    (hr : ∀ k c c', adm c → adm c' → r c = r c' → r (act k c) = r (act k c'))
    (g : C → ℂ) (hg : ∀ k c, adm c → g (act k c) = g c) {c₀ : C} (hc₀ : adm c₀) (k : K) :
    ∑ c with adm c ∧ r c = r c₀, g c = ∑ c with adm c ∧ r c = r (act k c₀), g c := by
  have hleft : ∀ c, adm c → act k⁻¹ (act k c) = c := fun c hc => by
    rw [← hmul _ _ _ hc, inv_mul_cancel, hone c hc]
  have hright : ∀ c, adm c → act k (act k⁻¹ c) = c := fun c hc => by
    rw [← hmul _ _ _ hc, mul_inv_cancel, hone c hc]
  refine Finset.sum_nbij' (fun c => act k c) (fun c => act k⁻¹ c) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hadm k c hc.1, hr k c c₀ hc.1 hc₀ hc.2⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨hadm _ c hc.1, ?_⟩
    rw [hr k⁻¹ c (act k c₀) hc.1 (hadm k c₀ hc₀) hc.2, hleft c₀ hc₀]
  · intro c hc
    exact hleft c (Finset.mem_filter.1 hc).2.1
  · intro c hc
    exact hright c (Finset.mem_filter.1 hc).2.1
  · intro c hc
    exact (hg k c (Finset.mem_filter.1 hc).2.1).symm

omit [Fintype C] in
/-- The product of a conjugate and a value of two states that pick up the same phases under the
action is invariant. -/
theorem conj_mul_act_eq {a b : C → ℂ} {z : ℂ} (hz : ‖z‖ = 1) {c c' : C}
    (ha : a c' = z * a c) (hb : b c' = z * b c) : conj (a c') * b c' = conj (a c) * b c := by
  have h1 : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [ha, hb, map_mul, mul_mul_mul_comm, h1, one_mul]

/-- A weighted sum of a function of the local part is the common weight of the local parts times
the sum over them. -/
theorem sum_mul_comp_eq [DecidableEq R] [DecidablePred adm] {g : C → ℂ}
    (hg : ∀ c, ¬ adm c → g c = 0) {s : ℂ}
    (hs : ∀ ρ ∈ (Finset.univ.filter adm).image r, ∑ c with adm c ∧ r c = ρ, g c = s)
    (w : R → ℂ) : ∑ c, g c * w (r c) = s * ∑ ρ ∈ (Finset.univ.filter adm).image r, w ρ := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter adm))
      (fun c _ hc => by
        rw [hg c (fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), zero_mul]),
    ← Finset.sum_fiberwise_of_maps_to (g := r)
      (fun c hc => Finset.mem_image_of_mem r hc), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [← hs ρ hρ, Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2.2]

/-- A column of a local operator read on a state that is zero off the admissible configurations
runs over those with the same rest and a non-zero entry. -/
theorem sum_mul_ite_eq_sum_filter [DecidableEq Q] [DecidablePred adm] {a : C → ℂ}
    (ha : ∀ c, ¬ adm c → a c = 0) (μ : R → R → ℂ) (c : C)
    [DecidablePred fun c' => μ (r c') (r c) ≠ 0] :
    ∑ c', a c' * (if q c' = q c then μ (r c') (r c) else 0) =
      ∑ c' with adm c' ∧ q c' = q c ∧ μ (r c') (r c) ≠ 0, a c' * μ (r c') (r c) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc' : adm c'
  · by_cases hq : q c' = q c <;> by_cases hμ : μ (r c') (r c) = 0 <;> simp [hc', hq, hμ]
  · simp [hc', ha c' hc']

variable {phase : K → C → ℂ}

/-- A local operator has, between any two states fixed by a monomial action, the same multiple of
their inner product as matrix element, when local elements join admissible configurations with
the same rest and the local parts form one orbit. The operator is given by its entries
`μ (r c') (r c)` between configurations `c' c` with the same rest, all others being zero. -/
theorem exists_inner_apply_eq [Fintype R] [DecidableEq Q] (loc : K → Prop)
    (hadm : ∀ k c, adm c → adm (act k c)) (hone : ∀ c, adm c → act 1 c = c)
    (hmul : ∀ a b c, adm c → act (a * b) c = act a (act b c))
    (hr : ∀ k c c', adm c → adm c' → r c = r c' → r (act k c) = r (act k c'))
    (hrq : ∀ c c', r c = r c' → q c = q c' → c = c')
    (hphase : ∀ k c, adm c → ‖phase k c‖ = 1)
    (hlocq : ∀ k c, loc k → adm c → q (act k c) = q c)
    (hlocphase : ∀ k c c', loc k → adm c → adm c' → r c = r c' → phase k c = phase k c')
    (μ : R → R → ℂ)
    (hmove : ∀ c c', adm c → adm c' → q c' = q c → μ (r c') (r c) ≠ 0 →
      ∃ k, loc k ∧ act k c = c')
    (horbit : ∀ c c', adm c → adm c' → ∃ k, r (act k c) = r c')
    (G : Submodule ℂ (EuclideanSpace ℂ C))
    (hsupp : ∀ ψ ∈ G, ∀ c, ¬ adm c → ψ.ofLp c = 0)
    (hfix : ∀ ψ ∈ G, ∀ k c, adm c → ψ.ofLp (act k c) = phase k c * ψ.ofLp c)
    (O : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ C)
    (hO : ∀ ψ c', (O ψ).ofLp c' =
      ∑ c, (if q c' = q c then μ (r c') (r c) else 0) * ψ.ofLp c) :
    ∃ z : ℂ, ∀ ψ' ∈ G, ∀ ψ ∈ G, inner ℂ ψ' (O ψ) = z * inner ℂ ψ' ψ := by
  classical
  by_cases hne : ∃ c, adm c
  swap
  · refine ⟨0, fun ψ' hψ' ψ _ => ?_⟩
    have h0 : ψ' = 0 := by
      ext c
      exact hsupp ψ' hψ' c fun hc => hne ⟨c, hc⟩
    simp [h0]
  obtain ⟨c₀, hc₀⟩ := hne
  -- the local element that carries one local part to another, and the weight of the pair
  let Joined : R → R → K → Prop := fun ρ ρ' k =>
    loc k ∧ ∃ c, adm c ∧ r c = ρ ∧ r (act k c) = ρ'
  let κ : R → R → K := fun ρ ρ' =>
    if h : ∃ k, Joined ρ ρ' k then h.choose else 1
  let φ : K → R → ℂ := fun k ρ =>
    if h : ∃ c, adm c ∧ r c = ρ then phase k h.choose else 0
  have hφ : ∀ k c, loc k → adm c → φ k (r c) = phase k c := fun k c hk hc => by
    have hex : ∃ c', adm c' ∧ r c' = r c := ⟨c, hc, rfl⟩
    simp only [φ, dif_pos hex]
    exact hlocphase k _ c hk hex.choose_spec.1 hc hex.choose_spec.2
  let f : R → ℂ := fun ρ =>
    ∑ ρ' with (∃ k, Joined ρ ρ' k) ∧ μ ρ' ρ ≠ 0, conj (φ (κ ρ ρ') ρ) * μ ρ' ρ
  -- the local parts of the admissible configurations
  let Rr : Finset R := (Finset.univ.filter adm).image r
  refine ⟨(∑ ρ ∈ Rr, f ρ) / Rr.card, fun ψ' hψ' ψ hψ => ?_⟩
  set g : C → ℂ := fun c => conj (ψ'.ofLp c) * ψ.ofLp c with hgdef
  have hg0 : ∀ c, ¬ adm c → g c = 0 := fun c hc => by simp [hgdef, hsupp ψ hψ c hc]
  have hg : ∀ k c, adm c → g (act k c) = g c := fun k c hc =>
    conj_mul_act_eq (hphase k c hc) (hfix ψ' hψ' k c hc) (hfix ψ hψ k c hc)
  -- the weights of the local parts are all equal
  set s : ℂ := ∑ c with adm c ∧ r c = r c₀, g c with hsdef
  have hs : ∀ ρ ∈ Rr, ∑ c with adm c ∧ r c = ρ, g c = s := by
    intro ρ hρ
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.1 hρ
    obtain ⟨k, hk⟩ := horbit c₀ c₁ hc₀ (Finset.mem_filter.1 hc₁).2
    rw [hsdef, sum_fibre_eq hadm hone hmul hr g hg hc₀ k, hk]
  -- each column of the operator, read on a fixed state
  have hcol : ∀ c, adm c →
      ∑ c', conj (ψ'.ofLp c') * (if q c' = q c then μ (r c') (r c) else 0) =
        conj (ψ'.ofLp c) * f (r c) := by
    intro c hc
    rw [sum_mul_ite_eq_sum_filter (fun c' h => by rw [hsupp ψ' hψ' c' h, map_zero]) μ c,
      Finset.mul_sum]
    refine Finset.sum_bij (fun c' _ => r c') ?_ ?_ ?_ ?_
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      obtain ⟨k, hk, hkc⟩ := hmove c c' hc hc'.1 hc'.2.1 hc'.2.2
      exact ⟨⟨k, hk, c, hc, rfl, by rw [hkc]⟩, hc'.2.2⟩
    · intro a ha b hb hab
      exact hrq a b hab ((Finset.mem_filter.1 ha).2.2.1.trans (Finset.mem_filter.1 hb).2.2.1.symm)
    · intro ρ hρ
      obtain ⟨⟨k, hk, c₁, hc₁, hrc, hkρ⟩, hne⟩ := (Finset.mem_filter.1 hρ).2
      have hrk : r (act k c) = ρ := by rw [hr k c c₁ hc hc₁ hrc.symm, hkρ]
      exact ⟨act k c, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hadm k c hc, hlocq k c hk hc, hrk.symm ▸ hne⟩, hrk⟩
    · intro c' hc'
      obtain ⟨hc'a, hc'q, hc'μ⟩ := (Finset.mem_filter.1 hc').2
      obtain ⟨k₀, hk₀, hk₀c⟩ := hmove c c' hc hc'a hc'q hc'μ
      have hex : ∃ k, Joined (r c) (r c') k := ⟨k₀, hk₀, c, hc, rfl, by rw [hk₀c]⟩
      have hκ : Joined (r c) (r c') (κ (r c) (r c')) := by
        simp only [κ, dif_pos hex]
        exact hex.choose_spec
      obtain ⟨hκloc, c₁, hc₁, hrc₁, hκc₁⟩ := hκ
      have hact : act (κ (r c) (r c')) c = c' :=
        hrq _ _ ((hr _ c c₁ hc hc₁ hrc₁.symm).trans hκc₁)
          ((hlocq _ c hκloc hc).trans hc'q.symm)
      have hval : ψ'.ofLp c' = φ (κ (r c) (r c')) (r c) * ψ'.ofLp c := by
        rw [hφ _ c hκloc hc, ← hfix ψ' hψ' _ c hc, hact]
      rw [hval, map_mul]
      ring
  -- sums over admissible configurations, sorted by their local part
  have hsort : ∀ w : R → ℂ, ∑ c, g c * w (r c) = s * ∑ ρ ∈ Rr, w ρ := sum_mul_comp_eq hg0 hs
  have hO' : inner ℂ ψ' (O ψ) = ∑ c, g c * f (r c) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, hO, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : adm c
    · calc ∑ c', (if q c' = q c then μ (r c') (r c) else 0) * ψ.ofLp c * conj (ψ'.ofLp c')
          = (∑ c', conj (ψ'.ofLp c') * (if q c' = q c then μ (r c') (r c) else 0)) *
              ψ.ofLp c := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = g c * f (r c) := by rw [hcol c hc]; simp only [hgdef]; ring
    · simp [hg0 c hc, hsupp ψ hψ c hc]
  have hI : inner ℂ ψ' ψ = ∑ c, g c * (1 : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, hgdef, mul_one]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcard : (Rr.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
      ⟨r c₀, Finset.mem_image_of_mem r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc₀⟩)⟩)
  rw [hO', hI, hsort f, hsort fun _ => 1, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp

/-- The projection form of `exists_inner_apply_eq`: the orthogonal projection `P` onto the fixed
states satisfies `P O P = z P` for every local operator `O`. -/
theorem exists_starProjection_comp_eq [Fintype R] [DecidableEq Q] (loc : K → Prop)
    (hadm : ∀ k c, adm c → adm (act k c)) (hone : ∀ c, adm c → act 1 c = c)
    (hmul : ∀ a b c, adm c → act (a * b) c = act a (act b c))
    (hr : ∀ k c c', adm c → adm c' → r c = r c' → r (act k c) = r (act k c'))
    (hrq : ∀ c c', r c = r c' → q c = q c' → c = c')
    (hphase : ∀ k c, adm c → ‖phase k c‖ = 1)
    (hlocq : ∀ k c, loc k → adm c → q (act k c) = q c)
    (hlocphase : ∀ k c c', loc k → adm c → adm c' → r c = r c' → phase k c = phase k c')
    (μ : R → R → ℂ)
    (hmove : ∀ c c', adm c → adm c' → q c' = q c → μ (r c') (r c) ≠ 0 →
      ∃ k, loc k ∧ act k c = c')
    (horbit : ∀ c c', adm c → adm c' → ∃ k, r (act k c) = r c')
    (G : Submodule ℂ (EuclideanSpace ℂ C))
    (hsupp : ∀ ψ ∈ G, ∀ c, ¬ adm c → ψ.ofLp c = 0)
    (hfix : ∀ ψ ∈ G, ∀ k c, adm c → ψ.ofLp (act k c) = phase k c * ψ.ofLp c)
    (O : EuclideanSpace ℂ C →L[ℂ] EuclideanSpace ℂ C)
    (hO : ∀ ψ c', (O ψ).ofLp c' =
      ∑ c, (if q c' = q c then μ (r c') (r c) else 0) * ψ.ofLp c) :
    ∃ z : ℂ, G.starProjection ∘L O ∘L G.starProjection = z • G.starProjection := by
  obtain ⟨z, hz⟩ := exists_inner_apply_eq loc hadm hone hmul hr hrq hphase hlocq hlocphase μ
    hmove horbit G hsupp hfix O hO
  exact ⟨z, Quantum.starProjection_mul_mul_eq_smul G O z hz⟩

/-- The form of `exists_starProjection_comp_eq` for a system of sites: the local part is the
restriction to a set `W` of sites, and `O` has support in a subset `A` of `W`, so that only
configurations that agree off `A` have to be joined. -/
theorem exists_starProjection_comp_eq_of_support {X : Type*} [Fintype X] [DecidableEq X]
    {L : X → Type*} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)]
    {adm : (∀ x, L x) → Prop} {act : K → (∀ x, L x) → ∀ x, L x} {phase : K → (∀ x, L x) → ℂ}
    {A W : Set X} (hAW : A ⊆ W) (loc : K → Prop)
    (hadm : ∀ k c, adm c → adm (act k c)) (hone : ∀ c, adm c → act 1 c = c)
    (hmul : ∀ a b c, adm c → act (a * b) c = act a (act b c))
    (hr : ∀ k c c', adm c → adm c' → (∀ i ∈ W, c i = c' i) → ∀ i ∈ W, act k c i = act k c' i)
    (hphase : ∀ k c, adm c → ‖phase k c‖ = 1)
    (hlocq : ∀ k c, loc k → adm c → ∀ i, i ∉ W → act k c i = c i)
    (hlocphase : ∀ k c c', loc k → adm c → adm c' → (∀ i ∈ W, c i = c' i) →
      phase k c = phase k c')
    (hmove : ∀ c c', adm c → adm c' → (∀ i, i ∉ A → c' i = c i) → ∃ k, loc k ∧ act k c = c')
    (horbit : ∀ c c', adm c → adm c' → ∃ k, ∀ i ∈ W, act k c i = c' i)
    (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (hsupp : ∀ ψ ∈ G, ∀ c, ¬ adm c → ψ.ofLp c = 0)
    (hfix : ∀ ψ ∈ G, ∀ k c, adm c → ψ.ofLp (act k c) = phase k c * ψ.ofLp c)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))
    (hO : Quantum.support O ⊆ A) :
    ∃ z : ℂ, G.starProjection ∘L O ∘L G.starProjection = z • G.starProjection := by
  classical
  let r : (∀ x, L x) → ∀ i : W, L i := fun c i => c i
  let q : (∀ x, L x) → ∀ i : {i // i ∉ W}, L i := fun c i => c i
  let e : (∀ x, L x) → (∀ x, L x) → ℂ := fun c' c =>
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O c' c
  -- the entry for a pair of local parts, read at any pair of configurations that show them
  let μ : (∀ i : W, L i) → (∀ i : W, L i) → ℂ := fun ρ' ρ =>
    if h : ∃ c' c, r c' = ρ' ∧ r c = ρ ∧ ∀ i, i ∉ A → c' i = c i then
      e h.choose h.choose_spec.choose
    else 0
  have heq : ∀ c' c, e c' c = if q c' = q c then μ (r c') (r c) else 0 := by
    intro c' c
    by_cases hA : ∀ i, i ∉ A → c' i = c i
    · have hex : ∃ d' d, r d' = r c' ∧ r d = r c ∧ ∀ i, i ∉ A → d' i = d i :=
        ⟨c', c, rfl, rfl, hA⟩
      have hq : q c' = q c := funext fun i => hA i fun hi => i.2 (hAW hi)
      rw [if_pos hq]
      simp only [μ, dif_pos hex]
      obtain ⟨h1, h2, h3⟩ := hex.choose_spec.choose_spec
      exact LatticeConjectures.entry_congr_of_support_subset hO
        (fun i hi => (congrFun h1 ⟨i, hAW hi⟩).symm)
        (fun i hi => (congrFun h2 ⟨i, hAW hi⟩).symm) hA h3
    · push Not at hA
      obtain ⟨i, hiA, hne⟩ := hA
      rw [show e c' c = 0 from LatticeConjectures.entry_eq_zero_of_support_subset hO hiA hne]
      split_ifs with hq
      · simp only [μ]
        rw [dif_neg]
        rintro ⟨d', d, h1, h2, h3⟩
        by_cases hiW : i ∈ W
        · exact hne ((congrFun h1 ⟨i, hiW⟩).symm.trans ((h3 i hiA).trans (congrFun h2 ⟨i, hiW⟩)))
        · exact hne (congrFun hq ⟨i, hiW⟩)
      · rfl
  refine exists_starProjection_comp_eq (r := r) (q := q) loc hadm hone hmul
    (fun k c c' hc hc' h => funext fun i =>
      hr k c c' hc hc' (fun j hj => congrFun h ⟨j, hj⟩) i i.2) ?_ hphase
    (fun k c hk hc => funext fun i => hlocq k c hk hc i i.2)
    (fun k c c' hk hc hc' h => hlocphase k c c' hk hc hc' fun j hj => congrFun h ⟨j, hj⟩)
    μ ?_ ?_ G hsupp hfix O ?_
  · intro c c' h1 h2
    funext i
    by_cases hi : i ∈ W
    · exact congrFun h1 ⟨i, hi⟩
    · exact congrFun h2 ⟨i, hi⟩
  · intro c c' hc hc' hq hμ
    refine hmove c c' hc hc' fun i hiA => ?_
    by_contra hne
    have h0 := LatticeConjectures.entry_eq_zero_of_support_subset hO hiA hne
    replace h0 : e c' c = 0 := h0
    have h1 : e c' c = μ (r c') (r c) := by rw [heq, if_pos hq]
    exact hμ (h1.symm.trans h0)
  · intro c c' hc hc'
    obtain ⟨k, hk⟩ := horbit c c' hc hc'
    exact ⟨k, funext fun i => hk i i.2⟩
  · intro ψ c'
    rw [LatticeConjectures.ofLp_apply_eq_sum_entry]
    exact Finset.sum_congr rfl fun c _ => congrArg (· * ψ.ofLp c) (heq c' c)

omit [Fintype C] in
/-- An orbit with trivial stabiliser phases carries a fixed state: it takes the value
`phase k c₀` at `act k c₀` and vanishes off the orbit. -/
theorem exists_ne_zero_fixed (hone : ∀ c, adm c → act 1 c = c)
    (hmul : ∀ a b c, adm c → act (a * b) c = act a (act b c))
    (hadm : ∀ k c, adm c → adm (act k c))
    (hphase : ∀ k c, adm c → ‖phase k c‖ = 1)
    (hcocycle : ∀ a b c, adm c → phase (a * b) c = phase a (act b c) * phase b c)
    {c₀ : C} (hc₀ : adm c₀) (hstab : ∀ k, act k c₀ = c₀ → phase k c₀ = 1) :
    ∃ ψ : EuclideanSpace ℂ C, ψ ≠ 0 ∧ (∀ c, ¬ adm c → ψ.ofLp c = 0) ∧
      ∀ k c, adm c → ψ.ofLp (act k c) = phase k c * ψ.ofLp c := by
  classical
  let v : C → ℂ := fun c => if h : ∃ k, act k c₀ = c then phase h.choose c₀ else 0
  have hv : ∀ k, v (act k c₀) = phase k c₀ := fun k => by
    have hex : ∃ k', act k' c₀ = act k c₀ := ⟨k, rfl⟩
    simp only [v, dif_pos hex]
    generalize hk' : hex.choose = k'
    have h : act k' c₀ = act k c₀ := hk' ▸ hex.choose_spec
    have hfix : act (k⁻¹ * k') c₀ = c₀ := by
      rw [hmul _ _ _ hc₀, h, ← hmul _ _ _ hc₀, inv_mul_cancel, hone _ hc₀]
    have := hcocycle k (k⁻¹ * k') c₀ hc₀
    rwa [mul_inv_cancel_left, hfix, hstab _ hfix, mul_one] at this
  refine ⟨WithLp.toLp 2 v, ?_, ?_, ?_⟩
  · intro h
    have h1 : v (act 1 c₀) = 0 := congrArg (fun ψ : EuclideanSpace ℂ C => ψ.ofLp (act 1 c₀)) h
    have h2 : ‖phase 1 c₀‖ = 1 := hphase 1 c₀ hc₀
    rw [← hv 1, h1, norm_zero] at h2
    exact zero_ne_one h2
  · intro c hc
    change v c = 0
    simp only [v]
    rw [dif_neg]
    rintro ⟨k, rfl⟩
    exact hc (hadm k c₀ hc₀)
  · intro k c hc
    change v (act k c) = phase k c * v c
    by_cases h : ∃ j, act j c₀ = c
    · obtain ⟨j, rfl⟩ := h
      rw [← hmul _ _ _ hc₀, hv, hv, hcocycle _ _ _ hc₀]
    · have h' : ¬ ∃ j, act j c₀ = act k c := by
        rintro ⟨j, hj⟩
        refine h ⟨k⁻¹ * j, ?_⟩
        rw [hmul _ _ _ hc₀, hj, ← hmul _ _ _ hc, inv_mul_cancel, hone _ hc]
      simp [v, dif_neg h, dif_neg h']

end LatticeConjectures.GaugeAveraging
