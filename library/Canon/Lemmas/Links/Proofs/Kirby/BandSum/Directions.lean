import Canon.Bridge.Proofs.Kirby.BandArcs

/-!
# The directions of the summands of a band sum

A closed curve that follows another one outside an open arc, and avoids this arc, runs along it
everywhere in its direction or everywhere against it.

## Main results

* `Published.Links.BandSum.exists_direction`
-/

noncomputable section

open Set Filter Function Canon Kirby
open scoped Topology ContDiff

namespace Published.Links.BandSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity of a curve in another parameter, up to the ends of an interval. -/
theorem deriv_eq_of_eqOn {C γ : ℝ → E3} (hC : ContDiff ℝ ∞ C) (hγ : ContDiff ℝ ∞ γ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {p q : ℝ} (hpq : p < q) (h : ∀ u ∈ Icc p q, C (ρ u) = γ u) {u : ℝ}
    (hu : u ∈ Icc p q) : deriv γ u = deriv ρ u • deriv C (ρ u) := by
  have hd : UniqueDiffWithinAt ℝ (Icc p q) u := uniqueDiffOn_Icc hpq u hu
  have h₁ : HasDerivWithinAt γ (deriv γ u) (Icc p q) u :=
    (hγ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun u ↦ C (ρ u)) (deriv ρ u • deriv C (ρ u)) (Icc p q) u :=
    ((hC.differentiable (by simp) _).hasDerivAt.scomp u
      (hρ.differentiable (by simp) u).hasDerivAt).hasDerivWithinAt
  exact hd.eq_deriv _ h₁ (h₂.congr (fun v hv ↦ (h v hv).symm) (h u hu).symm)

/-- The velocity of a curve of period one is periodic. -/
theorem deriv_add_int {γ : ℝ → E3} (hp : Periodic γ 1) (t : ℝ) (n : ℤ) :
    deriv γ (t + n) = deriv γ t := by
  rw [← deriv_comp_add_const γ (n : ℝ) t]
  exact congrArg (fun f ↦ deriv f t) (funext fun s ↦ by simpa using hp.int_mul n s)

/-- **The direction of a summand.** Let the closed curve `C` contain the closed curve `γ` outside an
open arc `σ (0, 1)` of `γ` and avoid this arc. Then at all common points the velocity of `C` is a
positive multiple of that of `γ`, or at all common points a negative one. -/
theorem exists_direction {γ C σ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsEmbeddedLoop γ)
    (hC : IsEmbeddedLoop C) (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ y ∈ Icc (0 : ℝ) 1, deriv σ y ≠ 0)
    (hσi : InjOn σ (Icc 0 1)) (hσγ : ∀ y ∈ Icc (0 : ℝ) 1, σ y ∈ range γ)
    (hsub : ∀ t, γ t ∉ σ '' Ioo 0 1 → γ t ∈ range C) (hav : ∀ y ∈ Ioo (0 : ℝ) 1, σ y ∉ range C) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      ∀ s t, C s = γ t → ∃ c : ℝ, 0 < c ∧ deriv C s = c • r • deriv γ t := by
  obtain ⟨τ, sτ, hs, eτ, len⟩ := exists_param_of_mem_range hγ.smooth hγ.periodic hγ.deriv_ne_zero
    hγ.eq_imp hσ zero_lt_one hσd hσi hσγ
  -- the arc between the parameters of the ends
  obtain ⟨lo, hi, hlt, hlen, himg⟩ : ∃ lo hi : ℝ, lo < hi ∧ hi < lo + 1 ∧
      ∀ x, x ∈ Ioo lo hi ↔ ∃ y ∈ Ioo (0 : ℝ) 1, τ y = x := by
    have hcont : ContinuousOn τ (Icc 0 1) := sτ.continuous.continuousOn
    rcases hs with h | h
    · have m := strictMono_of_deriv_pos h
      have h01 := m zero_lt_one
      refine ⟨τ 0, τ 1, h01, by linarith [(abs_lt.1 len).2], fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · exact intermediate_value_Ioo zero_le_one hcont hx
      · rintro ⟨y, hy, rfl⟩
        exact ⟨m hy.1, m hy.2⟩
    · have m := strictAnti_of_deriv_neg h
      have h01 := m zero_lt_one
      refine ⟨τ 1, τ 0, h01, by linarith [(abs_lt.1 len).1], fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · exact intermediate_value_Ioo' zero_le_one hcont hx
      · rintro ⟨y, hy, rfl⟩
        exact ⟨m hy.2, m hy.1⟩
  have hin (x : ℝ) (n : ℤ) (hx : x + n ∈ Ioo lo hi) : γ x ∈ σ '' Ioo 0 1 := by
    obtain ⟨y, hy, e⟩ := (himg _).1 hx
    refine ⟨y, hy, ?_⟩
    rw [← eτ y (Ioo_subset_Icc_self hy), e]
    simpa using hγ.periodic.int_mul n x
  have hout {x : ℝ} (hx : γ x ∈ σ '' Ioo 0 1) : ∃ n : ℤ, x + n ∈ Ioo lo hi := by
    obtain ⟨y, hy, e⟩ := hx
    rw [← eτ y (Ioo_subset_Icc_self hy)] at e
    obtain ⟨n, hn⟩ := hγ.eq_imp _ _ e.symm
    exact ⟨n, (himg _).2 ⟨y, hy, hn⟩⟩
  have hpq : hi < lo + 1 := hlen
  have hmem (u : ℝ) (hu : u ∈ Icc hi (lo + 1)) : γ u ∈ range C := hsub u fun h ↦ by
    obtain ⟨n, hn₁, hn₂⟩ := hout h
    have h₁ : (-1 : ℝ) < n := by linarith [hu.2]
    have h₂ : (n : ℝ) < 0 := by linarith [hu.1]
    have h₁' : (-1 : ℤ) < n := by exact_mod_cast h₁
    have h₂' : n < 0 := by exact_mod_cast h₂
    omega
  have hinj : InjOn γ (Icc hi (lo + 1)) := fun u hu v hv e ↦ by
    obtain ⟨k, hk⟩ := hγ.eq_imp u v e
    have h₁ : (-1 : ℝ) < k := by linarith [hu.2, hv.1]
    have h₂ : (k : ℝ) < 1 := by linarith [hu.1, hv.2]
    have h₁' : (-1 : ℤ) < k := by exact_mod_cast h₁
    have h₂' : k < 1 := by exact_mod_cast h₂
    rw [hk, show k = 0 by omega]
    simp
  obtain ⟨ρ, sρ, hρ, eρ, -⟩ := exists_param_of_mem_range hC.smooth hC.periodic hC.deriv_ne_zero
    hC.eq_imp hγ.smooth hpq (fun u _ ↦ hγ.deriv_ne_zero u) hinj hmem
  have key (s t : ℝ) (e : C s = γ t) : ∃ u, deriv γ t = deriv ρ u • deriv C s := by
    obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℤ, hi ≤ t + n ∧ t + n < hi + 1 :=
      ⟨-⌊t - hi⌋, by push_cast; constructor <;>
        linarith [Int.floor_le (t - hi), Int.lt_floor_add_one (t - hi)]⟩
    have hu : t + n ∈ Icc hi (lo + 1) := by
      refine ⟨hn₁, not_lt.1 fun h ↦ ?_⟩
      obtain ⟨y, hy, e'⟩ := hin t (n - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      exact hav y hy ⟨s, by rw [e, e']⟩
    obtain ⟨m, hm⟩ := hC.eq_imp s (ρ (t + n)) (by
      rw [e, eρ _ hu]
      simpa using (hγ.periodic.int_mul n t).symm)
    refine ⟨t + n, ?_⟩
    rw [← deriv_add_int hγ.periodic t n, deriv_eq_of_eqOn hC.smooth hγ.smooth sρ hpq eρ hu, hm,
      deriv_add_int hC.periodic]
  rcases hρ with h | h
  · refine ⟨1, .inl rfl, fun s t e ↦ ?_⟩
    obtain ⟨u, hu⟩ := key s t e
    refine ⟨(deriv ρ u)⁻¹, inv_pos.2 (h u), ?_⟩
    rw [hu, one_smul, inv_smul_smul₀ (h u).ne']
  · refine ⟨-1, .inr rfl, fun s t e ↦ ?_⟩
    obtain ⟨u, hu⟩ := key s t e
    refine ⟨-(deriv ρ u)⁻¹, neg_pos.2 (inv_lt_zero.2 (h u)), ?_⟩
    rw [hu, neg_one_smul, neg_smul_neg, inv_smul_smul₀ (h u).ne]

end Published.Links.BandSum
