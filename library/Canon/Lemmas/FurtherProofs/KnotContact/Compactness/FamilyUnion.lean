/-
Unions of families of targets.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target

/-!
# Unions of families of targets

The union of countably many families is a family, if members of later and later ones have limits.

## Main result

* `KnotContact.Compactness.IsFamily.union`
-/

open Filter

namespace KnotContact.Compactness

/-- **Unions of families** are families, if members of later and later ones converge to a member of
the first one. -/
theorem IsFamily.union {𝒯₀ : Set Target} {𝒯 : ℕ → Set Target} (h₀ : IsFamily 𝒯₀)
    (h : ∀ n, IsFamily (𝒯 n)) (hlim : ∀ (N : ℕ → ℕ) (T : ℕ → Target), StrictMono N →
      (∀ m, T m ∈ 𝒯 (N m)) → ∃ T' ∈ 𝒯₀, TendstoTarget T T') :
    IsFamily {T | T ∈ 𝒯₀ ∨ ∃ n, T ∈ 𝒯 n} where
  contDiffOn_acs T hT := hT.elim (h₀.contDiffOn_acs T) fun ⟨n, hT⟩ => (h n).contDiffOn_acs T hT
  contDiffOn_weight T hT :=
    hT.elim (h₀.contDiffOn_weight T) fun ⟨n, hT⟩ => (h n).contDiffOn_weight T hT
  apply_apply T hT := hT.elim (h₀.apply_apply T) fun ⟨n, hT⟩ => (h n).apply_apply T hT
  liouvillePairing_pos T hT :=
    hT.elim (h₀.liouvillePairing_pos T) fun ⟨n, hT⟩ => (h n).liouvillePairing_pos T hT
  area_nonneg T hT := hT.elim (h₀.area_nonneg T) fun ⟨n, hT⟩ => (h n).area_nonneg T hT
  scale_mem T hT c hc :=
    hT.imp (h₀.scale_mem T · c hc) fun ⟨n, hT⟩ => ⟨n, (h n).scale_mem T hT c hc⟩
  exists_limit T hT := by
    have hfreq {𝒯' : Set Target} (h' : ∀ S ∈ 𝒯', S ∈ 𝒯₀ ∨ ∃ n, S ∈ 𝒯 n) (hF : IsFamily 𝒯')
        (hT : ∃ᶠ m in atTop, T m ∈ 𝒯') : ∃ T', (T' ∈ 𝒯₀ ∨ ∃ n, T' ∈ 𝒯 n) ∧ ∃ φ : ℕ → ℕ,
          StrictMono φ ∧ TendstoTarget (fun m => T (φ m)) T' := by
      obtain ⟨φ, hφ, hT⟩ := extraction_of_frequently_atTop hT
      obtain ⟨T', hT', ψ, hψ, hlim⟩ := hF.exists_limit _ hT
      exact ⟨T', h' T' hT', fun m => φ (ψ m), hφ.comp hψ, hlim⟩
    by_cases h0 : ∃ᶠ m in atTop, T m ∈ 𝒯₀
    · exact hfreq (fun _ => .inl) h₀ h0
    by_cases h1 : ∃ n, ∃ᶠ m in atTop, T m ∈ 𝒯 n
    · exact h1.elim fun n hn => hfreq (fun _ h => .inr ⟨n, h⟩) (h n) hn
    -- the members are in later and later families
    obtain ⟨φ, hφ, hφT⟩ := extraction_of_eventually_atTop (not_frequently.1 h0)
    choose N hN using fun m => (hT (φ m)).resolve_left (hφT m)
    have h2 : Tendsto N atTop atTop := tendsto_atTop.2 fun n => by
      filter_upwards [hφ.tendsto_atTop.eventually ((eventually_all_finset (Finset.range n)).2
        fun k _ => not_frequently.1 (not_exists.1 h1 k))] with m hm
      by_contra! h3
      exact hm _ (Finset.mem_range.2 h3) (hN m)
    obtain ⟨ψ, hψ, hψN⟩ := strictMono_subseq_of_tendsto_atTop h2
    obtain ⟨T', hT', h3⟩ := hlim _ (fun m => T (φ (ψ m))) hψN fun m => hN (ψ m)
    exact ⟨T', .inl hT', fun m => φ (ψ m), hφ.comp hψ, h3⟩

end KnotContact.Compactness
