/-
Generic combinations of finitely many directions, by induction over the dimension.
-/
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Generic combinations of directions

An equation is perturbed by finite linear combinations of given directions.  Solutions of one
dimension have limits if the equation is onto at all solutions of smaller dimension.  So there is a
perturbation at which the equation is onto at all solutions of bounded dimension.

## Main result

* `FurtherProofs.exists_forall_of_limits`
-/

open scoped Topology
open Filter

namespace FurtherProofs

/-- **Combinations of finitely many directions.**  The set `s π j` consists of the solutions of
dimension at most `j` for the perturbation `π`, and `o π S x` says that the equation is onto at the
solution `x` together with the directions in `S`.  If it is onto for small dimensions, the solutions
of the next dimension have limits, and it is onto near the limit with the directions which suffice
at the limit.  Then for some perturbation the equation is onto at all solutions. -/
theorem exists_forall_of_limits {𝒟 X : Type} {p : (𝒟 →₀ ℝ) → Prop} {s : (𝒟 →₀ ℝ) → ℤ → Set X}
    {o : (𝒟 →₀ ℝ) → Finset 𝒟 → X → Prop} {S₀ : Finset 𝒟} {j₀ j₁ : ℤ} (h0 : p 0)
    (hp : ∀ π, p π → ∀ S : Finset 𝒟, ∃ ε > 0, ∀ c : 𝒟 →₀ ℝ, c.support ⊆ S → (∀ D, |c D| < ε) →
      p (π + c))
    (hs : ∀ π, Monotone (s π)) (hs0 : s 0 j₀ = ∅) (ho : ∀ π x, Monotone fun S => o π S x)
    (hd : ∀ π, p π → ∀ x ∈ s π j₁, ∃ S, o π S x)
    (hg : ∀ π, p π → ∀ S : Finset 𝒟, ∀ ε > 0, ∃ c : 𝒟 →₀ ℝ, c.support ⊆ S ∧ (∀ D, |c D| < ε) ∧
      ∀ x ∈ s (π + c) j₁, o (π + c) S x → o (π + c) ∅ x)
    (hl : ∀ π, p π → ∀ j, j₀ < j → j ≤ j₁ → (∀ x ∈ s π (j - 1), o π ∅ x) → ∀ S, S₀ ⊆ S →
      ∀ {ι : Type} (l : Ultrafilter ι) {ρ : ι → ℝ} {c : ι → 𝒟 →₀ ℝ} {x : ι → X}, Tendsto ρ l atTop →
        (∀ i, (c i).support ⊆ S) → (∀ D, Tendsto (fun i => c i D) l (𝓝 0)) →
          (∀ i, x i ∈ s (π + c i) j) →
            ∃ y ∈ s π j, ∀ T, S ⊆ T → o π T y → ∀ᶠ i in l, o (π + c i) T (x i)) :
    ∃ π, p π ∧ ∀ x ∈ s π j₁, o π ∅ x := by
  classical
  suffices key : ∀ j, j₀ ≤ j → j ≤ j₁ → ∃ π, p π ∧ ∀ x ∈ s π j, o π ∅ x by
    rcases le_total j₀ j₁ with h | h
    · exact key j₁ h le_rfl
    · exact ⟨0, h0, fun x hx => absurd (hs 0 h hx) (hs0 ▸ Set.notMem_empty x)⟩
  refine Int.leInduction (fun _ => ⟨0, h0, fun x hx => absurd hx (hs0 ▸ Set.notMem_empty x)⟩)
    fun j hj₀ ih hj => ?_
  obtain ⟨π, hπ, hx⟩ := ih (by linarith)
  replace hl := hl π hπ (j + 1) (Int.lt_add_one_of_le hj₀) hj (by rwa [add_sub_cancel_right])
  -- finitely many directions suffice at all solutions
  obtain ⟨S, hS, hSx⟩ : ∃ S, S₀ ⊆ S ∧ ∀ x ∈ s π (j + 1), o π S x := by
    by_contra! h
    choose x hx hxo using fun S : Finset 𝒟 => h (S ∪ S₀) Finset.subset_union_right
    obtain ⟨y, hy, hyo⟩ := hl S₀ subset_rfl (Ultrafilter.of (atTop : Filter (Finset 𝒟 × ℕ)))
      (ρ := fun i => i.2) (c := fun _ => 0) (x := fun i => x i.1)
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_snd.mono_left (prod_atTop_atTop_eq (α := Finset 𝒟)).ge).mono_left
          (Ultrafilter.of_le _))) (by simp) (by simp) (by simpa using hx)
    obtain ⟨T, hT⟩ := hd π hπ y (hs π hj hy)
    have h1 := hyo (T ∪ S₀) Finset.subset_union_right (ho π y Finset.subset_union_left hT)
    have h2 := (eventually_ge_atTop ((T, 0) : Finset 𝒟 × ℕ)).filter_mono (Ultrafilter.of_le _)
    obtain ⟨i, h3, h4⟩ := (h1.and h2).exists
    rw [add_zero] at h3
    exact hxo i.1 (ho π _ (Finset.union_subset_union_left h4.1) h3)
  -- they suffice for small combinations
  obtain ⟨ε, hε, hc⟩ : ∃ ε > 0, ∀ c : 𝒟 →₀ ℝ, c.support ⊆ S → (∀ D, |c D| < ε) →
      ∀ x ∈ s (π + c) (j + 1), o (π + c) S x := by
    by_contra! h
    choose c hcS hc x hx hxo using fun n : ℕ => h (1 / (n + 1 : ℝ)) Nat.one_div_pos_of_nat
    have hle := Ultrafilter.of_le (atTop : Filter ℕ)
    have hc0 (D : 𝒟) : Tendsto (fun n => c n D) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero (fun n => abs_nonneg _)
        (fun n => (hc n D).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨y, hy, hyo⟩ := hl S hS (Ultrafilter.of (atTop : Filter ℕ))
      (tendsto_natCast_atTop_atTop.mono_left hle) hcS (fun D => (hc0 D).mono_left hle) hx
    obtain ⟨n, hn⟩ := (hyo S subset_rfl (hSx y hy)).exists
    exact hxo n hn
  obtain ⟨ε', hε', hc'⟩ := hp π hπ S
  obtain ⟨c, hcS, hcε, hco⟩ := hg π hπ S (min ε ε') (lt_min hε hε')
  exact ⟨π + c, hc' c hcS fun D => (hcε D).trans_le (min_le_right _ _), fun x hx =>
    hco x (hs _ hj hx) (hc c hcS (fun D => (hcε D).trans_le (min_le_left _ _)) x hx)⟩

end FurtherProofs
