import Canon.Lemmas.RingTheory.GradedCompletionFiltration

/-!
# Extension of homomorphisms to series

A homomorphism from a group to the units of a graded completion whose values have the constant term
`1` is congruent to `1` up to the degree `k` on the term of index `k` of the lower central series.
So it extends along every homomorphism of groups that is bijective modulo each term of the lower
central series, as Stallings' theorem gives it for the meridians of a string link.

## Main results

* `FurtherNotions.BracketedIntegral.exists_extension`: the extension.
-/

namespace FurtherNotions.BracketedIntegral

open GradedCompletion

variable {F G R A : Type*} [Group F] [Group G] [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- **Extension to series.** Let `m : F → G` be a homomorphism of groups that is bijective modulo
each term of the lower central series. Then every homomorphism from `F` to the units of a graded
completion whose values have the constant term `1` comes from one of `G`. -/
theorem exists_extension {m : F →* G}
    (hs : ∀ k g, ∃ x, (m x)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries k)
    (hi : ∀ k x, m x ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      x ∈ (⊤ : Subgroup F).lowerCentralSeries k)
    {φ : F →* (GradedCompletion 𝒜)ˣ} (hφ : ∀ x, component 𝒜 0 (φ x : GradedCompletion 𝒜) = 1) :
    ∃ ρ : G →* (GradedCompletion 𝒜)ˣ,
      (∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) ∧ ρ.comp m = φ := by
  choose w hw using hs
  -- two elements with the same image modulo a term have the same first terms
  have key : ∀ {k n : ℕ} {x y : F} {g : G}, n ≤ k →
      (m x)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      (m y)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      component 𝒜 n (φ x : GradedCompletion 𝒜) = component 𝒜 n (φ y : GradedCompletion 𝒜) := by
    intro k n x y g hn hx hy
    have h1 : x⁻¹ * y ∈ (⊤ : Subgroup F).lowerCentralSeries k := hi k _ (by
      have h := mul_mem hx (inv_mem hy)
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul] at h)
    have h2 : (φ y : GradedCompletion 𝒜) - φ x =
        φ x * ((φ (x⁻¹ * y) : GradedCompletion 𝒜) - 1) := by
      rw [mul_sub, ← Units.val_mul, ← map_mul, mul_inv_cancel_left, mul_one]
    have h3 := mul_mem_degreeGE (show (φ x : GradedCompletion 𝒜) ∈ degreeGE 𝒜 0 by simp)
      (sub_one_mem_degreeGE_of_mem_lowerCentralSeries hφ k h1)
    rw [← h2, zero_add] at h3
    have h4 := mem_degreeGE.1 h3 n (Nat.lt_succ_of_le hn)
    rw [map_sub, sub_eq_zero] at h4
    exact h4.symm
  have hmul : ∀ {k : ℕ} {x y : F} {g h : G},
      (m x)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      (m y)⁻¹ * h ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      (m (x * y))⁻¹ * (g * h) ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
    intro k x y g h hx hy
    have h1 := mul_mem (Subgroup.Normal.conj_mem inferInstance _ hx (m y)⁻¹) hy
    have e : (m (x * y))⁻¹ * (g * h) =
        (m y)⁻¹ * ((m x)⁻¹ * g) * (m y)⁻¹⁻¹ * ((m y)⁻¹ * h) := by
      rw [map_mul]
      group
    rwa [e]
  let f : G → GradedCompletion 𝒜 := fun g =>
    GradedCompletion.mk 𝒜 fun n => ⟨_, component_mem n (φ (w n g) : GradedCompletion 𝒜)⟩
  have hf : ∀ {k n : ℕ} {x : F} {g : G}, n ≤ k →
      (m x)⁻¹ * g ∈ (⊤ : Subgroup G).lowerCentralSeries k →
      component 𝒜 n (f g) = component 𝒜 n (φ x : GradedCompletion 𝒜) := by
    intro k n x g hn hx
    rw [component_mk]
    exact key le_rfl (hw n g) (Subgroup.lowerCentralSeries_antitone _ hn hx)
  have h1 : ∀ x, f (m x) = φ x := fun x => GradedCompletion.ext fun n =>
    hf le_rfl (by rw [inv_mul_cancel]; exact one_mem _)
  let ρ : G →* GradedCompletion 𝒜 := ⟨⟨f, by rw [← map_one m, h1, map_one, Units.val_one]⟩,
    fun g h => GradedCompletion.ext fun n => by
      change component 𝒜 n (f (g * h)) = component 𝒜 n (f g * f h)
      rw [hf le_rfl (hmul (hw n g) (hw n h)), map_mul, Units.val_mul, component_mul, component_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [hf (by omega) (hw n g), hf (by omega) (hw n h)]⟩
  refine ⟨ρ.toHomUnits, fun g => (hf le_rfl (hw 0 g)).trans (hφ _),
    MonoidHom.ext fun x => Units.ext (h1 x)⟩

end FurtherNotions.BracketedIntegral
