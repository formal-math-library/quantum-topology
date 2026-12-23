import Canon.Lemmas.FurtherNotions.SingularManifold.Blocks
import Canon.Lemmas.FurtherNotions.SingularManifold.Commuting
import Canon.Lemmas.FurtherNotions.SingularManifold.Invariant

/-!
# Body coordinates of the strata

Every stratum of a manifold with singularities is mapped to its block of coordinates, constant along
the collars, so that with the distances from the deeper strata this is an embedding.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold

namespace CobordismSingularities

/-- The coordinates of the differential are the differentials of the coordinates. -/
theorem mfderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {N : ℕ} {Φ : S → Fin N → ℝ} {x : S}
    (h : MDifferentiableAt I 𝓘(ℝ, Fin N → ℝ) Φ x) (v : TangentSpace I x) (p : Fin N) :
    (mfderiv I 𝓘(ℝ, Fin N → ℝ) Φ x v : Fin N → ℝ) p =
      mfderiv I 𝓘(ℝ) (fun y => Φ y p) x v := by
  have h1 := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, Fin N → ℝ)) (I'' := 𝓘(ℝ)) x
    (g := fun w : Fin N → ℝ => w p)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p).mdifferentiableAt) h v
  rw [mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (fun w : Fin N → ℝ => w p) (Φ x) = ContinuousLinearMap.proj p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) p).fderiv
  rw [h2] at h1
  exact h1.symm

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

/-- Bounded smooth maps `β c` of the strata to the coordinates less than `r` in their blocks,
constant along the collars, that are embeddings together with the levelled distances. -/
structure IsBody (C : S.CollarSystem) (r : ℕ) (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) :
    Prop where
  le : k ≤ r
  block : ∀ c y q, β c y q ≠ 0 → IsBlock k c q ∧ q < r
  smooth : ∀ (c : Fin (k + 1)) (q : ℕ), ContMDiff (𝓡 (n - (c : ℕ))) 𝓘(ℝ) ∞ fun y => β c y q
  bounded : ∃ R, ∀ c y q, |β c y q| ≤ R
  slide : ∀ (c : Fin (k + 1)) (i : Fin k), (c : ℕ) ≤ i → ∀ y s, C.height i c y ≤ C.a → 0 < s →
    s ≤ C.a → β c (C.slide i c (s, y)) = β c y
  injective : ∀ (c : Fin (k + 1)) y y', β c y = β c y' → (∀ i : Fin k, (c : ℕ) ≤ i →
    levelOff C.a (C.height i c y) = levelOff C.a (C.height i c y')) → y = y'
  immersive : ∀ (c : Fin (k + 1)) (y : S.Stratum c) (v : TangentSpace (𝓡 (n - (c : ℕ))) y),
    (∀ q, mfderiv (𝓡 (n - (c : ℕ))) 𝓘(ℝ) (fun y => β c y q) y v = 0) →
    (∀ i : Fin k, (c : ℕ) ≤ i →
      mfderiv (𝓡 (n - (c : ℕ))) 𝓘(ℝ) (fun y => levelOff C.a (C.height i c y)) y v = 0) → v = 0

/-- The strata of a Hausdorff manifold with singularities have body coordinates. -/
theorem exists_isBody [T2Space M] (C : S.CollarSystem) : ∃ r β, C.IsBody r β := by
  choose N α h1 h2 h3 h4 h5 using fun c => (C.isCollared c).exists_invariant
  let slot : ∀ c : Fin (k + 1), Fin (N c) → ℕ := fun c t => k + 2 ^ (c : ℕ) * (2 * t + 1) - 1
  have hslot : ∀ c t, slot c t + 1 = k + 2 ^ (c : ℕ) * (2 * t + 1) := fun c t => by
    have : 0 < 2 ^ (c : ℕ) * (2 * (t : ℕ) + 1) := by positivity
    simp only [slot]
    omega
  have hinj : ∀ c, Injective (slot c) := fun c t t' h => by
    have e : 2 ^ (c : ℕ) * (2 * (t : ℕ) + 1) = 2 ^ (c : ℕ) * (2 * (t' : ℕ) + 1) := by
      have e1 := hslot c t
      have e2 := hslot c t'
      rw [h] at e1
      omega
    have := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) e
    exact Fin.ext (by omega)
  let β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ := fun c y => extend (slot c) (α c y) 0
  have hβ : ∀ c y t, β c y (slot c t) = α c y t := fun c y t => (hinj c).extend_apply _ _ _
  have hβ0 : ∀ c y q, (∀ t, slot c t ≠ q) → β c y q = 0 := fun c y q h =>
    extend_apply' _ _ _ fun ⟨t, ht⟩ => h t ht
  let r : ℕ := k + ∑ c, ∑ t, (slot c t + 1)
  have hr : ∀ c t, slot c t < r := fun c t => by
    have e1 : slot c t + 1 ≤ ∑ t, (slot c t + 1) :=
      Finset.single_le_sum (f := fun t => slot c t + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t)
    have e2 : ∑ t, (slot c t + 1) ≤ ∑ c, ∑ t, (slot c t + 1) :=
      Finset.single_le_sum (f := fun c => ∑ t, (slot c t + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    simp only [r]
    omega
  have hcoord : ∀ (c : Fin (k + 1)) (q : ℕ),
      (∃ t, slot c t = q ∧ (fun y => β c y q) = fun y => α c y t) ∨
      (fun y => β c y q) = fun _ => 0 := fun c q => by
    by_cases h : ∃ t, slot c t = q
    · obtain ⟨t, rfl⟩ := h
      exact Or.inl ⟨t, rfl, funext fun y => hβ c y t⟩
    · exact Or.inr (funext fun y => hβ0 c y q fun t ht => h ⟨t, ht⟩)
  refine ⟨r, β, by simp only [r]; omega, fun c y q h => ?_, fun c q => ?_, ?_,
    fun c i hi y s hy h0 hs => ?_, fun c y y' h hl => ?_, fun c y v hv hl => ?_⟩
  · by_contra hn
    refine h (hβ0 c y q ?_)
    rintro t rfl
    exact hn ⟨⟨t, hslot c t⟩, hr c t⟩
  · rcases hcoord c q with ⟨t, -, h⟩ | h
    · rw [h]
      exact contMDiff_pi_space.1 (h1 c) t
    · rw [h]
      exact contMDiff_const
  · choose R hR using fun c => (h2 c).exists_norm_le
    have hR0 : ∀ c y t, |α c y t| ≤ |R c| := fun c y t =>
      (norm_le_pi_norm (α c y) t).trans ((hR c _ ⟨y, rfl⟩).trans (le_abs_self _))
    refine ⟨∑ c, |R c|, fun c y q => ?_⟩
    have e : |R c| ≤ ∑ c, |R c| := Finset.single_le_sum (f := fun c => |R c|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    by_cases h : ∃ t, slot c t = q
    · obtain ⟨t, rfl⟩ := h
      rw [hβ]
      exact (hR0 c y t).trans e
    · rw [hβ0 c y q fun t ht => h ⟨t, ht⟩, abs_zero]
      exact (abs_nonneg _).trans e
  · show extend (slot c) (α c _) 0 = extend (slot c) (α c y) 0
    rw [h3 c ⟨i, hi⟩ y s hy h0 hs]
  · refine h4 c y y' (funext fun t => ?_) fun i => hl i.1 i.2
    rw [← hβ, ← hβ, h]
  · refine h5 c y v (funext fun t => ?_) fun i => hl i.1 i.2
    refine (mfderiv_coord ((h1 c y).mdifferentiableAt (by simp)) v t).trans ?_
    have e : (fun y => α c y t) = fun y => β c y (slot c t) := funext fun y => (hβ c y t).symm
    rw [e]
    exact hv _

end ConeMaps.CollarSystem

end CobordismSingularities
