/-
The word of a disc near a building of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Levels

/-!
# Words near a building

When a sequence of discs converges to a building of two levels, half discs about the punctures of
the upper disc carry the words of the lower discs, and letters where no lower disc hangs.  So the
large half discs carry the word of the upper disc with these words put in.

## Main results

* `KnotContact.LinkCoordinates.HasClasses.carries_of_tendstoStar`: the word near a building.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact.LinkCoordinates

open Compactness (TendstoDisc TendstoStar)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {k : ℕ} {b : Fin k → ℝ}
  {e : Fin k → S.FramedChord} {c : S.FramedChord} {w : ℂ → Phase} {ι : Type} [Finite ι]
  {f : ι → Fin k} {B : Set (Fin k)} {b' : ι → ℝ} {e' : ι → S.FramedChord} {w' : Fin k → ℂ → Phase}
  {a : ℕ → ι → ℝ} {u : ℕ → ℂ → Phase} {q t s r : ℕ → Fin k → ℝ}

/-- **Discs near a building of two levels have its word**: that of the upper disc with those of the
lower discs put in. -/
theorem HasClasses.carries_of_tendstoStar {A : Fin (k + 1) → Fin 3 → ℤ} (hb : StrictMono b)
    (hw : S.IsFramedDisc w b e c) (hA : S.HasClasses w b e c A) {m : Fin k → ℕ}
    (σ : ∀ i, Fin (m i) ≃ {j // f j = i}) {A' : ∀ i, Fin (m i + 1) → Fin 3 → ℤ}
    (hb' : ∀ i ∈ B, StrictMono fun j => b' (σ i j))
    (hw' : ∀ i ∈ B, S.IsFramedDisc (w' i) (fun j => b' (σ i j)) (fun j => e' (σ i j)) (e i))
    (hA' : ∀ i ∈ B, S.HasClasses (w' i) (fun j => b' (σ i j)) (fun j => e' (σ i j)) (e i) (A' i))
    (he' : ∀ j, f j ∉ B → e' j = e (f j)) (hu : ∀ n, S.IsFramedDisc (u n) (a n) e' c)
    (h : TendstoStar f B a u b w b' w' q t s r) :
    ∀ᶠ n in atTop, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W)
      (v : Fin k → W), (∀ i ∈ B, v i = arcWord κ (A' i) fun j => letter (σ i j)) →
        (∀ j, f j ∉ B → v (f j) = letter j) →
          ∀ᶠ ρ in atTop, S.Carries κ (u n) (a n) e' letter 0 ρ c (arcWord κ A v) := by
  have hr := h.tendsto_radius_zero
  have hr₀ (i n) : 0 ≤ r n i := by
    by_cases hi : i ∈ B
    · exact (h.pos n i hi).2.2.le
    · obtain ⟨j, rfl, -⟩ := h.existsUnique i hi
      exact (h.free j hi n).2.ge
  -- what hangs at the punctures of the upper disc
  have key (i : Fin k) : S.CarriesNear u a e' (e i) (fun n => q n i) (fun n => r n i) {j | f j = i}
      fun κ letter v => (i ∈ B → v = arcWord κ (A' i) fun j => letter (σ i j)) ∧
        ∀ j, f j = i → i ∉ B → v = letter j := by
    by_cases hi : i ∈ B
    · have hp := fun n => h.pos n i hi
      have h₁ : S.IsFramedDisc (w' i) (fun j : {j // f j = i} => b' j) (fun j => e' j) (e i) := by
        simpa using (hw' i hi).reindex (σ i).symm
      refine HasClasses.carriesNear hu h₁ (σ i) (hb' i hi) (hA' i hi)
        (fun n => ⟨(hp n).1, (hp n).2.1⟩) (h.lower i hi) ?_ (h.tendsto_radius i hi).2 ?_ ?_ ?_ ?_
        (fun j => carriesNear_letter hu rfl fun _ _ _ => id) ?_
      · refine Eventually.of_forall fun n z hz hzr hza _ => ⟨hz, hzr, fun j hj hzj => ?_⟩
        have h₂ := hza ⟨j, hj⟩
        rw [hzj, sub_self, norm_zero] at h₂
        exact h₂.false
      · exact fun _ _ => le_rfl
      · simp
      · exact fun j hj => ⟨⟨j, hj⟩, rfl⟩
      · rintro j _ rfl
        simp
      · exact fun κ letter v hv => ⟨fun j => letter j, fun _ => rfl, hv.1 hi⟩
    · obtain ⟨j, rfl, hj⟩ := h.existsUnique i hi
      have h₁ : {j' | f j' = f j} = {j} := Set.ext fun j' => ⟨hj j', fun h => congrArg f h⟩
      have h₂ : (fun n => q n (f j)) = fun n => a n j := funext fun n => (h.free j hi n).1
      have h₃ : (fun n => r n (f j)) = 0 := funext fun n => (h.free j hi n).2
      rw [h₁, h₂, h₃]
      exact carriesNear_letter hu (he' j hi) fun _ _ _ hv => hv.2 j rfl hi
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / 1) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have h₀ : TendstoDisc (fun n => {z | z ∈ upperHalf ∧ ∀ i, z ≠ q n i ∧ r n i ≤ ‖z - q n i‖})
      (fun n i => (q n i - 0) / 1) (fun n z => scaleFibre 1 (u n ((0 : ℝ) + (1 : ℝ) * z))) b w := by
    simpa [scaleFibre] using h.top
  have h₁ : S.CarriesNear u a e' c (fun _ => 0) (fun n => n) univ fun κ letter v =>
      ∃ v' : Fin k → _, (∀ i ∈ B, v' i = arcWord κ (A' i) fun j => letter (σ i j)) ∧
        (∀ j, f j ∉ B → v' (f j) = letter j) ∧ v = arcWord κ A v' := by
    refine HasClasses.carriesNear hu hw (.refl _) hb hA (fun _ => ⟨one_pos, one_pos⟩) h₀ ?_ hn hr₀
      (by simpa using hr) (fun j _ => ⟨f j, rfl⟩) ?_ key ?_
    · refine Eventually.of_forall fun n z hz _ hza _ => ⟨hz, fun i => ?_⟩
      have h₁ := hza i
      rw [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at h₁
      refine ⟨fun h₂ => ?_, h₁.le⟩
      rw [h₂, sub_self, norm_zero] at h₁
      exact h₁.not_ge (hr₀ i n)
    · rintro _ j rfl
      by_cases hj : f j ∈ B
      · filter_upwards [((h.lower _ hj).tendsto_point ⟨j, rfl⟩).abs.eventually_lt_const
          (lt_add_one _), (h.tendsto_radius _ hj).2.eventually_ge_atTop (|b' j| + 1)] with n h₁ h₂
        have ht := (h.pos n _ hj).1
        rw [abs_div, abs_of_pos ht] at h₁
        exact (div_le_div_iff_of_pos_right ht).1 (h₁.le.trans h₂)
      · exact Eventually.of_forall fun n => by simp [h.free j hj n]
    · rintro W _ κ letter v ⟨v', h₁, h₂, h₃⟩
      refine ⟨v', fun i => ⟨h₁ i, ?_⟩, h₃⟩
      rintro j rfl hj
      exact h₂ j hj
  have h₂ := h₁.carries hw (fun _ => ⟨one_pos, one_pos⟩) h₀ ?_ hn mem_univ
  · exact h₂.mono fun n h₂ W _ κ letter v h₃ h₄ => h₂.mono fun r h₂ =>
      h₂ κ letter _ ⟨v, h₃, h₄, rfl⟩
  · filter_upwards [eventually_all.2 fun i => ((h.top.tendsto_point i).abs.add
      (hr i)).eventually_lt_const (lt_add_one _), eventually_all.2 fun i =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (|b i| + 0 + 1)] with n h₁ h₂ z hz hzn
    have h₃ (i) : r n i < ‖z - q n i‖ := by
      have h₃ := norm_le_norm_sub_add z (q n i : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h₃
      linarith [h₁ i, h₂ i]
    refine ⟨hz, fun i => ⟨fun h₄ => ?_, (h₃ i).le⟩⟩
    have h₅ := h₃ i
    rw [h₄, sub_self, norm_zero] at h₅
    exact h₅.not_ge (hr₀ i n)

end KnotContact.LinkCoordinates
