/-
The flat bands at a double point are the standard crossing.
-/
import Canon.Lemmas.Goldman.Diagram.Switch.Band
import Canon.Lemmas.Skein.OrientedBall

/-!
# The picture of the flat bands

In the chart `(Γ, height)` of `F × ℝ` the flat bands at the heights `± ε hill` are the standard
crossing for `ε = 1` and its quarter turn for `ε = -1`, and outside the standard ball the two
families sweep out the same set.

## Main definitions and results

* `Goldman.crossingBall Γ`: the chart `(Γ, height)`.
* `Goldman.flatBands`: the flat bands.
* `Goldman.IsCrossingChart.bandSet_flatBands_inter`: their trace in the standard ball.
* `Goldman.IsCrossingChart.bandSet_flatBands_sdiff`: they agree outside it.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Goldman

open Skein (hill standardBall crossingTangle quarterTurn)

/-- The map `(x, y, z) ↦ (Γ (x, y), z)`. -/
def crossingBall {F : Type*} (Γ : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (Γ !₂[p 0, p 1], p 2)

/-- The two flat bands of a crossing whose first branch has the height `ε hill`. -/
def signedTangle (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| ≤ 1 / 4 ∧ p 2 = ε * hill (p 0)} ∪ {p | |p 0| ≤ 1 / 4 ∧ p 2 = -(ε * hill (p 1))}

/-- The tangle with the first branch above is the standard crossing. -/
theorem signedTangle_one : signedTangle 1 = crossingTangle := by
  simp [signedTangle, crossingTangle]

/-- The tangle with the first branch below is the quarter turn of the standard crossing. -/
theorem signedTangle_neg_one : signedTangle (-1) = quarterTurn '' crossingTangle := by
  rw [Skein.image_quarterTurn]
  ext p
  simp [signedTangle, crossingTangle, Skein.hill_neg, or_comm]

/-- The flat bands of a crossing chart at the heights `g` changed to `± ε hill`. -/
def flatBands {F : Type*} {n : ℕ} (W : Windows n) (σ : ℝ) (γ : Fin n → ℝ → F)
    (Γ : EuclideanSpace ℝ (Fin 2) → F) (g : Fin n → ℝ → ℝ) (ε r : ℝ) :
    Fin n → ℝ × ℝ → F × ℝ :=
  crossBands W σ γ Γ (crossHeights W g ε) r 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] {o : Manifold.Orientation J F} {n : ℕ} {γ : Fin n → ℝ → F}
  {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

namespace IsCrossingChart

/-- The chart `(Γ, height)` is injective. -/
theorem injective_crossingBall (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) :
    Injective (crossingBall Γ) := by
  intro p q h
  have h1 := hΓ.injective (congrArg Prod.fst h)
  have h2 : p 2 = q 2 := congrArg Prod.snd h
  ext k
  fin_cases k
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h1
  · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
  · exact h2

/-- The flat band of the window `k` in the middle of the chart. -/
theorem flatBands_of_mem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε r : ℝ) {k : Fin 2} {x : ℝ} {i : Fin n} {t : ℝ} (hx : |x| ≤ 3)
    (hk : (crossWindows i₁ t₁ i₂ t₂ σ a).Mem k x i t) (s : ℝ) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, s) =
      crossingBall Γ !₂[framePoint σ k x (s / 4) 0, framePoint σ k x (s / 4) 1,
        ε * (windowSign k * hill x)] := by
  refine Prod.ext ?_ ?_
  · show crossBase _ σ γ Γ 1 i t s = _
    rw [hΓ.crossBase_of_mem h (by linarith) hk, cutoff_eq_one hx]
    simp only [one_mul, crossingBall]
    congr 1
    ext l
    fin_cases l <;> simp
  · simp [flatBands, crossBands, crossingBall, hΓ.crossHeights_of_mem g ε hx hk,
      hΓ.isSeparated.lift_of_mem cutoff_windows (show |x| ≤ 5 by linarith) hk, cutoff_eq_one hx]

/-- The centre lines of the flat bands are the lifts of the curves. -/
theorem flatBands_core (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε r : ℝ) (i : Fin n) (t : ℝ) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, 0) =
      (γ i t, crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε i t) := by
  refine Prod.ext ?_ ?_
  · exact hΓ.crossBase_of_eq_zero h (by rw [mul_zero])
  · simp [flatBands, crossBands]

/-- The flat band of the first branch is the band along the first axis. -/
theorem flatBands_fst (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε r : ℝ) {x : ℝ} (hx : |x| ≤ 3) (s : ℝ) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i₁ (t₁ + a * x, s) =
      crossingBall Γ !₂[x, s / 4, ε * hill x] := by
  rw [hΓ.flatBands_of_mem h g ε r (k := 0) hx
    (by simpa [Windows.Mem, crossWindows] using SameParam.refl i₁ (t₁ + a * x))]
  simp [framePoint, windowSign]

/-- The flat band of the second branch is the band along the second axis. -/
theorem flatBands_snd (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε r : ℝ) {y : ℝ} (hy : |y| ≤ 3) (s : ℝ) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i₂ (t₂ + σ * a * y, s) =
      crossingBall Γ !₂[-(σ * (s / 4)), y, -(ε * hill y)] := by
  rw [hΓ.flatBands_of_mem h g ε r (k := 1) hy
    (by simpa [Windows.Mem, crossWindows, mul_assoc] using
      SameParam.refl i₂ (t₂ + σ * (a * y)))]
  simp [framePoint, windowSign]

/-- **The trace of the flat bands in the standard ball.** -/
theorem bandSet_flatBands_inter (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) (ε r : ℝ) :
    Skein.bandSet (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r) ∩
        crossingBall Γ '' standardBall =
      crossingBall Γ '' (signedTangle ε ∩ standardBall) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq zero_le_one).1 hΓ.abs_sign with h' | h' <;> rw [h'] <;> norm_num
  apply Subset.antisymm
  · rintro z ⟨⟨i, t, s, hs, rfl⟩, p, hp, hps⟩
    refine ⟨p, ⟨?_, hp⟩, hps⟩
    have hbase : Γ !₂[p 0, p 1] = crossBase W σ γ Γ 1 i t s := congrArg Prod.fst hps
    obtain ⟨k, x, hx, hk⟩ : ∃ k x, |x| ≤ 3 ∧ W.Mem k x i t := by
      by_cases hex : ∃ k x, |x| < 4 ∧ W.Mem k x i t
      · obtain ⟨k, x, hx, hk⟩ := hex
        rw [hΓ.crossBase_of_mem h hx.le hk] at hbase
        have hq := hΓ.injective hbase
        refine ⟨k, x, ?_, hk⟩
        have hq0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hq
        have hq1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hq
        fin_cases k <;> simp [framePoint] at hq0 hq1
        · rw [← hq0]; exact hp 0
        · rw [← hq1]; exact hp 1
      · push Not at hex
        rw [hΓ.crossBase_of_eq_zero h (by
          rw [hΓ.isSeparated.lift_of_forall_not_mem cutoff_windows hex, mul_zero, zero_mul])]
          at hbase
        exfalso
        have hp4 : ∀ l, |(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) l| ≤ 4 := fun l => by
          fin_cases l <;> simp
          · linarith [hp 0]
          · linarith [hp 1]
        rcases hΓ.box i t _ hp4 hbase.symm with ⟨-, hsp⟩ | ⟨-, hsp⟩
        · refine hex 0 (p 0) (by linarith [hp 0]) ?_
          simpa [hW, Windows.Mem, crossWindows] using hsp
        · refine hex 1 (p 1) (by linarith [hp 1]) ?_
          simpa [hW, Windows.Mem, crossWindows, mul_assoc] using hsp
    have hps' := hΓ.injective_crossingBall (hps.trans (hΓ.flatBands_of_mem h g ε r hx hk s))
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hps'
    have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hps'
    have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hps'
    fin_cases k <;> simp [framePoint, windowSign] at e0 e1 e2
    · refine Or.inl ⟨?_, by rw [e2, e0]⟩
      rw [e1, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith
    · refine Or.inr ⟨?_, by rw [e2, e1]⟩
      rw [e0, abs_neg, abs_mul, hΓ.abs_sign, one_mul, abs_div,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith
  · rintro _ ⟨p, ⟨⟨hp1, hp2⟩ | ⟨hp0, hp2⟩, hp⟩, rfl⟩
    · refine ⟨⟨i₁, t₁ + a * p 0, 4 * p 1, ?_, ?_⟩, p, hp, rfl⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        linarith
      · rw [hΓ.flatBands_fst h g ε r (hp 0)]
        congr 1
        ext l
        fin_cases l <;> simp [hp2]
    · refine ⟨⟨i₂, t₂ + σ * a * p 1, -(σ * (4 * p 0)), ?_, ?_⟩, p, hp, rfl⟩
      · rw [abs_neg, abs_mul, hΓ.abs_sign, one_mul, abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 4)]
        linarith
      · rw [hΓ.flatBands_snd h g ε r (hp 1)]
        congr 1
        ext l
        fin_cases l <;> simp [hp2]
        linear_combination (p 0) * hσσ

/-- The flat bands for `ε` and `ε'` sweep out the same set outside the standard ball. -/
theorem bandSet_flatBands_sdiff (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) {ε ε' : ℝ} (hε : |ε| ≤ 1) (hε' : |ε'| ≤ 1) (r : ℝ) :
    Skein.bandSet (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r) \
        crossingBall Γ '' standardBall =
      Skein.bandSet (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε' r) \
        crossingBall Γ '' standardBall := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  have key : ∀ ε ε' : ℝ, |ε| ≤ 1 →
      Skein.bandSet (flatBands W σ γ Γ g ε r) \ crossingBall Γ '' standardBall ⊆
        Skein.bandSet (flatBands W σ γ Γ g ε' r) := by
    rintro ε ε' hε z ⟨⟨i, t, s, hs, rfl⟩, hout⟩
    by_cases hl : W.lift (fun k x => windowSign k * hill x) i t = 0
    · refine ⟨i, t, s, hs, ?_⟩
      simp [flatBands, crossBands, crossHeights, hl]
    · obtain ⟨k, x, -, hk, hk0⟩ := hΓ.isSeparated.exists_mem_of_lift_ne_zero hill_windows hl
      have hx : |x| ≤ 1 := le_of_lt (not_le.1 fun h' => hk0 (by
        rw [Skein.hill_of_one_le h', mul_zero]))
      refine absurd ⟨_, ?_, (hΓ.flatBands_of_mem h g ε r (by linarith) hk s).symm⟩ hout
      have hs4 : |s / 4| ≤ 3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        linarith
      have hh : |ε * (windowSign k * hill x)| ≤ 3 := by
        have h1 : |windowSign k| = 1 := by fin_cases k <;> simp [windowSign]
        have h2 : |hill x| ≤ 1 := abs_le.2 ⟨by linarith [Skein.hill_nonneg x], Skein.hill_le_one x⟩
        rw [abs_mul, abs_mul, h1, one_mul]
        linarith [mul_le_one₀ hε (abs_nonneg _) h2]
      intro l
      fin_cases l <;> fin_cases k <;> simp [framePoint] at hh ⊢
      all_goals first
        | linarith
        | (rw [hΓ.abs_sign, one_mul]; exact hs4)
  ext z
  exact ⟨fun hz => ⟨key ε ε' hε hz, hz.2⟩, fun hz => ⟨key ε' ε hε' hz, hz.2⟩⟩

end IsCrossingChart

end Goldman
