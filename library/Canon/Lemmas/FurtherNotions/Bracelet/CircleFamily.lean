/-
Homotopies of loops of curve diagrams as families of maps of the circle.
-/
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Skein.Diagram.Curve

/-!
# Homotopies of loops as families of maps of the circle

* `FurtherNotions.Bracelet.exists_circleFamily_of_homotopic`: a homotopy from a loop to a diagram
  without crossings, as a family of maps of the circle whose last member is injective.
* `FurtherNotions.Bracelet.exists_circleFamily_of_isTrivialComponent`: the contraction of a trivial
  loop, as a family of maps of the circle.
-/

open Set Function
open scoped unitInterval

namespace FurtherNotions.Bracelet

/-- Every point of the circle is `exp (2πis)` for some `s`. -/
theorem exists_exp_eq (z : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

/-- A continuous family of closed curves of period `1` is a continuous family of maps of the
circle. -/
theorem exists_circleFamily {S : Type*} [TopologicalSpace S] {F : ℝ × ℝ → S}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ univ)) (hper : ∀ t, Periodic (fun s => F (t, s)) 1) :
    ∃ K : C(I × Circle, S), ∀ t s, K (t, Circle.exp (2 * Real.pi * s)) = F (t, s) := by
  let G : C(ℝ × I, S) := ⟨fun q => F (q.2, q.1), hF.comp_continuous (by fun_prop)
    fun q => ⟨q.2.2, trivial⟩⟩
  obtain ⟨K, hK⟩ := Skein.Homotopy.exists_loop_of_periodic G.curry.continuous fun s =>
    ContinuousMap.ext fun t => hper t s
  exact ⟨⟨fun q => K q.2 q.1, by fun_prop⟩, fun t s => congrArg (fun f : C(I, S) => f t) (hK s)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram J S P} {j : Fin D.nL}

/-- A periodic curve takes all its values in one period. -/
theorem apply_fract {X : Type*} {f : ℝ → X} (hf : Periodic f 1) (r : ℝ) :
    f (Int.fract r) = f r := by
  rw [← Int.self_sub_floor, ← mul_one ((⌊r⌋ : ℤ) : ℝ)]
  exact hf.sub_int_mul_eq _

/-- A homotopy from a loop of a diagram to a diagram without crossings is a family of maps of the
circle off the marked points.  The last map is injective. -/
theorem exists_circleFamily_of_homotopic (h : D.Homotopic D') (h' : D'.cross = ∅) :
    ∃ K : C(I × Circle, S),
      (∀ s, K (0, Circle.exp (2 * Real.pi * s)) = D.path (.inr j) s) ∧ (∀ q, K q ∉ P) ∧
        Injective fun z => K (1, z) := by
  obtain ⟨d⟩ := h
  obtain ⟨σA, σL, hρ⟩ := d.one
  obtain ⟨ρ, -, hρ1, hρ⟩ := hρ (.inr j)
  obtain ⟨K, hK⟩ := exists_circleFamily (d.continuousOn (.inr j)) fun t => d.periodic j t
  refine ⟨K, fun s => (hK 0 s).trans (d.zero (.inr j) s trivial), fun ⟨t, z⟩ h => ?_,
    fun z w hzw => ?_⟩
  · obtain ⟨s, rfl⟩ := exists_exp_eq z
    refine d.notMem (.inr j) t t.2 (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ?_
    rw [apply_fract (f := fun s => d.F (.inr j) (t, s)) (d.periodic j t)]
    exact hK t s ▸ h
  obtain ⟨s, rfl⟩ := exists_exp_eq z
  obtain ⟨t, rfl⟩ := exists_exp_eq w
  have hst : D'.path (.inr (σL j)) (ρ s) = D'.path (.inr (σL j)) (ρ t) :=
    (hρ s trivial).symm.trans (((hK 1 s).symm.trans (hzw.trans (hK 1 t))).trans (hρ t trivial))
  -- the two times on the last loop differ by whole turns
  have hf := apply_fract (D'.periodic (σL j))
  have h2 : Int.fract (ρ s) = Int.fract (ρ t) := by
    by_contra hne
    have h3 : D'.path (.inr (σL j)) (ρ s) ∈ D'.cross :=
      ⟨(.inr (σL j), Int.fract (ρ s)), (.inr (σL j), Int.fract (ρ t)),
        fun h => hne (congrArg Prod.snd h), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hf _, (hf _).trans hst.symm⟩
    rw [h'] at h3
    exact h3
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h2
  -- so do the times on the first one
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s = t + m := by
    rcases hρ1 rfl with h3 | h3
    · have h4 : Periodic (fun x => ρ x - x) 1 := fun x => by simp only [h3]; ring
      have h5 := h4.int_mul n t
      simp only [mul_one] at h5
      exact ⟨n, ρ.injective (by linarith)⟩
    · have h4 : Periodic (fun x => ρ x + x) 1 := fun x => by simp only [h3]; ring
      have h5 := h4.int_mul (-n) t
      simp only [mul_one] at h5
      push_cast at h5
      exact ⟨-n, ρ.injective (by push_cast; linarith)⟩
  rw [hm, mul_add, Circle.exp_add, mul_comm _ (m : ℝ), Circle.exp_int_mul_two_pi, mul_one]

/-- The contraction of a trivial loop is a family of maps of the circle off the marked points.  The
last map is constant. -/
theorem exists_circleFamily_of_isTrivialComponent (h : D.IsTrivialComponent (.inr j)) :
    ∃ (K : C(I × Circle, S)) (x : S),
      (∀ s, K (0, Circle.exp (2 * Real.pi * s)) = D.path (.inr j) s) ∧ (∀ q, K q ∉ P) ∧
        ∀ z, K (1, z) = x := by
  obtain ⟨F, x, hF, h01, hFP, hper⟩ := h
  obtain ⟨K, hK⟩ := exists_circleFamily hF hper
  refine ⟨K, x, fun s => (hK 0 s).trans (h01 s trivial).1, fun ⟨t, z⟩ h => ?_, fun z => ?_⟩
  · obtain ⟨s, rfl⟩ := exists_exp_eq z
    rw [hK] at h
    rcases t.2.2.lt_or_eq with h2 | h2
    · refine hFP.1 t ⟨t.2.1, h2⟩ (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ?_
      rwa [apply_fract (f := fun s => F (t, s)) (hper t)]
    · rw [h2, (h01 s trivial).2] at h
      exact hFP.2 rfl h
  · obtain ⟨s, rfl⟩ := exists_exp_eq z
    exact (hK 1 s).trans (h01 s trivial).2

end FurtherNotions.Bracelet
