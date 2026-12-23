/-
Frames of a Hopf link for functions which differ by squares.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.HopfMarking

/-!
# Frames of a Hopf link and squares

The frames of a marked bundle are turned by the signs of the square roots of two functions.  They
exist for other functions as well, if these differ from the given ones by squares.

## Main result

* `FurtherProofs.Orbifold.Official.IsHopfFrame.exists_of_sq_mul_eq`
-/

open scoped Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.EmptyWebFlat hiding rootSign
open FarTopology.Excision.ParallelFrame

namespace FurtherProofs.Orbifold.Official

/-- Whether roots of `a` change their sign when they are multiplied with `c`. -/
private noncomputable def shift (a c : ℂ) : Bool :=
  Bool.xor (rootSign (mainRoot a) = -1) (rootSign (mainRoot a * c) = -1)

private theorem xor_shift {r c : ℂ} (hr : r ≠ 0) (hc : c ≠ 0) :
    Bool.xor (shift (r ^ 2) c) (rootSign r = -1) = decide (rootSign (r * c) = -1) := by
  obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (mainRoot_sq (r ^ 2))
  · rw [shift, e, Bool.xor_comm, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have h1 {u : ℂ} (hu : u ≠ 0) : rootSign (-u) = -rootSign u := by
    simpa using rootSign_mul (a := -1) (.inr hu)
  rw [shift, e, neg_mul, h1 hr, h1 (mul_ne_zero hr hc)]
  obtain h4 | h4 := Int.units_eq_one_or (rootSign r) <;>
    obtain h5 | h5 := Int.units_eq_one_or (rootSign (r * c)) <;> simp [h4, h5]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- **Frames of a Hopf link** for functions which differ by squares. -/
theorem IsHopfFrame.exists_of_sq_mul_eq {O : Set M} {h h' ρ : M → ℂ × ℂ} {G : FrameZeroForm A}
    (hG : IsHopfFrame P O h' G) (hO : IsOpen (O \ S)) (hρ : ContinuousOn ρ (O \ S))
    (hh : ∀ m ∈ O \ S, (h' m).1 ≠ 0 ∧ (h' m).2 ≠ 0 ∧
      h' m = ((ρ m).1 ^ 2 * (h m).1, (ρ m).2 ^ 2 * (h m).2)) : ∃ G', IsHopfFrame P O h G' := by
  refine ⟨fun i x => G i x * kleinTurn (shift (h (A.chart i x)).1 (ρ (A.chart i x)).1)
    (shift (h (A.chart i x)).2 (ρ (A.chart i x)).2), fun hx hm =>
      isRotation_mul (hG.isRotation hx hm) (isRotation_kleinTurn _ _), fun hx hy e hm => by
        rw [← mul_assoc, hG.mul_eq hx hy e hm, e], fun {i x} hx hm => ?_⟩
  have hmS := hO.mem_nhds ⟨hm, fun h => (A.chart_mem_iff i x hx.1).1 h hx.2⟩
  have hc : ContinuousAt (A.chart i) x :=
    (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx.1)
  obtain ⟨r, hr, hr', hrG⟩ := hG.exists_root hx hm
  have h1 : ContinuousAt (fun y => ρ (A.chart i y)) x :=
    ContinuousAt.comp (g := ρ) (hρ.continuousAt hmS) hc
  have h2 : ∀ᶠ y in 𝓝 x, (ρ (A.chart i y)).1 ≠ 0 ∧ (ρ (A.chart i y)).2 ≠ 0 ∧ (r y).1 ≠ 0 ∧
      (r y).2 ≠ 0 ∧ (r y).1 ^ 2 = (ρ (A.chart i y)).1 ^ 2 * (h (A.chart i y)).1 ∧
        (r y).2 ^ 2 = (ρ (A.chart i y)).2 ^ 2 * (h (A.chart i y)).2 := by
    filter_upwards [hc hmS, hr'] with y hy h3
    obtain ⟨h4, h5, h6⟩ := hh _ hy
    rw [← h3] at h4 h5 h6
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
    exact ⟨fun h => h4 (h7.trans (by simp [h])), fun h => h5 (h8.trans (by simp [h])),
      fun h => h4 (by simp [h]), fun h => h5 (by simp [h]), h7, h8⟩
  refine ⟨fun y => ((r y).1 / (ρ (A.chart i y)).1, (r y).2 / (ρ (A.chart i y)).2),
    (hr.fst.div h1.fst h2.self_of_nhds.1).prodMk (hr.snd.div h1.snd h2.self_of_nhds.2.1),
    h2.mono fun y ⟨h3, h4, _, _, h7, h8⟩ => ?_,
    hrG.congr (h2.mono fun y ⟨h3, h4, h5, h6, h7, h8⟩ => ?_)⟩
  · simp only [div_pow, h7, h8]
    field_simp
  · have h9 : (h (A.chart i y)).1 = ((r y).1 / (ρ (A.chart i y)).1) ^ 2 := by
      rw [div_pow, h7]; field_simp
    have h10 : (h (A.chart i y)).2 = ((r y).2 / (ρ (A.chart i y)).2) ^ 2 := by
      rw [div_pow, h8]; field_simp
    beta_reduce
    rw [mul_assoc, kleinTurn_mul, h9, h10, xor_shift (div_ne_zero h5 h3) h3,
      xor_shift (div_ne_zero h6 h4) h4, div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h4]

end FurtherProofs.Orbifold.Official
