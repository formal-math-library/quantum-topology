/-
The zeros of sections of far slices over the monopoles on a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.SliceSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndConditions

/-!
# Zeros far out on an end

An equivariant function of a far slice of an end vanishes on some monopoles of dimension two on the
four-manifold.  They are glued from a monopole of dimension zero and a trajectory of dimension two
on which the function vanishes at time zero.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.exists_eventually_hasRegularZeros`
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {k : κ} {P : S.Family Unit}

/-- **The slice at time zero** of a cylinder over the end `k`. -/
private theorem slice_eq {R : ℝ} {v : M → PairSpace} {u : ℝ × (N k).Slice → PairSpace}
    (h : ∀ p : ℝ × (N k).Slice, 0 ≤ ε k * p.1 → v (W.map k (p.1 + ε k * R, p.2)) = u p) :
    (W.toEnd k).slice v (ε k * R) = (N k).neck.slice u 0 := by
  refine ((W.toEnd k).time_slice_eq (t := ε k * R) (c := fun _ => (N k).neck.time u 0)
    (z := fun _ => (N k).neck.slice u 0) fun y => Eq.trans ?_
      ((N k).neck.toPath_time_slice u (0, y)).symm).2
  refine Eq.trans ?_ (h (0, y) (by simp))
  exact congrArg (fun t => v (W.map k (t, y))) (zero_add _).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The conditions on a far slice.** -/
private theorem isCondition_slice {p : (N k).Slice} {χ : ((N k).Slice → ℂ) → ℂ}
    {θ f g : MonopoleFloer.Field (N k).Slice → ℂ} (hθ : (N k).IsBasepointFactor p χ θ)
    (hf : (N k).IsEquivariantFunction χ f) (hg : (N k).IsEquivariantFunction χ g) {R : ℝ}
    (hR : 0 < R) : S.theory.IsCondition fun (l : Unit × ℝ) v => zeroPair
      (f ((W.toEnd k).slice v (ε k * R))) (g ((W.toEnd k).slice v (ε k * R))) l.2 := by
  have ht : ε k * R ∈ (W.toEnd k).toNeck.times := by
    change 0 < ε k * (ε k * R)
    rwa [← mul_assoc, W.sign_mul_self, one_mul]
  let F (b : Bool) (v : M → PairSpace) : ℂ := (bif b then f else g) ((W.toEnd k).slice v (ε k * R))
  have hF (b : Bool) : S.IsSection (fun g => χ fun y => g (W.map k (ε k * R, y))) (F b) := by
    cases b
    exacts [(W.toEnd k).toNeck.isSection_slice hg ht, (W.toEnd k).toNeck.isSection_slice hf ht]
  exact isCondition_of_isSection (φ := fun q : (Unit × ℝ) × (Bool → ℂ) =>
    zeroPair (q.2 true) (q.2 false) q.1.2)
      (fun u hu hu1 => hθ.norm_character ((W.toEnd k).toNeck.comp_mem_gaugeGroup hu hu1 ht)) hF
        (contDiff_zeroPair.comp (f := fun q : (Unit × ℝ) × (Bool → ℂ) =>
          ((q.2 true, q.2 false), q.1.2)) (by fun_prop)) fun c hc l w => zeroPair_mul hc

variable [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

open Classical in
/-- **The zeros far out on an end** are pairs of a monopole and a trajectory. -/
theorem SignSystem.exists_eventually_hasRegularZeros (τ : W.SignSystem r d o₀)
    (hE : finrank ℝ E = 4) (hi : ∀ k x, (o₀ k x).IsInvariant) (hP : P.IsOver W)
    (hr : P.IsRegularOver W (fun _ _ => ()) univ 0) : ∃ c : ℤˣ, ∀ (k : κ) {p : (N k).Slice}
      {χ : ((N k).Slice → ℂ) → ℂ} {θ f g : MonopoleFloer.Field (N k).Slice → ℂ}
      {n : (N k).CriticalClass → (N k).CriticalClass → ℤ}, (N k).IsBasepointFactor p χ θ →
      (N k).IsEquivariantFunction χ f → (N k).IsEquivariantFunction χ g →
      (N k).IsCutFunction f g 3 →
      (∀ s t, (((N k).family (Unit × ℝ)).problem (SliceDatum.cutCondition f g)).number
        {u | u.2 ∈ withLimits (N k).cylinder.toEnd (SliceDatum.limits s t) ∧ |u.1.2| < 1}
          ((o₀ k).withParameter (SliceDatum.limits s t)).sgn = n s t) →
      ∀ᶠ R in atTop, P.HasRegularZeros W (fun v => f ((W.toEnd k).slice v (ε k * R)))
          (fun v => g ((W.toEnd k).slice v (ε k * R))) ∧
        ∀ x, τ.zeroNumber hP (fun v => f ((W.toEnd k).slice v (ε k * R)))
            (fun v => g ((W.toEnd k).slice v (ε k * R))) x =
          c * ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n s (x k) else n (x k) s) *
            τ.number hP.isCylindrical univ (update x k s) := by
  obtain ⟨c, hc⟩ := τ.exists_eventually_isRegularOver (Φ := ℂ × ℝ) hE hi hP.isCylindrical
    (hP.comp contDiff_const).isCylindrical hr
  refine ⟨c, fun k {p χ θ f g n} hθ hf hg h hn => ?_⟩
  have h1 := h.isRegularOver (hr.hasRegularEnds.isRegular k) hθ hf hg
    (isOpen_lt (continuous_snd (X := Unit)).abs continuous_const) (by simp) fun l hl =>
      abs_le.1 (le_of_lt hl)
  exact hc k (h1.of_withLimits zero_le_one h1.hasRegularEnds fun x => ⟨x, rfl⟩) hn
    (fun R hR => isCondition_slice hθ hf hg hR) fun R _ l v u hu =>
      congrArg (fun z => zeroPair (f z) (g z) l.2) (slice_eq hu)

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
