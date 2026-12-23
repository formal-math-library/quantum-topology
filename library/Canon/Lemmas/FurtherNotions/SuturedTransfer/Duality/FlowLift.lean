/-
Real lifts of maps to the circle along a flow.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts along a flow

A map to the circle with a real lift on an open set that a flow keeps backwards has one on all
points that the flow brings into the set backwards.

## Main results

* `FurtherNotions.SuturedTransfer.exists_lift_flow`: the lift.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {X : Type*} [TopologicalSpace X] {Θ : ℝ → X → X} {B : Set X} {θ : X → Circle} {l : X → ℝ}

/-- A lift moves up by a given time. -/
theorem exists_lift_time (hΘ : Continuous fun p : ℝ × X => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hdown : ∀ x ∈ B, ∀ t ≤ (0 : ℝ), Θ t x ∈ B) (hθ : Continuous θ) (hl : ContinuousOn l B)
    (hlθ : ∀ x ∈ B, Circle.exp (l x) = θ x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ F : X → ℝ, ContinuousOn F {x | Θ (-T) x ∈ B} ∧
      (∀ x, Θ (-T) x ∈ B → Circle.exp (F x) = θ x) ∧ ∀ x ∈ B, F x = l x := by
  classical
  let A := {x // Θ (-T) x ∈ B}
  let τ : I → ℝ := fun s => ((s : ℝ) - 1) * T
  have hτ : Continuous τ := (continuous_subtype_val.sub continuous_const).mul continuous_const
  have hτ0 : ∀ s, τ s ≤ 0 := fun s => mul_nonpos_of_nonpos_of_nonneg (by linarith [s.2.2]) hT
  let H : C(I × A, Circle) := ⟨fun q => θ (Θ (τ q.1) q.2), hθ.comp (hΘ.comp
    ((hτ.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let f : C(A, ℝ) := ⟨fun a => l (Θ (-T) a), hl.comp_continuous
    (hΘ.comp (continuous_const.prodMk continuous_subtype_val)) fun a => a.2⟩
  have hτz : τ 0 = -T := by simp [τ]
  have hτo : τ 1 = 0 := by simp [τ]
  have H0 : ∀ a, H (0, a) = Circle.exp (f a) := fun a => by
    show θ (Θ (τ 0) a) = Circle.exp (l (Θ (-T) a))
    rw [hτz, hlθ _ a.2]
  let L := Circle.isCoveringMap_exp.liftHomotopy H f H0
  refine ⟨fun x => if h : Θ (-T) x ∈ B then L (1, ⟨x, h⟩) else 0, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp (Continuous.prodMk_right (1 : I))).congr fun a =>
      (show (if h : Θ (-T) a ∈ B then L (1, ⟨a, h⟩) else 0) = L (1, a) from dif_pos a.2).symm
  · have h1 := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f H0) (1, ⟨x, hx⟩)
    beta_reduce
    rw [dif_pos hx]
    refine h1.trans ?_
    show θ (Θ (τ 1) x) = θ x
    rw [hτo, h0]
  · have hxB : Θ (-T) x ∈ B := hdown x hx _ (by linarith)
    beta_reduce
    rw [dif_pos hxB]
    have hc : Continuous fun s : I => l (Θ (τ s) x) :=
      hl.comp_continuous (hΘ.comp (hτ.prodMk continuous_const)) fun s => hdown x hx _ (hτ0 s)
    have e := congrFun ((Circle.isCoveringMap_exp.eq_liftPath_iff
      (γ := H.comp ((ContinuousMap.id I).prodMk (.const I ⟨x, hxB⟩))) (e := f ⟨x, hxB⟩)
      (H0 ⟨x, hxB⟩)).2 ⟨hc, funext fun s => hlθ _ (hdown x hx _ (hτ0 s)), by
        show l (Θ (τ 0) x) = l (Θ (-T) x)
        rw [hτz]⟩) 1
    refine Eq.trans e.symm ?_
    show l (Θ (τ 1) x) = l x
    rw [hτo, h0]

/-- **Lifts along a flow.** -/
theorem exists_lift_flow (hΘ : Continuous fun p : ℝ × X => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hB : IsOpen B)
    (hdown : ∀ x ∈ B, ∀ t ≤ (0 : ℝ), Θ t x ∈ B) (hθ : Continuous θ) (hl : ContinuousOn l B)
    (hlθ : ∀ x ∈ B, Circle.exp (l x) = θ x) :
    ∃ F : X → ℝ, ContinuousOn F {x | ∃ t, Θ t x ∈ B} ∧
      (∀ x t, Θ t x ∈ B → Circle.exp (F x) = θ x) ∧ ∀ x ∈ B, F x = l x := by
  classical
  let C : ℕ → Set X := fun n => {x | Θ (-n) x ∈ B}
  have hC : ∀ n, IsOpen (C n) := fun n =>
    hB.preimage (hΘ.comp (continuous_const.prodMk continuous_id))
  have hC0 : C 0 = B := Set.ext fun x => by simp [C, h0]
  have hCdown : ∀ n, ∀ x ∈ C n, ∀ t ≤ (0 : ℝ), Θ t x ∈ C n := fun n x hx t ht => by
    show Θ (-n) (Θ t x) ∈ B
    rw [← hadd, add_comm, hadd]
    exact hdown _ hx t ht
  have hCsucc : ∀ n, {x | Θ (-1) x ∈ C n} = C (n + 1) := fun n => Set.ext fun x => by
    show Θ (-n) (Θ (-1) x) ∈ B ↔ Θ (-((n + 1 : ℕ) : ℝ)) x ∈ B
    rw [← hadd]
    push_cast
    ring_nf
  have hCmono : Monotone C := monotone_nat_of_le_succ fun n x hx => by
    rw [← hCsucc]
    exact hCdown n x hx _ (by norm_num)
  have hstep : ∀ (n : ℕ) (f : X → ℝ), ∃ f' : X → ℝ, ContinuousOn f (C n) →
      (∀ x ∈ C n, Circle.exp (f x) = θ x) → ContinuousOn f' (C (n + 1)) ∧
        (∀ x ∈ C (n + 1), Circle.exp (f' x) = θ x) ∧ ∀ x ∈ C n, f' x = f x := fun n f => by
    by_cases hf : ContinuousOn f (C n) ∧ ∀ x ∈ C n, Circle.exp (f x) = θ x
    · obtain ⟨f', h1, h2, h3⟩ := exists_lift_time hΘ h0 (hCdown n) hθ hf.1 hf.2 zero_le_one
      rw [hCsucc] at h1
      exact ⟨f', fun _ _ => ⟨h1, fun x hx => h2 x ((hCsucc n).symm.subset hx), h3⟩⟩
    · exact ⟨f, fun h1 h2 => (hf ⟨h1, h2⟩).elim⟩
  choose next hnext using hstep
  let f : ℕ → X → ℝ := Nat.rec l next
  have hf : ∀ n, ContinuousOn (f n) (C n) ∧ ∀ x ∈ C n, Circle.exp (f n x) = θ x := fun n => by
    induction n with
    | zero => rw [hC0]; exact ⟨hl, hlθ⟩
    | succ n ih => exact ⟨(hnext n (f n) ih.1 ih.2).1, (hnext n (f n) ih.1 ih.2).2.1⟩
  have hff : ∀ n, ∀ x ∈ C n, f (n + 1) x = f n x := fun n =>
    (hnext n (f n) (hf n).1 (hf n).2).2.2
  have hfm : ∀ n m, n ≤ m → ∀ x ∈ C n, f m x = f n x := fun n m hnm x hx => by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hff m x (hCmono hm hx)).trans ih
  have hU : ∀ x t, Θ t x ∈ B → ∃ n, x ∈ C n := fun x t ht => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    refine ⟨n, ?_⟩
    have := hdown _ ht (-n - t) (by linarith)
    rwa [← hadd, sub_add_cancel] at this
  obtain ⟨F, hF⟩ : ∃ F : X → ℝ, ∀ n, ∀ x ∈ C n, F x = f n x := by
    refine ⟨fun x => if h : ∃ n, x ∈ C n then f (Nat.find h) x else 0, fun n x hx => ?_⟩
    have h : ∃ n, x ∈ C n := ⟨n, hx⟩
    beta_reduce
    rw [dif_pos h]
    exact (hfm _ _ (Nat.find_min' h hx) x (Nat.find_spec h)).symm
  refine ⟨F, ?_, fun x t ht => ?_, fun x hx => hF 0 x (hC0.symm.subset hx)⟩
  · rintro x ⟨t, ht⟩
    obtain ⟨n, hn⟩ := hU x t ht
    refine ContinuousAt.continuousWithinAt (((hf n).1.continuousAt ((hC n).mem_nhds hn)).congr ?_)
    filter_upwards [(hC n).mem_nhds hn] with y hy using (hF n y hy).symm
  · obtain ⟨n, hn⟩ := hU x t ht
    rw [hF n x hn]
    exact (hf n).2 x hn

/-- A map from a ball to the circle has a real lift. -/
theorem exists_lift_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    {u : E → Circle} (hu : ContinuousOn u (Metric.ball 0 r)) :
    ∃ l : E → ℝ, ContinuousOn l (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, Circle.exp (l x) = u x := by
  classical
  have hs : ∀ (s : I), ∀ x ∈ Metric.ball (0 : E) r, (s : ℝ) • x ∈ Metric.ball 0 r := by
    intro s x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) s.2.2).trans_lt hx
  let H : C(I × Metric.ball (0 : E) r, Circle) := ⟨fun q => u ((q.1 : ℝ) • (q.2 : E)),
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) fun q => hs q.1 _ q.2.2⟩
  have H0 : ∀ a, H (0, a) = Circle.exp (ContinuousMap.const _ (Complex.arg (u 0)) a) := fun a => by
    show u (((0 : I) : ℝ) • (a : E)) = Circle.exp (Complex.arg (u 0))
    rw [Circle.exp_arg, Icc.coe_zero, zero_smul]
  let L := Circle.isCoveringMap_exp.liftHomotopy H _ H0
  refine ⟨fun x => if h : x ∈ Metric.ball (0 : E) r then L (1, ⟨x, h⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp (Continuous.prodMk_right (1 : I))).congr fun a =>
      (show (if h : (a : E) ∈ Metric.ball (0 : E) r then L (1, ⟨a, h⟩) else 0) = L (1, a) from
        dif_pos a.2).symm
  · beta_reduce
    rw [dif_pos hx]
    refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H0) (1, ⟨x, hx⟩)).trans ?_
    show u (((1 : I) : ℝ) • x) = u x
    rw [Icc.coe_one, one_smul]

end FurtherNotions.SuturedTransfer
