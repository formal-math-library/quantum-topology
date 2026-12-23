/-
Metrics of an orbifold which are turned where two hypersurfaces cross.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Gradients
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Plane

/-!
# Turned metrics

Two functions on an orbifold have gradients at right angles.  Then there are metrics which are
turned in the plane of these gradients.  Such metrics join the products near two hypersurfaces which
cross.  There are also metrics in which the time runs faster or slower.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_stretch_turn`: turned metrics.
* `FurtherProofs.Orbifold.MetricFrame.exists_stretch_speed`: times with another speed.
-/

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **Turned metrics**: near the places where the time `τ` and the function `g` have gradients at
right angles, the metric is turned in their plane. -/
theorem MetricFrame.exists_stretch_turn (T : MetricFrame I X (n + 1)) {φ τ g : X → ℝ}
    (hφ : IsSmoothFunction I φ) (hτ : IsSmoothFunction I τ) (hg : IsSmoothFunction I g)
    (h : ∀ x ∈ closure {x | φ x ≠ 0}, (fun i => T.frameDeriv i τ x) = Pi.single 0 1 ∧
      T.frameDeriv 0 g x = 0 ∧ ∃ i, T.frameDeriv i g x ≠ 0) :
    ∃ G : T.Stretch, (∀ x, φ x = 0 → G.toFun x = 1) ∧ ∀ x, φ x ≠ 0 →
      G.toFun x = planeMatrix (fun i : Fin n => T.frameDeriv i.succ g x) (turnMatrix (φ x)) := by
  let s (x : X) : ℝ := ∑ i, T.frameDeriv i g x * T.frameDeriv i g x
  have hs : IsSmoothFunction I s := by
    have h1 := MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial (T := T).2 hg)
    refine (congrArg (IsSmoothFunction I) (funext fun x => ?_)).mp (h1.contMDiff_inner h1)
    simp only [PiLp.inner_apply, MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    rfl
  have hψ : IsSmoothFunction I fun x => -(φ x / s x) := fun y => by
    by_cases hy : proj y ∈ closure {x | φ x ≠ 0}
    · obtain ⟨-, -, i, hi⟩ := h _ hy
      have h1 : 0 < s (proj y) := Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
      exact (hφ.contMDiffAt.div₀ hs.contMDiffAt h1.ne').neg
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_proj).mem_nhds hy]
        with z hz
      have h1 : φ (proj z) = 0 := not_not.1 fun h => hz (subset_closure h)
      simp [h1]
  have h1 (x : X) : φ x * ∑ i, T.frameDeriv i g x * T.frameDeriv i τ x = 0 := by
    rcases eq_or_ne (φ x) 0 with hx | hx
    · rw [hx, zero_mul]
    · obtain ⟨h1, h2, -⟩ := h x (subset_closure hx)
      simp [funext_iff.1 h1, h2, Pi.single_apply]
  obtain ⟨G, hG⟩ := T.exists_stretch_gradients hφ hg hτ fun x => by simp [h1]
  obtain ⟨G', hG'⟩ := T.exists_stretch_gradients hψ hτ hg fun x => by
    simp [mul_comm (T.frameDeriv _ τ x), div_mul_eq_mul_div, h1]
  refine ⟨G' * G * G', fun x hx => by simp [hG, hG', hx], fun x hx => ?_⟩
  obtain ⟨h2, h3, i, hi⟩ := h x (subset_closure hx)
  set w : Fin n → ℝ := fun i => T.frameDeriv i.succ g x
  have h4 : (fun i => T.frameDeriv i g x) = Fin.cons 0 w := funext (Fin.cases h3 fun _ => rfl)
  have h5 : s x = w ⬝ᵥ w := by
    simp only [s, Fin.sum_univ_succ, h3, zero_mul, zero_add]
    rfl
  have h6 : w ≠ 0 := fun h => hi <| (congrFun h4 i).trans <| h ▸ Fin.cases rfl (fun _ => rfl) i
  have h7 : G.toFun x = planeMatrix w !![1, 0; φ x, 1] := by
    rw [hG, planeMatrix_lower, h2, h4, ← Matrix.smul_vecMulVec, sub_self]
    congr 2
    exact funext (Fin.cases (mul_zero _) fun _ => rfl)
  have h8 : G'.toFun x = planeMatrix w !![1, -φ x; 0, 1] := by
    rw [hG', planeMatrix_upper, h2, h4, h5, neg_div]
  have h9 : turnMatrix (φ x) = !![1, -φ x; 0, 1] * !![1, 0; φ x, 1] * !![1, -φ x; 0, 1] := by
    rw [turnMatrix, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ring_nf
  rw [Stretch.mul_toFun, Stretch.mul_toFun, h7, h8, h9, planeMatrix_mul _ _ h6,
    planeMatrix_mul _ _ h6]

/-- **Times with another speed**: the speed `κ` of the time `τ` is one where its gradient is not the
first vector of the frames. -/
theorem MetricFrame.exists_stretch_speed (T : MetricFrame I X (n + 1)) {κ τ : X → ℝ}
    (hκ : IsSmoothFunction I κ) (hκ0 : ∀ x, 0 < κ x) (hτ : IsSmoothFunction I τ)
    (h : ∀ x, κ x ≠ 1 → (fun i => T.frameDeriv i τ x) = Pi.single 0 1) :
    ∃ G : T.Stretch, ∀ x, G.toFun x = 1 + (κ x - 1) • Matrix.single 0 0 1 := by
  obtain ⟨G, hG⟩ := T.exists_stretch_gradients (φ := fun x => κ x - 1)
    (hκ.sub contMDiff_const) hτ hτ fun x => by
      by_cases hx : κ x = 1
      · simp [hx]
      · simp [funext_iff.1 (h x hx), Pi.single_apply, hκ0 x]
  refine ⟨G, fun x => ?_⟩
  by_cases hx : κ x = 1
  · simp [hG, hx]
  · rw [hG, h x hx, Matrix.single_eq_single_vecMulVec_single]

end FurtherProofs.Orbifold
