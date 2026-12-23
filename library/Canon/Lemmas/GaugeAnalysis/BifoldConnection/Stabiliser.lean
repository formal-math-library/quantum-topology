/-
The action of a stabiliser of order two on the fibre and on the connections of a bifold bundle.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# Order two along the singular set

A sign change `s` of a local group is a change of a chart to itself, and the change of frames along
it extends to a smooth `h` on the chart.  At a point fixed by `s` the value of `h` is a rotation of
square one, and it is not one when the stabiliser has order two: this is the order-two holonomy
around the singular set.  The law of a connection passes to the limit, so at such a point the
components of a connection commute with `h` or anticommute with it, up to the derivative of `h`,
as `s` keeps or reverses their coordinate.

## Main results

* `GaugeAnalysis.BifoldConnection.exists_stabiliserRotation`: the rotation of a stabiliser.
* `GaugeAnalysis.BifoldConnection.mul_stabiliser_eq`: connections at a fixed point.
* `GaugeAnalysis.BifoldConnection.commute_of_fixed`: the case of a constant change of frames.
* `GaugeAnalysis.BifoldConnection.not_isConnection_of_fixed`: forms which are no connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.BifoldConnection

variable {n : ℕ}

/-- The multiple by the sign `-1` is the negative. -/
theorem sign_smul_end (a : End3) : (((-1 : ℤˣ) : ℤ) : ℝ) • a = -a := by
  ext v
  simp

/-- The free points are dense. -/
theorem dense_setOf_isFree (T : Finset (Fin n)) : Dense {x : Coord n | IsFree T x} := by
  intro x
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun m => WithLp.toLp 2 fun k => if x k = 0 then 1 / ((m : ℝ) + 1) else x k,
    fun m s _ he => funext fun k => ?_, ?_⟩
  · rcases Int.units_eq_one_or (s k) with h | h
    · exact h
    · have := congrArg (fun y : Coord n => y k) he
      by_cases hk : x k = 0
      · simp [signAct, h, hk] at this
        have hp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        linarith
      · simp [signAct, h, hk] at this
        exact absurd (show x k = 0 by linarith) hk
  · have h : Tendsto (fun m : ℕ => fun k => if x k = 0 then 1 / ((m : ℝ) + 1) else x k) atTop
        (𝓝 fun k => x k) := tendsto_pi_nhds.2 fun k => by
      by_cases hk : x k = 0
      · simpa [hk] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · simp [hk]
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} (P : BifoldBundle A)

/-- Functions which are continuous on a chart and agree at its free points are equal on it. -/
theorem eqOn_domain {F : Type*} [TopologicalSpace F] [T2Space F] {i : A.Index}
    {f g : Coord n → F} (hf : ContinuousOn f (A.domain i)) (hg : ContinuousOn g (A.domain i))
    (h : ∀ r, A.IsRegularPoint i r → f r = g r) : EqOn f g (A.domain i) :=
  EqOn.of_subset_closure (s := A.domain i ∩ {r | IsFree (A.axes i) r}) h hf hg inter_subset_left
    ((dense_setOf_isFree (A.axes i)).open_subset_closure_inter (A.isOpen_domain i))

variable {P} {i : A.Index} {s : Fin n → ℤˣ} {x : Coord n} {h : Coord n → End3}

/-- At a point fixed by a sign change, the extended change of frames along it is a rotation of
square one; it is not one if the stabiliser has order two. -/
theorem stabiliserRotation_spec (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i)
    (hsx : signAct s x = x) (hc : ContinuousOn h (A.domain i))
    (hr : ∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r)) :
    IsRotation (h x) ∧ h x * h x = 1 ∧
      (s ≠ 1 → (∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) → h x ≠ 1) := by
  have hl := isLift_signAct _ hs
  have hreg : ∀ r, A.IsRegularPoint i r → A.IsRegularPoint i (signAct s r) := fun r hr' =>
    ⟨hl.2.2.1 hr'.1, fun t ht he => hr'.2 t ht (by
      ext k
      have := congrArg (fun y : Coord n => y k) he
      rcases Int.units_eq_one_or (s k) with e | e <;> simpa [signAct, e] using this)⟩
  have hinv : ∀ r, signAct s (signAct s r) = r := fun r => by
    ext k
    rcases Int.units_eq_one_or (s k) with e | e <;> simp [signAct, e]
  have hrot : ∀ r, A.IsRegularPoint i r → IsRotation (h r) := fun r hr' => by
    rw [hr r hr']
    exact P.isRotation i i _ _ hr' (hreg r hr') (hl.2.2.2.2 r hr'.1).symm
  have hst : EqOn (fun r => star (h r) * h r) (fun _ => (1 : End3)) (A.domain i) :=
    eqOn_domain ((contDiff_star.continuous.comp_continuousOn hc).mul hc)
      continuousOn_const fun r hr' => (hrot r hr').1
  have hdet : EqOn (fun r => (h r).det) (fun _ => (1 : ℝ)) (A.domain i) :=
    eqOn_domain (ContinuousLinearMap.continuous_det.comp_continuousOn hc) continuousOn_const
      fun r hr' => (hrot r hr').2
  have hsq : EqOn (fun r => h (signAct s r) * h r) (fun _ => (1 : End3)) (A.domain i) := by
    refine eqOn_domain ((hc.comp (contDiff_signAct s).continuous.continuousOn hl.2.2.1).mul hc)
      continuousOn_const fun r hr' => ?_
    have e := hl.2.2.2.2 r hr'.1
    rw [hr r hr', hr _ (hreg r hr'), hinv,
      P.transition_comp i i i r _ r hr' (hreg r hr') hr' e.symm e, P.transition_self i r hr']
  exact ⟨⟨hst hx, hdet hx⟩, by simpa [hsx] using hsq hx,
    fun h1 hst' => P.nontrivial_action i x hx s hs h1 hsx hst' _ h (A.isOpen_domain i) hx hc
      fun r _ hr' => hr r hr'⟩

/-- A stabiliser of order two acts on the fibre by an involution other than one: the value of a
smooth extension of the change of frames along it. -/
theorem exists_stabiliserRotation (P : BifoldBundle A) (hs : s ∈ signGroup (A.axes i))
    (h1 : s ≠ 1) (hx : x ∈ A.domain i) (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) :
    ∃ h : Coord n → End3, ContDiffOn ℝ ∞ h (A.domain i) ∧
      (∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r)) ∧
      IsRotation (h x) ∧ h x * h x = 1 ∧ h x ≠ 1 := by
  obtain ⟨h, hh, hr⟩ := P.exists_extension i i _ _ (isLift_signAct _ hs)
  have hr' : ∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r) :=
    fun r hr' => hr r hr'.1 hr'.2
  obtain ⟨a, b, c⟩ := stabiliserRotation_spec hs hx hsx hh.continuousOn hr'
  exact ⟨h, hh, hr', a, b, c h1 hst⟩

/-- The law of a connection at a point fixed by a sign change: the component along a coordinate is
carried to itself with the sign of the coordinate, up to the derivative of the change of frames. -/
theorem mul_stabiliser_eq {B : FrameOneForm A} (hB : P.IsConnection B)
    (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i) (hsx : signAct s x = x)
    (hh : ContDiffOn ℝ ∞ h (A.domain i))
    (hr : ∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r)) (μ : Fin n) :
    ((s μ : ℤ) : ℝ) • (B i x μ * h x) = h x * B i x μ - pderiv μ h x := by
  have hl := isLift_signAct _ hs
  have hc := hh.continuousOn
  have key : EqOn (fun r => ((s μ : ℤ) : ℝ) • (B i (signAct s r) μ * h r))
      (fun r => h r * B i r μ - pderiv μ h r) (A.domain i) := by
    refine eqOn_domain ((continuousOn_const (c := ((s μ : ℤ) : ℝ))).smul
        (((hB.1 i μ).continuousOn.comp (contDiff_signAct s).continuous.continuousOn hl.2.2.1).mul
          hc))
      ((hc.mul (hB.1 i μ).continuousOn).sub
        ((hh.continuousOn_fderiv_of_isOpen (A.isOpen_domain i) (by simp)).clm_apply
          continuousOn_const)) fun r hr' => ?_
    have e := hB.2.2.2 i i _ _ hl r hr'.1 hr'.2 μ
    have he : (fun t => P.transition i i t (signAct s t)) =ᶠ[𝓝 r] h := by
      filter_upwards [(A.isOpen_domain i).mem_nhds hr'.1,
        (isOpen_setOf_isFree (A.axes i)).mem_nhds hr'.2] with t ht ht'
      exact (hr t ⟨ht, ht'⟩).symm
    rw [jacobian_signAct, ← hr r hr', show pderiv μ (fun t => P.transition i i t (signAct s t)) r =
      pderiv μ h r from by rw [pderiv, pderiv, he.fderiv_eq]] at e
    rw [Finset.sum_eq_single μ
      (fun ν _ hν => by rw [Matrix.diagonal_apply_ne _ hν]; exact zero_smul ℝ (B i (signAct s r) ν))
      (fun h => absurd (Finset.mem_univ μ) h), Matrix.diagonal_apply_eq] at e
    exact (smul_mul_end3 _ _ _).symm.trans e
  simpa [hsx] using key hx

/-- Where the change of frames is constantly `g`, the components of a connection along fixed
coordinates commute with `g` and those along reversed coordinates anticommute with it. -/
theorem commute_of_fixed {B : FrameOneForm A} {g : End3} (hB : P.IsConnection B)
    (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i) (hsx : signAct s x = x)
    (hr : ∀ r, A.IsRegularPoint i r → P.transition i i r (signAct s r) = g) (μ : Fin n) :
    (s μ = 1 → B i x μ * g = g * B i x μ) ∧ (s μ = -1 → B i x μ * g = -(g * B i x μ)) := by
  have e := mul_stabiliser_eq hB hs hx hsx (h := fun _ => g) contDiffOn_const
    (fun r hr' => (hr r hr').symm) μ
  simp only [pderiv, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
    sub_zero] at e
  exact ⟨fun h1 => by simpa [h1] using e, fun h1 => neg_eq_iff_eq_neg.1
    (by rwa [h1, sign_smul_end] at e)⟩

/-- A form whose value at a fixed point, along a coordinate that the sign change keeps, does not
commute with the constant change of frames is no connection, however smooth and skew it is. -/
theorem not_isConnection_of_fixed {B : FrameOneForm A} {g : End3}
    (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i) (hsx : signAct s x = x)
    (hr : ∀ r, A.IsRegularPoint i r → P.transition i i r (signAct s r) = g) {μ : Fin n}
    (hμ : s μ = 1) (h : B i x μ * g ≠ g * B i x μ) : ¬ P.IsConnection B :=
  fun hB => h ((commute_of_fixed hB hs hx hsx hr μ).1 hμ)

end GaugeAnalysis.BifoldConnection

end
