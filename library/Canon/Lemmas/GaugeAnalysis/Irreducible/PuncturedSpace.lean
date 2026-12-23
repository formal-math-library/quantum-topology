/-
Additive homotopy invariants of the paths in space less a line.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Meridian
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Invariants of paths round an axis

Let `Θ` be an additive homotopy invariant of the paths in space less a line.  It has the same value
on all circles round the line, and if this value is zero it is the difference of the values of a
potential at the ends of a path.

## Main results

* `GaugeAnalysis.exists_monodromy`: the value on the circles round the axis.
* `FloerAnalysis.IsPathInvariant.eq_sub_of_forall_nhds`: local potentials are potentials.
-/

open Set Filter Topology FloerAnalysis
open scoped Real unitInterval

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G]
  {Θ : ∀ ⦃x y : X⦄, Path x y → G}

/-- The invariant of the images of paths. -/
theorem IsPathInvariant.map (hΘ : IsPathInvariant Θ) {T : Type*}
    [TopologicalSpace T] {f : T → X} (hf : Continuous f) :
    IsPathInvariant fun (x y : T) (p : Path x y) => Θ (p.map hf) where
  trans p q := by rw [Path.map_trans, hΘ.trans]
  homotopic h := hΘ.homotopic (h.map ⟨f, hf⟩)

/-- Multiples of an invariant. -/
theorem IsPathInvariant.nsmul (hΘ : IsPathInvariant Θ) (n : ℕ) :
    IsPathInvariant fun (x y : X) (p : Path x y) => n • Θ p where
  trans p q := by rw [hΘ.trans, nsmul_add]
  homotopic h := by rw [hΘ.homotopic h]

/-- **Local potentials are potentials.** -/
theorem IsPathInvariant.eq_sub_of_forall_nhds (hΘ : IsPathInvariant Θ) {b : X → G}
    (h : ∀ x, ∃ N ∈ 𝓝 x, ∀ (y z : X) (p : Path y z), (∀ t, p t ∈ N) → Θ p = b z - b y) {x y : X}
    (p : Path x y) : Θ p = b y - b x := by
  obtain ⟨a, ha⟩ := GaugeAnalysis.exists_potential_of_simplyConnected hΘ p.continuous_extend
  have h1 : IsLocallyConstant fun s => a s - b (p.extend s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨N, hN, h2⟩ := h (p.extend s)
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (p.continuous_extend.continuousAt hN)
    filter_upwards [Metric.ball_mem_nhds s hr] with s' hs'
    have h4 := h2 _ _ ((Path.segment s s').map p.continuous_extend) fun t => h3 <| by
      rw [Path.segment_apply]
      exact (convex_ball s r).segment_subset (Metric.mem_ball_self hr) hs'
        (segment_eq_image_lineMap ℝ s s' ▸ ⟨t.1, t.2, rfl⟩)
    rw [ha] at h4
    exact sub_eq_sub_iff_sub_eq_sub.1 h4
  have h2 := h1.apply_eq_of_preconnectedSpace 1 0
  rw [p.extend_one, p.extend_zero] at h2
  rw [← sub_eq_sub_iff_sub_eq_sub.2 h2, ← ha 0 1 (Path.segment 0 1)]
  exact IsPathInvariant.congr Θ _ _ fun t => by simp [Path.segment_apply, AffineMap.lineMap_apply]

end FloerAnalysis

namespace GaugeAnalysis

/-- Space less a line. -/
abbrev OffAxis : Type := {z : ℂ // z ≠ 0} × ℝ

/-- Logarithmic coordinates of space less a line. -/
private def expMap (q : ℂ × ℝ) : OffAxis := (⟨Complex.exp q.1, Complex.exp_ne_zero _⟩, q.2)

private theorem continuous_expMap : Continuous expMap := by
  unfold expMap
  fun_prop

/-- **The value on the circles round the axis.**  If it is zero the invariant has a potential. -/
theorem exists_monodromy {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃x y : OffAxis⦄, Path x y → G}
    (hΘ : IsPathInvariant Θ) :
    ∃ m : G, (∀ (r s : ℝ) {x y : OffAxis} (p : Path x y), 0 < r →
      (∀ t : I, (p t).1.1 = r * Complex.exp (2 * π * t * Complex.I) ∧ (p t).2 = s) → Θ p = m) ∧
        (m = 0 → ∃ a : OffAxis → G, ∀ (x y : OffAxis) (p : Path x y), Θ p = a y - a x) := by
  obtain ⟨a, ha⟩ := exists_potential_of_simplyConnected hΘ continuous_expMap
  set τ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1 + 2 * π * Complex.I, q.2) with hτ
  have hτc : Continuous τ := by fun_prop
  have h1 (q : ℂ × ℝ) : expMap (τ q) = expMap q :=
    Prod.ext (Subtype.ext (Complex.exp_periodic q.1)) rfl
  have h2 (q : ℂ × ℝ) : a (τ q) - a q = a (τ 0) - a 0 := by
    have h3 := ha 0 q (PathConnectedSpace.somePath 0 q)
    have h4 := ha _ _ ((PathConnectedSpace.somePath 0 q).map hτc)
    rw [IsPathInvariant.congr Θ _ ((PathConnectedSpace.somePath 0 q).map continuous_expMap)
      fun t => h1 _, h3] at h4
    exact sub_eq_sub_iff_sub_eq_sub.1 h4.symm
  refine ⟨a (τ 0) - a 0, fun r s x y p hr hp => ?_, fun h0 => ?_⟩
  · rw [← h2 (Real.log r, s), ← ha _ _ (Path.segment _ _)]
    refine IsPathInvariant.congr Θ _ _ fun t => Prod.ext (Subtype.ext ?_) ?_
    · have h3 : Complex.exp (Real.log r) = r := by
        rw [← Complex.ofReal_exp, Real.exp_log hr]
      rw [(hp t).1, ← h3, ← Complex.exp_add]
      refine congrArg Complex.exp ?_
      simp [Path.segment_apply, AffineMap.lineMap_apply, hτ]
      ring
    · refine (hp t).2.trans (Eq.symm ?_)
      show (Path.segment ((Real.log r : ℂ), s) (τ (Real.log r, s)) t).2 = s
      simp [Path.segment_apply, AffineMap.lineMap_apply, hτ]
  · have h3 (s : ℝ) : Function.Periodic (fun z => a (z, s)) (2 * π * Complex.I) := fun z =>
      sub_eq_zero.1 ((h2 (z, s)).trans h0)
    have h4 (z : ℂ) (s : ℝ) : a (Complex.log (Complex.exp z), s) = a (z, s) := by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (Complex.exp_log (Complex.exp_ne_zero z))
      rw [hn]
      exact (h3 s).int_mul n z
    set b : OffAxis → G := fun x => a (Complex.log x.1, x.2)
    refine ⟨b, fun x y p => ?_⟩
    obtain ⟨L, hL, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts
      ⟨fun t => (p t).1, by fun_prop⟩ (Complex.log x.1) <| Subtype.ext <| by
        simp [Complex.exp_log x.1.2]
    let q : Path (L 0, (p 0).2) (L 1, (p 1).2) := ⟨⟨fun t => (L t, (p t).2), by fun_prop⟩, rfl, rfl⟩
    have h5 (t : I) : expMap (q t) = p t := Prod.ext (congrFun hL t) rfl
    have h6 (t : I) : b (p t) = a (q t) := by
      rw [← h5 t]
      exact h4 _ _
    have h7 := ha _ _ q
    rw [IsPathInvariant.congr Θ _ p h5] at h7
    exact h7.trans (congrArg₂ (· - ·) ((h6 1).symm.trans (congrArg b p.target))
      ((h6 0).symm.trans (congrArg b p.source)))

end GaugeAnalysis
