/-
A fibred knot of the 3-sphere has a surface bundle in the classical sense on its complement.
-/
import Canon.Lemmas.Knot.FibredSurfaceBundle
import Canon.Lemmas.Topology.ClassicalManifoldBundle
import Canon.Topology.FiberBundle.Classical

/-!
# The surface bundle of a fibred knot, in classical terms

A knot `K` that is fibred by Seifert surfaces (`Knot.IsFibred`) has a complement that is the
total space of a fibre bundle over the circle (`Bundle.IsFiberBundle`) whose fibre is a connected
surface (`Topology.IsManifoldWithBoundary 2`).  The complement may be given as the complement of
any set equal to the image of the knot, for instance the range of a map of the circle.

## Main results

* `Knot.IsFibred.exists_isFiberBundle`: the bundle.
* `Knot.apply_two_mul_arg_exp`, `Knot.range_two_mul_arg`: the knot run twice has the same image.
-/

open Set Metric Topology Bundle
open scoped Manifold ContDiff

namespace Knot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {K : Link (𝓡 3) M 1}

/-- **The surface bundle of a fibred knot.**  Let `K` be a knot, fibred by Seifert surfaces, in
a Hausdorff 3-manifold, and let `s` be a set equal to the image of `K`.  Then the complement of
`s` is the total space of a fibre bundle over the circle whose fibre is a connected surface: a
connected second countable Hausdorff space in which every point has an open neighbourhood homeomorphic to the
plane. -/
theorem IsFibred.exists_isFiberBundle (h : IsFibred K) {s : Set M} (hs : s = K.carrier) :
    ∃ (F : Type) (_ : TopologicalSpace F) (p : ↥sᶜ → Circle),
      Topology.IsManifoldWithBoundary 2 F ∧ ConnectedSpace F ∧ Bundle.IsFiberBundle F p := by
  obtain ⟨p, hp⟩ := h
  let φ : ↥sᶜ ≃ₜ ↥(K.carrierᶜ) := Homeomorph.setCongr (congrArg compl hs)
  refine ⟨↥(p ⁻¹' {(1 : Circle)}), inferInstance, p ∘ φ,
    haveI := hp.compactSpace
    haveI := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    Topology.isManifoldWithBoundary_of_forall_exists_chart (hp.exists_chart_fibre 1),
    hp.connectedSpace_fibre 1, fun z => ?_⟩
  obtain ⟨e, he⟩ := hp.exists_trivialization_fibre 1 z
  exact ⟨e.compHomeomorph φ, he⟩

/-- A `2π`-periodic function takes the same value at twice the argument of `e^{is}` and at
`2s`. -/
theorem apply_two_mul_arg_exp {X : Type*} {γ : ℝ → X} (hγ : Function.Periodic γ (2 * Real.pi))
    (s : ℝ) : γ (2 * Complex.arg (Circle.exp s)) = γ (2 * s) := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I]
  have h := self_sub_toIocMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  have e : 2 * toIocMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s =
      2 * s - (2 * toIocDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s) • (2 * Real.pi) := by
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat] at h ⊢
    linarith
  rw [e]
  exact hγ.sub_zsmul_eq _

omit [T2Space M] in
/-- The map of the circle that runs twice along a knot, `z ↦ K (2 arg z)`, has the image of the
knot as its range. -/
theorem range_two_mul_arg (K : Link (𝓡 3) M 1) :
    Set.range (fun z : Circle => K 0 (2 * Complex.arg (z : ℂ))) = K.carrier := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨0, _, rfl⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨Circle.exp (t / 2), ?_⟩
    rw [apply_two_mul_arg_exp (K.periodic 0), Subsingleton.elim i 0]
    congr 1
    ring

end Knot
