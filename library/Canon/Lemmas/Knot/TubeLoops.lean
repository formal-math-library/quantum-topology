/-
Loops on the boundary torus of a tube: the meridian bounds a disc, and the parallel of a tube of
a knot reads the framing.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The meridian and the parallel of a tube as loops of the complement

Loops of the complement of a link are given by their values on a boundary torus of a tube.

* `Knot.Tube.map_val_meridian_eq_one`: a loop of the complement that runs around the meridian
  `s ↦ T i (0, e^{2π i s})` is null-homotopic in the ambient manifold, since it bounds the disc
  `w ↦ T i (0, w)` of the tube.
* `Knot.Tube.isZeroFramed_iff_abelianization_of_eq_one`: a tube of a knot is zero-framed exactly
  when a loop of the knot complement that runs once along the parallel `s ↦ T 0 (2π s, 1)` is
  trivial in the abelianised group of the knot.
* `FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl`: the change of base point along a
  constant path between two equal points.
-/

open scoped Manifold
open unitInterval

namespace FundamentalGroup

/-- Between two equal base points, the change of base point along the constant path carries the
class of a loop to the class of the loop with the same points. -/
theorem fundamentalGroupMulEquivOfPath_cast_refl {X : Type*} [TopologicalSpace X] {x y : X}
    (hxy : x = y) (γ : Path x x) (γ' : Path y y) (h : ∀ s, γ s = γ' s) :
    fundamentalGroupMulEquivOfPath ((Path.refl y).cast hxy rfl)
      (fromPath (Path.Homotopic.Quotient.mk γ)) = fromPath (Path.Homotopic.Quotient.mk γ') := by
  subst hxy
  obtain rfl : γ = γ' := Path.ext (funext h)
  exact fundamentalGroupMulEquivOfPath_refl _

end FundamentalGroup

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The loop `s ↦ e^{2π i s}` of the complex plane at the point `1`. -/
noncomputable def circleLoop : Path (1 : ℂ) 1 where
  toFun s := Complex.exp (2 * Real.pi * s * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- A loop of the complement of a link that runs around the meridian `s ↦ T i (0, e^{2π i s})` of
a tube is null-homotopic in the ambient manifold: it bounds the disc `w ↦ T i (0, w)`. -/
theorem map_val_meridian_eq_one (T : Tube L) (i : Fin n) {y : L.complement} (γ : Path y y)
    (hγ : ∀ s : I, (γ s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    FundamentalGroup.map ⟨((↑) : L.complement → M), continuous_subtype_val⟩ y
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  have hcont : Continuous fun w : ℂ => T i (0, w) :=
    (T.contMDiff i).continuous.comp (by fun_prop)
  have hy : (y : M) = T i (0, 1) := by
    have h := hγ 0
    rw [γ.source] at h
    simpa using h
  have hc : circleLoop.Homotopic (Path.refl (1 : ℂ)) := SimplyConnectedSpace.paths_homotopic _ _
  have h1 : (γ.map (continuous_subtype_val (p := fun x : M => x ∈ L.complement))).Homotopic
      (Path.refl (y : M)) := by
    have h2 := hc.map ⟨fun w : ℂ => T i (0, w), hcont⟩
    have e1 : (γ.map (continuous_subtype_val (p := fun x : M => x ∈ L.complement))) =
        (circleLoop.map hcont).cast hy hy := by
      ext s
      exact hγ s
    have e2 : Path.refl (y : M) = ((Path.refl (1 : ℂ)).map hcont).cast hy hy := by
      ext s
      exact hy
    rw [e1, e2]
    exact h2
  exact Quotient.sound h1

/-- The complement of a knot is the complement of the image of its only component. -/
theorem coe_complement_knot (K : Link (𝓡 3) M 1) :
    (K.complement : Set M) = (Set.range (K 0))ᶜ := by
  show K.carrierᶜ = _
  congr 1
  ext x
  simp [Link.carrier, Fin.exists_fin_one]

/-- A tube of a knot is zero-framed exactly when a loop of the knot complement that runs once
along the parallel `s ↦ T 0 (2π s, 1)` of the tube is trivial in the abelianised group of the
knot. -/
theorem isZeroFramed_iff_abelianization_of_eq_one {K : Link (𝓡 3) M 1} (T : Tube K)
    {y : K.complement} (γ : Path y y) (hγ : ∀ s : I, (γ s : M) = T 0 (2 * Real.pi * s, 1)) :
    T.IsZeroFramed ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  obtain rfl : y = ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩ := by
    apply Subtype.ext
    have h := hγ 0
    rw [γ.source] at h
    simpa using h
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ := Homeomorph.setCongr (coe_complement_knot K)
  let e : FundamentalGroup K.complement ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩ ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  have he : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0)) := by
    have hp : γ.map h.continuous = T.parallelLoop 0 := by
      ext s
      exact hγ s
    rw [← hp]
    rfl
  unfold IsZeroFramed parallelHomology
  rw [Fin.forall_fin_one, ← he, ← abelianizationCongr_of, MulEquiv.map_eq_one_iff]

end Tube

end Knot
