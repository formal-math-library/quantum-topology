/-
The linking number with the great circle of the 3-sphere as an angle.
-/
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# Linking with the great circle as winding

A link of two components of the 3-sphere whose first component is the great circle
`x₂ = x₃ = 0` has as linking number the number of times the last two coordinates of the second
component wind around the origin, for any polar form of these coordinates.

## Main results

* `Knot.SphereTube.angle_eq_add_sphereLinkingNumber_of_eq_greatCircle`: this formula.
-/

open scoped Manifold ContDiff
open Metric unitInterval

namespace Knot.SphereTube

/-- A positive tube around a component equal to the great circle has a meridian of winding
number one. -/
theorem groupEquivOfEq_meridianLoop_eq_one_of_frameDet_pos {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n)
    (hL : ∀ s, L i s = greatCircle 0 s)
    (h : 0 < Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    (hA : Set.range (L i) = Sphere3.greatCircle) :
    Sphere3.groupEquivOfEq hA (T.framingBase i)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i))) =
      Multiplicative.ofAdd 1 := by
  set f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
    fun p => (T i p : EuclideanSpace ℝ (Fin 4)) with hfdef
  have hf : ContDiff ℝ ∞ f := T.contDiff_coe i
  let q : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4)))
  have hq : ∀ y, q y = ⟨y 2, y 3⟩ := fun y => by
    apply Complex.ext <;> simp [q]
  have hf0 : ∀ s, f (s, 0) = !₂[Real.cos s, Real.sin s, 0, 0] := fun s => by
    show ((T i (s, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    rw [T.core, hL, coe_greatCircle]
  let incl : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  let hfun : ℂ → ℂ := fun w => q (f (0, w))
  have hD : HasFDerivAt hfun ((q.comp (fderiv ℝ f (0, 0))).comp incl) 0 := by
    have h1 : HasFDerivAt f (fderiv ℝ f (0, 0)) (incl 0) :=
      ((hf.differentiable (by simp)) _).hasFDerivAt
    exact (q.hasFDerivAt.comp (incl 0) h1).comp (0 : ℂ) incl.hasFDerivAt
  refine Sphere3.groupEquivOfEq_of_hasFDerivAt_pos hA
    (q.continuous.comp (hf.continuous.comp (by fun_prop)) : Continuous hfun) ?_ ?_ hD ?_
    (T.meridianLoop i) fun s => (hq _).symm
  · simp [hq, hf0]
    rfl
  · intro w hw _ h0
    refine T.apply_notMem_range i 0 hw ?_
    rw [hA]
    have h0' : (⟨f (0, w) 2, f (0, w) 3⟩ : ℂ) = 0 := (hq _).symm.trans h0
    exact ⟨congrArg Complex.re h0', congrArg Complex.im h0'⟩
  · have ht : fderiv ℝ f (0, 0) (1, 0) = !₂[0, 1, 0, 0] := by
      have hline : HasDerivAt (fun s : ℝ => (s, (0 : ℂ))) ((1 : ℝ), (0 : ℂ)) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
      have hd : HasFDerivAt f (fderiv ℝ f (0, 0)) ((0 : ℝ), (0 : ℂ)) :=
        ((hf.differentiable (by simp)) _).hasFDerivAt
      ext k
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hd.comp_hasDerivAt (0 : ℝ) hline)
      have h2 : HasDerivAt (fun s : ℝ => f (s, 0) k)
          ((!₂[0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) k) (0 : ℝ) := by
        simp only [hf0]
        fin_cases k
        · simpa using Real.hasDerivAt_cos 0
        · simpa using Real.hasDerivAt_sin 0
        · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      exact h1.unique h2
    have hv : f (0, 0) = !₂[1, 0, 0, 0] := by simpa using hf0 0
    have h' : 0 < (Matrix.of fun (a b : Fin 4) =>
        (![f (0, 0), fderiv ℝ f (0, 0) (1, 0), fderiv ℝ f (0, 0) (0, 1),
          fderiv ℝ f (0, 0) (0, Complex.I)] a) b).det := h
    rw [Tube.det_rows, ht, hv] at h'
    have hcoord : ∀ w : ℂ, ((q.comp (fderiv ℝ f (0, 0))).comp incl) w =
        ⟨fderiv ℝ f (0, 0) (0, w) 2, fderiv ℝ f (0, 0) (0, w) 3⟩ := fun w => hq _
    rw [hcoord, hcoord]
    simpa using h'

/-- **Linking with the great circle is winding.**  If the first component of a link of two
components is the great circle, and the last two coordinates of the second component are
`ρ cos Θ` and `ρ sin Θ` with `ρ > 0` and `Θ` continuous, then `Θ` grows over a period by `2π`
times the linking number. -/
theorem angle_eq_add_sphereLinkingNumber_of_eq_greatCircle
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hL : ∀ s, L 0 s = greatCircle 0 s) (Θ ρ : ℝ → ℝ) (hΘ : Continuous Θ) (hρ : ∀ s, 0 < ρ s)
    (h2 : ∀ s, (L 1 s : EuclideanSpace ℝ (Fin 4)) 2 = ρ s * Real.cos (Θ s))
    (h3 : ∀ s, (L 1 s : EuclideanSpace ℝ (Fin 4)) 3 = ρ s * Real.sin (Θ s)) :
    Θ (2 * Real.pi) = Θ 0 + L.sphereLinkingNumber 0 1 * (2 * Real.pi) := by
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hframe : 0 < Tube.frameDet (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) :=
    (Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0)
  have hfun : (L 0 : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = greatCircle 0 := funext hL
  have hA : Set.range (L 0) = Sphere3.greatCircle := by rw [hfun, range_greatCircle]
  have hmem : ∀ s, L 1 s ∈ (Set.range (L 0))ᶜ := fun s ⟨u, hu⟩ =>
    absurd (L.injective hu).1 (by decide)
  let x : ↥(Set.range (L 0))ᶜ := ⟨L 1 0, hmem 0⟩
  let l : Path x x :=
    { toFun := fun s => ⟨L 1 (2 * Real.pi * s), hmem _⟩
      continuous_toFun := Continuous.subtype_mk ((L.contMDiff 1).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        show L 1 (2 * Real.pi * ((0 : I) : ℝ)) = L 1 0
        simp
      target' := by
        apply Subtype.ext
        show L 1 (2 * Real.pi * ((1 : I) : ℝ)) = L 1 0
        simpa using L.periodic 1 0 }
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one)
  have : PathConnectedSpace ↥(Set.range (L 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range 0)
  let δ : Path x (T.framingBase 0) := PathConnectedSpace.somePath _ _
  have key := T.monoidHom_component_eq_sphereLinkingNumber (j := 1) (by decide) hframe l
    (T.meridianLoop 0) δ (fun s => rfl) (fun s => rfl)
    (Sphere3.groupEquivOfEq hA (T.framingBase 0)).toMonoidHom
    (groupEquivOfEq_meridianLoop_eq_one_of_frameDet_pos T 0 hL hframe hA)
  simp only [MulEquiv.coe_toMonoidHom, Sphere3.groupEquivOfEq_transport] at key
  have h := (Sphere3.groupEquivOfEq_eq_iff hA l
    ⟨fun s => Θ (2 * Real.pi * s), by fun_prop⟩ (fun s => ρ (2 * Real.pi * s)) (fun s => hρ _)
    (fun s => h2 _) (fun s => h3 _) _).1 key
  simpa using h

end Knot.SphereTube
