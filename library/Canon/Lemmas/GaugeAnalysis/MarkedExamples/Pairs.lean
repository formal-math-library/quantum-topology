/-
Isomorphic and inequivalent marked connections on one bundle.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Canon.Lemmas.GaugeAnalysis.ConvexCharts

/-!
# Two pairs of marked connections

On the trivial bundle of space, whatever the marking, the rotation of the frames by the angle
`x 0` is an isomorphism from the product connection to the connection `-J dx₀`: it lifts to the
quaternions of half the angle.  No isomorphism carries the product connection to `x₁ J dx₀`,
whose curvature is not zero.

## Main results

* `GaugeAnalysis.MarkedExamples.isIso_rotation`: two different connections that are isomorphic.
* `GaugeAnalysis.MarkedExamples.not_isIso_shear`: two inequivalent connections on one bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame FarTopology.Excision.CircleModel
open GaugeAnalysis.ConvexCharts GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace GaugeAnalysis.MarkedExamples

/-- The components `f J dx₀`. -/
def axialForm (f : Coord 3 → ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => if μ = 0 then f x • generator else 0

theorem hasFDerivAt_coord (x : Coord 3) :
    HasFDerivAt (fun y : Coord 3 => y 0) (EuclideanSpace.proj (0 : Fin 3) : Coord 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt

/-- The partial derivatives of the rotation by the first coordinate. -/
theorem pderiv_rotation (x : Coord 3) (μ : Fin 3) :
    pderiv μ (fun y : Coord 3 => rotation (y 0)) x =
      if μ = 0 then generator * rotation (x 0) else 0 := by
  have h := (hasDerivAt_rotation (x 0)).hasFDerivAt.comp x (hasFDerivAt_coord x)
  rw [pderiv]
  erw [h.fderiv]
  fin_cases μ <;> simp

/-- The forms `f J dx₀` with smooth `f` are connections of the trivial bundle. -/
theorem isConnection_axialForm {f : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    trivialBundle.IsConnection (axialForm f) := by
  refine ⟨fun i μ => ?_, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · by_cases h : μ = 0
    · simp only [axialForm, h, if_true]
      exact (hf.smul contDiff_const).contDiffOn
    · simpa [axialForm, h] using contDiffOn_const
  · dsimp only [axialForm]
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr _ μ
    obtain ⟨e, he⟩ := smoothAtlas_lift hl hr
    have hJ : jacobian ψ r = 1 := by
      rw [← jacobian_id r]
      ext a b
      simp [jacobian, e.fderiv_eq]
    fin_cases μ <;> simp [axialForm, hJ, he, trivialBundle, pderiv, Matrix.one_apply,
      zero_smul_end]

/-- The rotation of the frames by `x 0` is an automorphism of the trivial bundle that carries the
product connection to `-J dx₀`, and it lifts: two different marked connections that are
isomorphic, for any marking. -/
theorem isIso_rotation {U w : Set (Coord 3)} {c c' : MarkedConnection (smoothAtlas 3) U w}
    {L : SpinLift trivialBundle (U \ (∅ ∪ w))} {hL : L.IsMarking U w}
    {h₀ : trivialBundle.IsConnection (axialForm 0)}
    {h₁ : trivialBundle.IsConnection (axialForm (-1))}
    (hc : c = ⟨trivialBundle, axialForm 0, h₀, L, hL⟩)
    (hc' : c' = ⟨trivialBundle, axialForm (-1), h₁, L, hL⟩) :
    c.IsIso c' fun _ x => rotation (x 0) := by
  subst hc hc'
  have hlift : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, x = y →
      L.lift p q x y = 1 ∨ L.lift p q x y = -1 := fun p hp q hq x hx y hy e =>
    eq_or_neg_of_lifts (L.liftsRotation p hp q hq x hx y hy e) liftsRotation_one
  refine ⟨⟨fun _ => ?_, fun _ x _ => isRotation_rotation _, fun _ _ x y _ _ e => ?_⟩,
    fun _ x _ μ => ?_, fun p q x y => L.lift p q x y * halfAngle (x 0), ?_, ?_, ?_⟩
  · have hd : ContDiff ℝ ∞ rotation := by
      rw [show rotation = fun s => _ from funext rotation_eq]
      exact (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
        (Real.contDiff_sin.smul contDiff_const)
    exact (hd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).contDiffOn
  · obtain rfl : x = y := e
    simp [trivialBundle]
  · rw [pderiv_rotation]
    have hneg : (-1 : ℝ) • generator = -generator := neg_one_smul ℝ generator
    fin_cases μ <;> simp [axialForm, zero_smul_end, hneg, neg_mul_end3]
  · intro p hp q hq x hx y hy e _
    exact lifts_mul (L.liftsRotation p hp q hq x hx y hy e) (liftsRotation_halfAngle (x 0))
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h1 h2 h3 _
    obtain rfl : x = x' := h1
    have hcomm : halfAngle (x 0) * L.lift p p' x x = L.lift p p' x x * halfAngle (x 0) := by
      rcases hlift p hp p' hp' x hx x hx' rfl with h | h <;> simp [h]
    show L.lift p' q' x y' * halfAngle (x 0) * L.lift p p' x x =
      L.lift q q' y y' * (L.lift p q x y * halfAngle (x 0))
    rw [mul_assoc, hcomm, ← mul_assoc, ← mul_assoc,
      L.lift_comp p hp p' hp' q' hq' x hx x hx' y' hy' rfl h3,
      L.lift_comp p hp q hq q' hq' x hx y hy y' hy' h2 (h2.symm.trans h3)]
  · intro p hp q hq V ψ hl
    exact ((L.continuousOn_lift p hp q hq V ψ hl).mono fun r hr => ⟨hr.1, hr.2.1⟩).mul
      (continuous_halfAngle.comp (PiLp.continuous_apply 2 _ 0)).continuousOn

/-- No isomorphism carries the product connection to `x₁ J dx₀`. -/
theorem not_isIso_shear {U w : Set (Coord 3)} {c c' : MarkedConnection (smoothAtlas 3) U w}
    (hc : c.form = axialForm 0) (hc' : c'.form = axialForm fun x => x 1)
    (τ : FrameZeroForm (smoothAtlas 3)) : ¬ c.IsIso c' τ := by
  rintro ⟨⟨hs, hr, -⟩, hcar, -⟩
  have hd : Differentiable ℝ (τ ()) := fun x =>
    ((hs ()).differentiableOn (by simp)).differentiableAt (univ_mem' fun _ => mem_univ _)
  have he : ∀ x μ, pderiv μ (τ ()) x =
      -((if μ = 0 then x 1 • generator else 0) * τ () x) := by
    intro x μ
    have h := hcar () x (mem_univ _) μ
    rw [hc, hc'] at h
    simp only [axialForm, Pi.zero_apply, zero_smul_end, ite_self, mul_zero, zero_sub] at h
    rw [h, neg_neg]
  have hline : ∀ (g : ℝ → Coord 3) (μ : Fin 3), (∀ t, HasDerivAt g (EuclideanSpace.single μ 1) t) →
      ∀ t, HasDerivAt (fun s => τ () (g s))
        (-((if μ = 0 then g t 1 • generator else 0) * τ () (g t))) t := fun g μ hg t => by
    rw [← he]
    exact (hd (g t)).hasFDerivAt.comp_hasDerivAt t (hg t)
  have hg : ∀ (x₀ : Coord 3) (μ : Fin 3) (t : ℝ),
      HasDerivAt (fun s => x₀ + s • (EuclideanSpace.single μ 1 : Coord 3))
        (EuclideanSpace.single μ 1) t := fun x₀ μ t => by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single μ (1 : ℝ) : Coord 3)).const_add
      x₀
  have hconst : ∀ t : ℝ, τ () (pt t 1 0) = τ () (pt t 0 0) := fun t => by
    have h : ∀ s, HasDerivAt
        (fun r => τ () (pt t 0 0 + r • (EuclideanSpace.single 1 1 : Coord 3))) 0 s := fun s => by
      simpa [neg_mul_end3] using hline _ 1 (hg (pt t 0 0) 1) s
    have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) 1 0
    convert e using 2 <;> exact coord_ext fun k => by fin_cases k <;> simp
  have e0 : ∀ b s : ℝ, pt 0 b 0 + s • (EuclideanSpace.single 0 1 : Coord 3) = pt s b 0 :=
    fun b s => coord_ext fun k => by fin_cases k <;> simp
  have h1 := hline _ 0 (hg (pt 0 1 0) 0) 0
  have h0 := hline _ 0 (hg (pt 0 0 0) 0) 0
  simp only [e0] at h1 h0
  simp only [pt_one, if_true, one_smul, zero_smul_end, hconst] at h1 h0
  have e := h1.unique h0
  rw [zero_mul, neg_zero, neg_eq_zero] at e
  have hgen : generator = 0 := by
    rw [← mul_one generator, ← mul_star_of_isRotation (hr () (pt 0 0 0) (mem_univ _)),
      ← mul_assoc, e, zero_mul]
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) hgen
  simp [generator, ofMatrix_apply] at this

end GaugeAnalysis.MarkedExamples

end
