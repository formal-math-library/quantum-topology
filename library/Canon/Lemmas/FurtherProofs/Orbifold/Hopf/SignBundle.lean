/-
Flat bundles over the quotient of a manifold by two signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial

/-!
# The bundle of two signs

Pairs of signs act on a manifold, and on the quaternions by the conjugations by `i`, `j` and `k`.
So the trivial bundle of quaternions is a flat bundle over the quotient.  The stabiliser of a point
acts on the fibre without kernel.

## Main definition

* `FurtherProofs.Orbifold.IsFiniteQuotient.signBundle`: the bundle.

## Main results

* `FurtherProofs.Orbifold.IsFiniteQuotient.curvature_signBundle`: it is flat.
* `FurtherProofs.Orbifold.IsFiniteQuotient.isTwistedAt_signBundle`: the singular points.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Filter

noncomputable section

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MulAction (ℤˣ × ℤˣ) N] {X : Type*} [TopologicalSpace X]
  {p : N → X} {h : IsFiniteQuotient I (ℤˣ × ℤˣ) p} {n : ℕ} {T : InstantonKnot.MetricFrame I N n}
  (hT : ∀ g, T.IsIsometry T (h.move g))

/-- Two signs act on the trivial bundle. -/
theorem isAction_signTurn :
    IsAction hT (InstantonKnot.QuaternionBundle.trivial T).toMetricBundle
      fun g _ => signTurn g.1 g.2 :=
  isAction_trivial hT fun _ _ v => (signTurn_signTurn _ _ _ _ v).symm

variable [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **The bundle of two signs.** -/
def signBundle : letI := h.orbifoldSpace; QuaternionBundle (metricFrame hT) :=
  quaternionBundle (isAction_signTurn hT) fun g _ => signTurn_map_mul g.1 g.2

/-- The bundle is flat. -/
theorem curvature_signBundle (i j : Fin n) (x : X) :
    letI := h.orbifoldSpace
    (signBundle hT).curvature 0 i j x = 0 := by
  let _ := h.orbifoldSpace
  let F := (signBundle hT).onCover
  have h1 (k : (coverFrame hT).Index) (i : Fin n) (y : N) : F.form k i y = 0 := by
    show ∑ j, (spin hT (h.base y) y * (spin hT k.2 y)ᵀ) i j •
      (0 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) = 0
    exact Finset.sum_eq_zero fun _ _ => smul_zero _
  have h2 (k) (i : Fin n) (y) : F.potential k i y = 0 :=
    (congrArg InstantonKnot.innerPart (h1 k i y)).trans (by
      ext
      exacts [rfl, zero_div 2, zero_div 2, zero_div 2])
  have h3 (k) : F.localForm k 0 = fun _ _ => 0 := by
    funext i y
    simp [InstantonKnot.QuaternionBundle.localForm, h2]
  show F.curvature 0 i j (h.lift x) = 0
  simp [InstantonKnot.QuaternionBundle.curvature, h3, PropertyP.curvature, PropertyP.extDeriv,
    Manifold.frameDeriv_fun_const, Ring.lie_def]

variable [I.Boundaryless]

/-- The values of smooth sections are kept by the stabiliser. -/
theorem signTurn_apply_of_isSmoothAt {f : X → ℍ[ℝ]} {x : X} {g : ℤˣ × ℤˣ}
    (hg : g • h.lift x = h.lift x) :
    letI := h.orbifoldSpace
    (signBundle hT).IsSmoothAt f x → signTurn g.1 g.2 (f x) = f x := by
  let _ := h.orbifoldSpace
  intro hf
  let φ (y : N) : ℍ[ℝ] := signTurn (h.base y).1 (h.base y).2 (f (p y))
  have h1 : ContinuousAt φ (h.lift x) := by
    have h2 := (IsAction.isSmoothAt_coverBundle (hU := isAction_signTurn hT) (φ := f ∘ p)).1 hf
    exact (InstantonKnot.MetricBundle.isSmoothAt_trivial.1 h2).continuousAt
  have h2 : φ (h.lift x) = f x := by
    simp only [φ]
    rw [h.base_lift, h.proj_lift, Prod.fst_one, Prod.snd_one, signTurn_one]
    rfl
  have h3 : Tendsto (g • · : N → N) (𝓝 (h.lift x)) (𝓝 (h.lift x)) := by
    have := (h.contMDiff_smul g).continuous.tendsto (h.lift x)
    rwa [hg] at this
  have h4 := tendsto_nhds_unique_of_frequently_eq (h1.tendsto.comp h3)
    (((signTurn g.1 g.2).continuous.tendsto _).comp h1.tendsto)
    ((mem_closure_iff_frequently.1 (OrbifoldSpace.dense_regular (I := I) (X := X) (h.lift x))).mono
      fun (y : N) hy => ?_)
  · rw [h2] at h4
    exact h4.symm
  · show signTurn (h.base (g • y)).1 (h.base (g • y)).2 (f (p (g • y))) = signTurn g.1 g.2 (φ y)
    rw [h.base_smul (.inl hy), ← h.eq_iff.2 ⟨g, rfl⟩]
    exact (signTurn_signTurn _ _ _ _ _).symm

/-- At a point which all signs keep, imaginary sections vanish. -/
theorem apply_eq_zero_of_isSmoothAt {f : X → ℍ[ℝ]} {x : X}
    (hx : ∀ g : ℤˣ × ℤˣ, g • h.lift x = h.lift x) (h0 : (f x).re = 0) :
    letI := h.orbifoldSpace
    (signBundle hT).IsSmoothAt f x → f x = 0 := by
  intro hf
  have h1 (g : ℤˣ × ℤˣ) := (signTurn_apply g.1 g.2 _).symm.trans
    (signTurn_apply_of_isSmoothAt hT (hx g) hf)
  have h2 := congrArg QuaternionAlgebra.imI (h1 (1, -1))
  have h3 := congrArg QuaternionAlgebra.imJ (h1 (-1, 1))
  have h4 := congrArg QuaternionAlgebra.imK (h1 (1, -1))
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2 h3 h4
  ext
  exacts [h0, by simp; linarith, by simp; linarith, by simp; linarith]

/-- **The singular points** are those where the isotropy acts on the fibre. -/
theorem isTwistedAt_signBundle {x : X} {g : ℤˣ × ℤˣ} (hg : g • h.lift x = h.lift x) (h1 : g ≠ 1) :
    letI := h.orbifoldSpace
    (signBundle hT).toMetricBundle.IsTwistedAt x := by
  let _ := h.orbifoldSpace
  refine ⟨⟨0, 1, 1, 1⟩, fun f hf hv => h1 ?_⟩
  have h2 := (signTurn_apply g.1 g.2 _).symm.trans (hv ▸ signTurn_apply_of_isSmoothAt hT hg hf)
  have h3 := congrArg QuaternionAlgebra.imI h2
  have h4 := congrArg QuaternionAlgebra.imJ h2
  simp at h3 h4
  exact Prod.ext h4 h3

end FurtherProofs.Orbifold.IsFiniteQuotient
