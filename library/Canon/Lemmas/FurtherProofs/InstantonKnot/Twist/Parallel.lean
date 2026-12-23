/-
Parallel sections of a bundle of quaternion algebras where they do not commute.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# Parallel sections which do not commute

Two quaternions which do not commute generate all quaternions.  So if two parallel sections over a
connected open set do not commute, every value at a point belongs to a parallel section.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_parallel_of_not_hasTwist`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A subspace which contains `1`, two quaternions which do not commute, and their product contains
all quaternions. -/
private theorem eq_top_of_mul_ne_mul {K : Submodule ℝ ℍ[ℝ]} {a b : ℍ[ℝ]} (h1 : 1 ∈ K) (ha : a ∈ K)
    (hb : b ∈ K) (hab : a * b ∈ K) (h : a * b ≠ b * a) : K = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun p hp => ?_)
  by_contra h0
  have h2 (q : ℍ[ℝ]) (hq : q ∈ K) := (Submodule.mem_orthogonal _ _).1 hp q hq
  have h3 := h2 _ h1
  have h4 := h2 _ ha
  have h5 := h2 _ hb
  have h6 := h2 _ hab
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] at h3 h4 h5 h6
  have h7 : p.re = 0 := by linarith
  rw [h7] at h4 h5 h6
  have h8 : p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 ≠ 0 := fun h8 => h0 (Quaternion.normSq_eq_zero.1 (by
    rw [Quaternion.normSq_def', h7]
    linarith))
  -- the imaginary part of `a * b - b * a` vanishes
  have h9 : a.imJ * b.imK - a.imK * b.imJ = 0 := (mul_eq_zero_iff_left h8).1 (by
    linear_combination p.imI * (h6 - a.re * h5 - b.re * h4) -
      (p.imJ * a.imK - p.imK * a.imJ) * h5 + (p.imJ * b.imK - p.imK * b.imJ) * h4)
  have h10 : a.imK * b.imI - a.imI * b.imK = 0 := (mul_eq_zero_iff_left h8).1 (by
    linear_combination p.imJ * (h6 - a.re * h5 - b.re * h4) -
      (p.imK * a.imI - p.imI * a.imK) * h5 + (p.imK * b.imI - p.imI * b.imK) * h4)
  have h11 : a.imI * b.imJ - a.imJ * b.imI = 0 := (mul_eq_zero_iff_left h8).1 (by
    linear_combination p.imK * (h6 - a.re * h5 - b.re * h4) -
      (p.imI * a.imJ - p.imJ * a.imI) * h5 + (p.imI * b.imJ - p.imJ * b.imI) * h4)
  refine h (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Where parallel sections do not commute**, every value at a point belongs to a parallel
section. -/
theorem QuaternionBundle.exists_parallel_of_not_hasTwist {s : Set N} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hX : F.IsConnection X) (h : ¬ F.HasTwist s X) {y : N} (hy : y ∈ s)
    (q : ℍ[ℝ]) : ∃ f : N → ℍ[ℝ], (∀ x ∈ s, F.IsSmoothAt f x ∧ F.covForm X f x = 0) ∧ f y = q := by
  set G := F.recentre hX.1
  have hG (f : N → ℍ[ℝ]) : G.gradient f = F.covForm X f := gradient_recentre hX.1 f
  let P : Submodule ℝ (N → ℍ[ℝ]) :=
    { carrier := {f | ∀ x ∈ s, G.IsParallelAt f x}
      add_mem' := fun hf hg x hx => (hf x hx).add (hg x hx)
      zero_mem' := fun x _ => ⟨MetricBundle.isSmooth_zero.isSmoothAt x,
        MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])⟩
      smul_mem' := fun a f hf x hx => (hf x hx).const_smul a }
  have hone : 1 ∈ P := fun x _ => ⟨isSmooth_one.isSmoothAt x, PiLp.ext fun i => deriv_one⟩
  have hmul {f g : N → ℍ[ℝ]} (hf : f ∈ P) (hg : g ∈ P) : f * g ∈ P := fun x hx =>
    ⟨isSmoothAt_mul (hf x hx).1 (hg x hx).1, PiLp.ext fun i => by
      have h1 : G.deriv i f x = 0 := congrArg (· i) (hf x hx).2
      have h2 : G.deriv i g x = 0 := congrArg (· i) (hg x hx).2
      refine (deriv_mul (hf x hx).1.isDiffAt (hg x hx).1.isDiffAt).trans ?_
      rw [h1, h2, zero_mul, mul_zero, add_zero, PiLp.zero_apply]⟩
  have hP {f : N → ℍ[ℝ]} (hf : ∀ x ∈ s, F.IsSmoothAt f x ∧
      ∀ i, F.deriv i f x + X x i * f x - f x * X x i = 0) : f ∈ P := fun x hx =>
    ⟨(hf x hx).1, PiLp.ext fun i => by
      rw [hG, covForm_apply, Ring.lie_def, ← add_sub_assoc]
      exact (hf x hx).2 i⟩
  rw [HasTwist] at h
  push Not at h
  obtain ⟨f, g, hf, hg, x, hx, hfg⟩ := h
  have hfP := hP hf
  have hgP := hP hg
  have h1 : P.map (LinearMap.proj y) = ⊤ := eq_top_of_mul_ne_mul ⟨1, hone, rfl⟩ ⟨f, hfP, rfl⟩
    ⟨g, hgP, rfl⟩ ⟨f * g, hmul hfP hgP, rfl⟩ fun h1 =>
      hfg (MetricBundle.eqOn_of_isParallelAt hs hs' (hmul hfP hgP) (hmul hgP hfP) hy h1 hx)
  obtain ⟨f, hf, hfq⟩ := h1.symm ▸ Submodule.mem_top (x := q)
  exact ⟨f, fun x hx => ⟨(hf x hx).1, hG f ▸ (hf x hx).2⟩, hfq⟩

end FurtherProofs.InstantonKnot
