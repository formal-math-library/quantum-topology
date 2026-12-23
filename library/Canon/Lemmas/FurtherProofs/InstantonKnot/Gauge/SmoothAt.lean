/-
Sections which are smooth at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product

/-!
# Smoothness of sections at a point

Local gauge transformations are sections which are smooth on a part of the manifold only.  A section
is smooth at a point if it is so in one gauge about the point, and then it is smooth there in every
gauge.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothAt`: smoothness of a section at a point.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothAt_iff`: smoothness in any gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_iff`: smooth sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothAt_mul`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothAt_inv`: products and inverses.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']

namespace MetricBundle

variable {F : MetricBundle T V} {f g : M → V} {x : M} {k : T.Index}

variable (F) in
/-- The section `f` is smooth at `x`. -/
def IsSmoothAt (f : M → V) (x : M) : Prop :=
  ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read (T.index x) f) x

/-- Smoothness at a point depends on the section near the point. -/
theorem IsSmoothAt.congr_of_eventuallyEq (hf : F.IsSmoothAt f x) (h : g =ᶠ[𝓝 x] f) :
    F.IsSmoothAt g x :=
  ContMDiffAt.congr_of_eventuallyEq hf (h.mono fun _ hy => congrArg _ hy)

theorem IsSmoothAt.isDiffAt (hf : F.IsSmoothAt f x) : F.IsDiffAt f x :=
  ContMDiffAt.mdifferentiableAt hf (by simp)

theorem IsSmooth.isSmoothAt (hf : F.IsSmooth f) (x : M) : F.IsSmoothAt f x :=
  hf.contMDiffAt (T.mem_source_index x)

theorem isSmoothAt_trivial : (trivial T V).IsSmoothAt f x ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ f x := Iff.rfl

/-- The length of a section is continuous where the section is smooth. -/
theorem IsSmoothAt.continuousAt_norm (hf : F.IsSmoothAt f x) : ContinuousAt (fun y => ‖f y‖) x :=
  (ContMDiffAt.continuousAt hf).norm.congr (Eventually.of_forall fun y => (F.turn _ y).norm_map _)

variable [FiniteDimensional ℝ V]

/-- **Smoothness in any gauge.** -/
theorem isSmoothAt_iff (hk : x ∈ T.source k) :
    F.IsSmoothAt f x ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) x :=
  ⟨contMDiffAt_read hk (T.mem_source_index x), contMDiffAt_read (T.mem_source_index x) hk⟩

theorem isSmooth_iff : F.IsSmooth f ↔ ∀ x, F.IsSmoothAt f x :=
  ⟨fun h => h.isSmoothAt, fun h => isSmooth_of_forall fun x => ⟨_, T.mem_source_index x, h x⟩⟩

end MetricBundle

variable {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f g : M → V}
  {h : M → V'} {x : M} [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [FiniteDimensional ℝ V'] in
theorem IsParallel.isSmoothAt {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (hf : F.IsSmoothAt f x) :
    F'.IsSmoothAt (fun y => L (f y)) x :=
  (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq
    (hL.read_eventuallyEq (T.mem_source_index x) f)

theorem IsParallelPairing.isSmoothAt {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (hf : F.IsSmoothAt f x) (hh : F'.IsSmoothAt h x) : F''.IsSmoothAt (fun y => B (f y) (h y)) x :=
  (B.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
    (ContMDiffAt.prodMk_space hf hh)).congr_of_eventuallyEq
      (hB.read_eventuallyEq (T.mem_source_index x) f h)

namespace MetricBundle

variable {φ : M → ℝ}

theorem IsSmoothAt.smul (hφ : ContMDiffAt I 𝓘(ℝ) ∞ φ x) (hf : F.IsSmoothAt f x) :
    F.IsSmoothAt (fun y => φ y • f y) x := F.isParallelPairing_smul.isSmoothAt hφ hf

omit [FiniteDimensional ℝ V] in
theorem IsSmoothAt.add (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x) :
    F.IsSmoothAt (fun y => f y + g y) x :=
  (ContMDiffAt.add hf hg).congr_of_eventuallyEq (Eventually.of_forall fun _ => map_add _ _ _)

end MetricBundle

namespace QuaternionBundle

variable {Q : QuaternionBundle T} {f g : M → ℍ[ℝ]}

theorem isSmoothAt_mul (hf : Q.IsSmoothAt f x) (hg : Q.IsSmoothAt g x) :
    Q.IsSmoothAt (fun y => f y * g y) x := Q.isParallelPairing_mul.isSmoothAt hf hg

theorem isSmoothAt_inv (hf : Q.IsSmoothAt f x) (h0 : f x ≠ 0) :
    Q.IsSmoothAt (fun y => (f y)⁻¹) x := by
  have h1 : Q.read (T.index x) (fun y => (f y)⁻¹) = fun y => (Q.read (T.index x) f y)⁻¹ :=
    funext fun y => Q.turn_inv _ y _
  have h2 : Q.read (T.index x) f x ≠ 0 := (map_ne_zero_iff _ (Q.turn _ x).injective).2 h0
  have h3 : ContDiffAt ℝ ∞ Inv.inv (Q.read (T.index x) f x) := by
    simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ h2)
  rw [MetricBundle.IsSmoothAt, h1]
  exact h3.comp_contMDiffAt hf

end QuaternionBundle

end FurtherProofs.InstantonKnot
