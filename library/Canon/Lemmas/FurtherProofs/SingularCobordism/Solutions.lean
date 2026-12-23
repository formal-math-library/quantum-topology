/-
Solutions of the perturbed equation of anti-self-duality over a cobordism, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.SingularCobordism.Classes
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual

/-!
# Solutions over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  A
singular connection solves the perturbed equation of anti-self-duality over the complement of the
surface and a sheet if it does so over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.IsPathTermOf`: the perturbation of the equation.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.isSolution_iff`: the solutions.
-/

open scoped Manifold Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  {P : ℝ → Form → Form} {Q : (X → FormSpace) → X → FormSpace} {a : X → FormSpace} {x : X}

/-- The term `Q` over the orbifold is the term `P` of the equation over the cobordism. -/
def IsPathTermOf (F : QuaternionBundle T) (W : ℝ → Set ℍ[ℝ]) (R : Gram4) (A₀ : PairPath)
    (r : X → ℝ × ℍ[ℝ]) (P : ℝ → Form → Form) (Q : (X → FormSpace) → X → FormSpace) : Prop :=
  ∀ (A : PairPath) (a : X → FormSpace), F.IsConnection a →
    (∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x) →
      ∀ x, (r x).2 ∈ W (r x).1 → Q a x = readValue R r (fun t => (0, P t (A t).2)) x

namespace IsCobordism

variable [I.Boundaryless] (h : IsCobordism W G A₀ R F r) (ha : F.IsConnection a)
  (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x)
  (hs : ∀ μ, IsSmoothOver W (component (A - A₀) μ))
include h ha hA hs

/-- **The self-dual part of the curvature** over the complement. -/
theorem selfDualCurvature_eq (hx : (r x).2 ∈ W (r x).1) (i : Fin 3) :
    F.selfDualCurvature a i x =
      R (r x).1 (r x).2 0 0 • ∑ b : Fin 3, R (r x).1 (r x).2 i.succ b.succ •
        selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) (r x).1 b
          (r x).2 := by
  have hx' : (r (proj (lift x : Cover I X))).2 ∈ W (r (proj (lift x : Cover I X))).1 := by
    rwa [proj_lift]
  have h1 : a ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] readPath R (r ∘ proj) (A - A₀) := by
    filter_upwards [h.isThin_complement.isClosed.isOpen_compl.mem_nhds (not_not.2 hx')] with z hz
      using hA _ (not_not.1 hz)
  have h2 := h.isReading.selfDualCurvature_readPath h.isSmoothOver hs hx' i
  simp only [add_sub_cancel, Function.comp_apply, proj_lift] at h2
  have h3 := QuaternionBundle.selfDualCurvature_proj (ha.1.isDiffAt (proj (lift x : Cover I X))) i
  rw [proj_lift] at h3
  rw [← h2, ← h3]
  simp only [InstantonKnot.QuaternionBundle.selfDualCurvature,
    InstantonKnot.QuaternionBundle.curvature_congr h1]

/-- **Solutions** over the complement and over the orbifold. -/
theorem isSolution_iff (hP : IsPathTermOf F W R A₀ r P Q) (hQ : F.values.IsSmooth (Q a)) :
    F.IsSolution Q a ↔ ∀ t k, ∀ x ∈ W t,
      selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) t k x +
        P t (A t).2 k x = 0 := by
  let N : PairPath := fun t => (0, fun k x =>
    selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) t k x + P t (A t).2 k x)
  have h1 {x : X} (hx : (r x).2 ∈ W (r x).1) (i : Fin 3) :
      F.selfDualCurvature a i x + Q a x i.succ = readValue R r N x i.succ := by
    rw [h.selfDualCurvature_eq ha hA hs hx, hP A a ha hA x hx]
    simp [readValue, N, smul_add, Finset.sum_add_distrib]
  refine ⟨fun h2 t k q hq => ?_, fun h2 => ⟨ha, fun i x => ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.mem_range hq
    have hx' : (r x).2 ∈ W (r x).1 := by rwa [hx]
    have h3 : readValue R r N x = readValue R r 0 x :=
      PiLp.ext (Fin.cases (by simp [readValue, N]) fun i =>
        (h1 hx' i).symm.trans ((h2.selfDualCurvature_add i x).trans (by simp [readValue])))
    have h4 := congrArg (fun v => v.2 k) (h.valueAt_eq_of_readValue hx' h3)
    rw [hx, valueAt, valueAt, show toQuaternion (Quaternion.linearIsometryEquivTuple q) = q from
      Quaternion.linearIsometryEquivTuple.symm_apply_apply q] at h4
    exact h4
  · have h3 := (QuaternionBundle.isSmooth_selfDualCurvature ha.1).add hQ
    have h4 : (PropertyP.selfDualForm (F.selfDualCurvature a) + Q a) ∘ (proj : Cover I X → X) =
        0 := by
      refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense h3
        (MetricBundle.isSmooth_zero (F := F.values)) h.dense fun y hy =>
          PiLp.ext (Fin.cases ?_ fun i => (h1 hy i).trans ?_)
      · have h5 : Q a (proj y) 0 = 0 := congrArg (fun v : FormSpace => v 0) (hP A a ha hA _ hy)
        exact (congrArg (0 + ·) h5).trans (add_zero 0)
      · simp [readValue, N, h2 _ _ _ hy]
    have h5 := congrArg (fun v : FormSpace => v i.succ) (congrFun h4 (lift x))
    rw [Function.comp_apply, proj_lift] at h5
    exact h5

end IsCobordism

end FurtherProofs.Orbifold
