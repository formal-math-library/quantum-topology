/-
Systems of loops over the complement of a link with explicit data.
-/
import Canon.InstantonFloer.Natural.TamePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TimeBump

/-!
# Systems of loops over the complement of a link

The closed curves of a cylinder function form a system of loops in a manifold over the complement of
the link.  For estimates that hold for many cylinder functions at once its other data are written
down: they depend on the curves, the model connection and a small number only.

## Main definitions

* `FurtherProofs.InstantonKnot.discCut`: a cut-off function in the unit disc.
* `FurtherProofs.InstantonKnot.LoopSystem.IsStandard`: the systems of loops with these data.
* `FurtherProofs.InstantonKnot.LoopSystem.HasSize`: the size of such a system.
-/

open scoped Manifold ContDiff Quaternion NNReal
open SingularInstanton Metric Set
open FurtherProofs.InstantonKnot.Official (timeBump)

noncomputable section

namespace SingularInstanton.IsCylinderSize

variable {G : Gram} {A₀ : Form} {l : ℕ} {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
  {f : (Fin l → ℍ[ℝ]) → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ} {s t : ℝ}
  (h : IsCylinderSize G A₀ q f μ m s)

include h

theorem natCast_le : l ≤ s := h.1

theorem function : HasDerivBound (closedBall 0 1) m s f := h.2.1

theorem density : HasDerivBound univ m s μ := h.2.2.1

theorem density_eq_zero (y : EuclideanSpace ℝ (Fin 2)) (hy : 1 - s⁻¹ ≤ ‖y‖) : μ y = 0 :=
  h.2.2.2.1 y hy

theorem curve_eq (j j' : Fin l) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hτ : |τ| ≤ s⁻¹)
    (hy : ‖y‖ ≤ 1) : q j τ y = q j' τ y :=
  h.2.2.2.2.1 j j' τ y hτ hy

theorem curve (j : Fin l) : HasDerivBound {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} m s
    fun p => (q j p.1 p.2, fun a => A₀ a (q j p.1 p.2), fun a b => G (q j p.1 p.2) a b) :=
  h.2.2.2.2.2.1 j

theorem norm_le (j : Fin l) (p v : ℝ × EuclideanSpace ℝ (Fin 2)) (hp : ‖p.2‖ < 1) :
    ‖v‖ ≤ s * ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) p v‖ :=
  h.2.2.2.2.2.2.1 j p v hp

theorem one_le_det (j : Fin l) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ < 1) :
    1 ≤ s * (G (q j τ y)).det :=
  h.2.2.2.2.2.2.2 j τ y hy

/-- Larger numbers are sizes, too. -/
theorem mono (hs : 0 < s) (hst : s ≤ t) : IsCylinderSize G A₀ q f μ m t := by
  refine ⟨h.natCast_le.trans hst, fun k hk x hx => (h.function k hk x hx).trans hst,
    fun k hk y hy => (h.density k hk y hy).trans hst,
    fun y hy => h.density_eq_zero y ((sub_le_sub_left (inv_anti₀ hs hst) 1).trans hy),
    fun j j' τ y hτ => h.curve_eq j j' τ y (hτ.trans (inv_anti₀ hs hst)),
    fun j k hk z hz => (h.curve j k hk z hz).trans hst,
    fun j z v hz => (h.norm_le j z v hz).trans (by gcongr), fun j τ y hy => ?_⟩
  have h1 := h.one_le_det j τ y hy
  exact h1.trans (mul_le_mul_of_nonneg_right hst (pos_of_mul_pos_right (one_pos.trans_le h1)
    hs.le).le)

end SingularInstanton.IsCylinderSize

namespace FurtherProofs.InstantonKnot

/-- A function on the plane which is one on the disc of radius `1 - r` and zero off the disc of
radius `1 - r / 2`. -/
def discCut (r : ℝ) (y : Plane) : ℝ :=
  Real.smoothTransition (((1 - r / 2) ^ 2 - ‖y‖ ^ 2) / ((1 - r / 2) ^ 2 - (1 - r) ^ 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {ι : Type}

namespace LoopSystem

/-- The loops of the system `S` lie over the part `V` of the sphere, its gauges are the transports
of the connection `A₀` along them, and its core is the disc of radius `1 - r`. -/
structure IsStandard (S : LoopSystem F ι) (V : Set ℍ[ℝ]) (A₀ : Form) (p : N → ℍ[ℝ]) (r : ℝ) :
    Prop where
  mem (j : ι) (z : ℝ × Plane) : p (S.loop j z) ∈ V
  domain_eq : S.domain = univ
  turn_eq (j : ι) (z : ℝ × Plane) (v : ℍ[ℝ]) : (S.gauge j).turn z v =
    star (PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, z.2))) z.1) * v *
      PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, z.2))) z.1
  core_eq : S.core = closedBall 0 (1 - r)
  width_eq : S.width = r / 2
  bump_eq (z : ℝ × Plane) : S.bump z = timeBump z.1 * discCut r z.2
  monodromy_eq (j : ι) (y : Plane) : S.monodromy j y =
    discCut r y • PropertyP.transport (alongCurve A₀ fun t => p (S.loop j (t, y))) (2 * Real.pi)

/-- The system of loops `S` has standard data, and `s` bounds over the open unit disc the
derivatives up to the order `m` of the curves, and of the connection `A₀` and the metric with the
Gram matrices `G` along them. -/
structure HasSize (S : LoopSystem F ι) (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (p : N → ℍ[ℝ]) (m : ℕ)
    (s : ℝ≥0) : Prop where
  one_le : 1 ≤ s
  exists_isStandard : ∃ r, S.IsStandard V A₀ p r ∧ r ≤ 1 ∧ 1 ≤ s * r
  curve (j : ι) : HasDerivBound {z : ℝ × Plane | ‖z.2‖ < 1} m s fun z =>
    (p (S.loop j z), fun a => A₀ a (p (S.loop j z)), fun a b => G (p (S.loop j z)) a b)
  norm_le (j : ι) (z v : ℝ × Plane) : ‖z.2‖ < 1 →
    ‖v‖ ≤ s * ‖fderiv ℝ (fun z => p (S.loop j z)) z v‖
  one_le_det (j : ι) (z : ℝ × Plane) : ‖z.2‖ < 1 → 1 ≤ s * (G (p (S.loop j z))).det

theorem HasSize.mono {S : LoopSystem F ι} {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {p : N → ℍ[ℝ]}
    {m k : ℕ} {s : ℝ≥0} (h : S.HasSize V G A₀ p m s) (hk : k ≤ m) : S.HasSize V G A₀ p k s :=
  { h with curve := fun j i hi => h.curve j i (hi.trans hk) }

end LoopSystem

end FurtherProofs.InstantonKnot
