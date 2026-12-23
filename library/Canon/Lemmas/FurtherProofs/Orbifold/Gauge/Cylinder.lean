/-
The product of the line with a Riemannian orbifold, and bundles over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Product

/-!
# Cylinders over Riemannian orbifolds

The cylinder over a Riemannian orbifold has the frame of the slice behind the direction of the line.
A bundle with connection over the slice is pulled back to it.  Sections are functions `f (t, x)`,
their derivative along the line is the derivative in `t`, and the others are those of the slices.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.cylinder`: the cylinder.
* `FurtherProofs.Orbifold.MetricBundle.cylinder`,
  `FurtherProofs.Orbifold.QuaternionBundle.cylinder`: bundles pulled back.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.cylinder_deriv_zero`,
  `FurtherProofs.Orbifold.MetricBundle.cylinder_deriv_succ`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- The moves of the cylinder match what those of the slice match. -/
theorem OrbifoldSpace.IsMatched.of_prod {m : Move I X} {p : ℝ × Cover I X}
    (h : IsMatched (I := 𝓘(ℝ, ℝ).prod I) (X := ℝ × X) m p) : IsMatched m p.2 :=
  ⟨h.1.2, h.2.imp And.right fun h => ⟨congrArg Prod.snd h.1, h.2⟩⟩

/-- The fields of a gauge of the cylinder. -/
private theorem gauge_cylinder (T : InstantonKnot.MetricFrame I (Cover I X) n) (k : T.Index)
    (i : Fin (n + 1)) (p : ℝ × Cover I X) : T.cylinder.gauge k i p =
      ((Fin.cons 1 0 : Fin (n + 1) → ℝ) i,
        (Fin.cons 0 fun i => T.gauge k i p.2 : Fin (n + 1) → E) i) := by
  refine (InstantonKnot.sum_smul_cylinderFrame _ p).trans ?_
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl rfl) i
  show ∑ j, (0 : ℝ) • (T.frame j p.2 : E) = 0
  exact Finset.sum_eq_zero fun j _ => zero_smul ℝ (T.frame j p.2 : E)

private theorem MetricFrame.mfderiv_cylinder_gauge (T : MetricFrame I X n) {m : Move I X}
    {k : T.cover.Index} (i : Fin (n + 1)) {p : ℝ × Cover I X} (h : p.2 ∈ (move m).source)
    (hk : p.2 ∈ T.cover.source k) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (Prod.map id (move m)) p
      (T.cover.cylinder.gauge k i p) =
        T.cover.cylinder.gauge (T.carry m k) i (Prod.map id (move m) p) := by
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (Prod.map id (move m)) p =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv I I (move m) p.2) := by
    rw [mfderiv_prodMap mdifferentiableAt_id (((contMDiffOn_move m).contMDiffAt
      ((move m).open_source.mem_nhds h)).mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (T.cover.cylinder.gauge k i p)) h1).trans ?_
  rw [gauge_cylinder, gauge_cylinder]
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
  · exact map_zero (mfderiv I I (move m) p.2)
  · exact T.mfderiv_gauge i h hk

/-- **The cylinder** over a Riemannian orbifold. -/
def MetricFrame.cylinder (T : MetricFrame I X n) :
    MetricFrame (𝓘(ℝ, ℝ).prod I) (ℝ × X) (n + 1) where
  cover := T.cover.cylinder
  carry := T.carry
  mem_source_carry h hk := T.mem_source_carry h.2 hk
  mfderiv_gauge i h hk := T.mfderiv_cylinder_gauge i h.2 hk
  turn_carry h hk := congrArg InstantonKnot.cylinderTurn (T.turn_carry h.of_prod hk)

variable {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A bundle over the slice pulled back to the cylinder.** -/
def MetricBundle.cylinder (F : MetricBundle T V) : MetricBundle T.cylinder V where
  cover := F.cover.cylinder
  turn_carry h hk := F.turn_carry h.of_prod hk
  form_carry i h hk := by
    refine Fin.cases rfl (fun i => ?_) i
    exact F.form_carry i h.of_prod hk

/-- A bundle of quaternion algebras over the slice pulled back to the cylinder. -/
def QuaternionBundle.cylinder (F : QuaternionBundle T) : QuaternionBundle T.cylinder where
  toMetricBundle := F.toMetricBundle.cylinder
  turn_mul k p := F.turn_mul k p.2
  form_mul k i p v w := by
    refine Fin.cases ?_ (fun i => F.form_mul k i p.2 v w) i
    show (0 : ℍ[ℝ]) = 0 * w + v * 0
    simp

namespace MetricBundle

variable {F : MetricBundle T V} {f : ℝ × X → V} {p : ℝ × X}

/-- The slices of a smooth section are smooth. -/
theorem IsSmooth.slice (hf : F.cylinder.IsSmooth f) (t : ℝ) : F.IsSmooth fun x => f (t, x) :=
  InstantonKnot.MetricBundle.IsSmooth.slice (F := F.cover) hf t

/-- **The derivative of a section in the direction of the line.** -/
theorem cylinder_deriv_zero (hf : F.cylinder.IsDiffAt f p) :
    F.cylinder.deriv 0 f p = _root_.deriv (fun t => f (t, p.2)) p.1 :=
  (InstantonKnot.MetricBundle.cylinder_deriv_zero (F := F.cover) hf.lift).trans
    (congrArg (fun x => _root_.deriv (fun t => f (t, x)) p.1) (proj_lift p.2))

/-- A differentiable section is differentiable along the line. -/
theorem hasDerivAt_cylinder (hf : F.cylinder.IsDiffAt f p) :
    HasDerivAt (fun t => f (t, p.2)) (F.cylinder.deriv 0 f p) p.1 :=
  (congrArg (fun x => HasDerivAt (fun t => f (t, x)) (F.cylinder.deriv 0 f p) p.1)
    (proj_lift p.2)).mp (InstantonKnot.MetricBundle.hasDerivAt_cylinder (F := F.cover) hf.lift)

/-- **The derivatives of a section in the directions of the slices.** -/
theorem cylinder_deriv_succ (hf : F.cylinder.IsDiffAt f p) (i : Fin n) :
    F.cylinder.deriv i.succ f p = F.deriv i (fun x => f (p.1, x)) p.2 :=
  InstantonKnot.MetricBundle.cylinder_deriv_succ (F := F.cover) hf.lift i

end MetricBundle

end FurtherProofs.Orbifold
