/-
The index of a class of triangles through the crossing values at its vertices.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FactorizationHomology.ModelDisk

/-!
# The index identity for triangles

For three tethered systems and data whose zeros are joined to the basepoint off the circles, the
number `μ - 2 n_z` of a class of triangles from `x`, `y` to `v` is the sum of the crossing values at
`x` and at `y`, less that at `v` and `d/2`, less the pairing of the differences of the positions at
`x` and at `y`, at the angles of boundary lifts of a representative.

## Main results

* `FloerTheory.AbsoluteGrading.exists_lift_through`: boundary angles through prescribed ones.
* `FloerTheory.AbsoluteGrading.shiftedIndex_eq_of_lifts`: the identity.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
  HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The angles of a boundary lift may be moved by whole turns to pass through given angles of the
same tuple. -/
theorem exists_lift_through {e : Fin d → Circle → S} (he : IsCurveFamily e)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ} {w : Fin d → ℝ → ℝ}
    (hw : IsBoundaryLift e u t₀ t₁ w) {t : ℝ} (ht : t ∈ Icc t₀ t₁) {θ : Fin d → ℝ}
    (hθ : mk (fun k => e k (Circle.exp (θ k))) =
      diskExtension u (Complex.exp (t * Complex.I))) :
    ∃ w', IsBoundaryLift e u t₀ t₁ w' ∧ (fun k => w' k t) = θ := by
  have h := MaslovUnique.eq_of_forall_mem (fun p p' => (mk_fibres p p').1)
    (c := fun k => range (e k)) he.disjoint (p := fun k => e k (Circle.exp (w k t)))
    (p' := fun k => e k (Circle.exp (θ k))) (fun k => mem_range_self _) (fun k => mem_range_self _)
    ((hw.2 t ht).trans hθ.symm)
  choose m hm using fun k => Circle.exp_eq_exp.1 (he.injective k (congrFun h k))
  refine ⟨fun k r => w k r + m k * (2 * π), ⟨fun k => (hw.1 k).add continuousOn_const,
    fun r hr => ?_⟩, funext fun k => (hm k).symm⟩
  rw [← hw.2 r hr]
  exact congrArg mk (funext fun k => congrArg (e k) (Circle.exp_eq_exp.2 ⟨m k, rfl⟩))

variable [RiemannSurface S] [Nonempty S] {I : IndexData S} {W : Set S} {z : S}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- **The index identity for triangles**, at the angles of boundary lifts of a representative. -/
theorem shiftedIndex_eq_of_lifts (hI : IsIndexData I W z) (hA : IsSystemData I W z a)
    (hB : IsSystemData I W z b) (hC : IsSystemData I W z c) (hab : Crosses a b)
    (hbc : Crosses b c) (hac : Crosses a c) {τa τb τc : Tether S d}
    (hτa : IsTether I.push I.time W a z τa) (hτb : IsTether I.push I.time W b z τb)
    (hτc : IsTether I.push I.time W c z τc)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    (hsum : ∑ q ∈ I.zeros, I.sign q = 4 * (2 - 2 * (d : ℤ)))
    (hconn : ∀ q ∈ I.zeros, ∃ δ : ℝ → S, Continuous δ ∧ δ 0 = z ∧ δ 1 = q ∧
      ∀ t, δ t ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {va vc vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift c u (π / 2) π vc) (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    {ax av cv cy bY bx : Fin d → ℝ} (hax : ax = fun k => va k (-(π / 2)))
    (hav : av = fun k => va k (π / 2)) (hcv : cv = fun k => vc k (π / 2))
    (hcy : cy = fun k => vc k π) (hbY : bY = fun k => vb k π)
    (hbx : bx = fun k => vb k (3 * π / 2)) {F : ℤ}
    (hF : HasShiftedIndex z (Quot.mk _ ⟨u, hu⟩ :
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) F) :
    (∀ Q : Chain S, IsPushable I.push I.time W Q → (∀ f, chainBoundary f Q = 0) →
        pairing I.push I.time ((position τa a ax - position τb b bx) +
          (position τb b bY - position τc c cy) - (position τa a av - position τc c cv)) Q = 0) ∧
      (F : ℚ) = crossingValue I τa τb a b ax bx + crossingValue I τb τc b c bY cy -
        crossingValue I τa τc a c av cv - (d : ℚ) / 2 -
        pairing I.push I.time (position τa a ax - position τb b bx)
          (position τb b bY - position τc c cy) := by
  obtain ⟨μ, m, hμ, hm, rfl⟩ := hF
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hπ := Real.pi_pos
  have hax' : mk (fun k => a k (Circle.exp (ax k))) = x := by
    rw [hax]
    exact (hva.2 _ (left_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
      ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx)
  have hbY' : mk (fun k => b k (Circle.exp (bY k))) = y := by
    rw [hbY]
    exact (hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy)
  have hav' : mk (fun k => a k (Circle.exp (av k))) = v := by
    rw [hav]
    exact (hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
      ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv)
  obtain ⟨n, μ', FR, FH, sH, nR, nH, hn, hnm, hμ', hFR, hnR, hH, hHg, hFH, hnH, eμ⟩ :=
    exists_triangle_data hA.family hB.family hC.family hab hbc hac hI.field hA.im_ne_zero
      hB.im_ne_zero hC.im_ne_zero hu hax' hbY' hav'
  have hz : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hA.basepoint_notMem h, hB.basepoint_notMem h, hC.basepoint_notMem h]
  obtain ⟨e₁, e₂⟩ := windings_eq_interiorValue hI hA hB hC hτa hτb hτc hu hxW hyW hvW hva hvc hvb
    hn hFR hH hHg hFH hnR hnH hax hav hcv hcy hbY hbx
  have hnz : ∀ q ∈ I.zeros, n q = n z := fun q hq => by
    obtain ⟨δ, hδ, hδ₀, hδ₁, hoff⟩ := hconn q hq
    rw [← hδ₀, ← hδ₁]
    exact (winding_eq_of_path hA.family hB.family hC.family hu hn hδ hoff).symm
  refine ⟨e₂, ?_⟩
  have hm' := hnm z hz m hm
  have hZ : ((∑ q ∈ I.zeros, I.sign q * n q : ℤ) : ℚ) = 4 * (2 - 2 * (d : ℚ)) * n z := by
    rw [Finset.sum_congr rfl fun q hq => by rw [hnz q hq], ← Finset.sum_mul, hsum]
    push_cast
    exact rfl
  rw [hμ' μ hμ, eμ, hm']
  simp only [crossingValue]
  push_cast at e₁ hZ ⊢
  linarith

end FloerTheory.AbsoluteGrading
