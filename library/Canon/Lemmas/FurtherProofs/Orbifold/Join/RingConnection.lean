/-
Products of flat connections with the circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingArcs

/-!
# Products of flat connections with the circle

Let a bundle over the product of `S` and the circle come from `S`, where it has a flat connection.
The circle is the union of two arcs.  Over each of them the bundle has the product connection, and
translations of the line identify the two.  So the bundle has a flat connection.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.agreesAlong_of_turn_eq`: bundles with the same gauges.
* `FurtherProofs.Orbifold.Join.exists_isFlat`: **the flat connection**.
-/

open scoped Manifold ContDiff Quaternion Real Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Bundles with the same gauges agree. -/
theorem MetricBundle.agreesAlong_of_turn_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F F' : MetricBundle T V} (h : F'.cover.turn = F.cover.turn) :
    F'.AgreesAlong F (.refl X) where
  isPositive := (AgreesAlong.refl F).isPositive
  isCovered x _ := ⟨_, fun _ => .refl ℝ V, isLift_refl x, fun k l y _ hk hl => by
    refine (F.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact ContinuousLinearMap.ext fun v =>
      congrArg (fun t => F.cover.turn k z ((t l z).symm v)) h, fun _ _ => rfl⟩

namespace Join

variable {S : Type*} [TopologicalSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [OrbifoldSpace I (S × Circle)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S]
  {n : ℕ} {T : MetricFrame I (S × Circle) (n + 1)} {TS : MetricFrame I' S n}
  {G : QuaternionBundle TS} {F : QuaternionBundle T}

/-- Two arcs are identified by translations. -/
private theorem isIdentification_times {j i : OpenPartialHomeomorph (ℝ × S) (S × Circle)}
    (hj : ∀ p, j p = (p.2, Circle.exp (-(2 * π * p.1))))
    (hi : ∀ p, i p = (p.2, Circle.exp (-(2 * π * p.1)))) :
    G.cylinder.toMetricBundle.IsIdentification G.cylinder.toMetricBundle (j.trans i.symm) := by
  refine .of_forall_exists fun x hx => ?_
  have h1 : i (i.symm (j x)) = j x := i.right_inv hx.2
  have h2 := (hi _).symm.trans (h1.trans (hj x))
  obtain ⟨m, hm⟩ := circleExp_eq_iff.1 (Prod.ext_iff.1 h2).2
  have h3 : i.symm (j x) = (x.1 + m, x.2) := Prod.ext hm (Prod.ext_iff.1 h2).1
  have h4 : ContinuousAt (fun y : ℝ × S => (y.1 + (m : ℝ), y.2)) x := by fun_prop
  refine ⟨_, G.isIdentification_translate m, mem_univ _, ?_⟩
  filter_upwards [h4.eventually_mem (i.open_source.mem_nhds (h3 ▸ i.map_target hx.2))] with y hy
  have h5 : i (y.1 + m, y.2) = j y := by
    rw [hi, hj]
    exact Prod.ext rfl (circleExp_eq_iff.2 ⟨m, rfl⟩)
  exact (congrArg i.symm h5).symm.trans (i.left_inv hy)

variable [I.Boundaryless] [I'.Boundaryless] [T2Space S] [Nonempty S]

/-- Products of flat bundles with the circle have flat connections. -/
private theorem exists_isFlat_of_curvature_eq_zero
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p)
    (h0 : ∀ i j x, G.curvature 0 i j x = 0) : ∃ A, F.IsFlat A := by
  obtain ⟨j, hj, hj', hjF⟩ := exists_agreesAlong_times hF (c := 0) (d := 1) (by norm_num)
  obtain ⟨i, hi, hi', hiF⟩ := exists_agreesAlong_times hF (c := 1 / 2) (d := 3 / 2) (by norm_num)
  have hji : j.target ∪ i.target = univ := eq_univ_of_forall fun z => by
    by_cases hz : z.2 = Circle.exp (-(2 * π * 0))
    · refine .inr ?_
      have h1 : i (1, z.1) = z := (hi' _).trans (Prod.ext rfl
        ((circleExp_eq_iff.2 ⟨1, by norm_num⟩).trans hz.symm))
      exact h1 ▸ i.map_source (hi ▸ ⟨by norm_num, mem_univ _⟩)
    · obtain ⟨t, ht, htz⟩ := exists_circleExp_eq_iff.2 hz
      have h1 : j (t, z.1) = z := (hj' _).trans (Prod.ext rfl htz)
      exact .inl (h1 ▸ j.map_source (hj ▸ ⟨by simpa using ht, mem_univ _⟩))
  obtain ⟨T₁, F₁, ⟨hT₁, hF₁⟩, h1, h2⟩ := QuaternionBundle.exists_isIdentification_pair
    hjF.isPositive hjF.isCovered hiF.isPositive hiF.isCovered hji (isIdentification_times hj' hi')
  have h3 := QuaternionBundle.curvature_cylinder_eq_zero h0
  have h4 {k : OpenPartialHomeomorph (ℝ × S) (S × Circle)}
      (hk : G.cylinder.toMetricBundle.IsIdentification F₁.toMetricBundle k) (a b) {z : S × Circle}
      (hz : z ∈ k.target) : F₁.curvature 0 a b z = 0 := by
    have h4 := QuaternionBundle.curvature_comp (A := 0) hk (k.map_target hz)
      (MetricBundle.isSmooth_zero.isDiffAt _) a b
    rw [k.right_inv hz] at h4
    exact h4.symm.trans (h3 a b _)
  obtain ⟨B, b, h5, -⟩ := QuaternionBundle.exists_isBundleMap hT₁.symm (fun _ _ _ => rfl) hF₁
  refine ⟨b, ⟨MetricBundle.isSmooth_iff.2 fun x => h5.isSmoothAt_shift (mem_univ x),
    h5.re_eq_zero⟩, fun a c x => ?_⟩
  have h6 := h5.curvature_eq_zero (mem_univ x) QuaternionBundle.isConnection_zero (fun a c x =>
    (hji ▸ mem_univ x : x ∈ j.target ∪ i.target).elim (h4 h1 a c) (h4 h2 a c)) a c
  simpa using h6

/-- **The product of a flat connection with the circle**: if a bundle over the product comes from a
bundle with a flat connection, then it has a flat connection. -/
theorem exists_isFlat
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p)
    {a : S → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : G.IsFlat a) : ∃ A, F.IsFlat A := by
  have h1 : (G.recentre ha.1.1).cylinder.AgreesAlong G.cylinder.toMetricBundle (.refl (ℝ × S)) :=
    MetricBundle.agreesAlong_of_turn_eq rfl
  refine exists_isFlat_of_curvature_eq_zero (G := G.recentre ha.1.1)
    (fun p => (hF p).comp (a := id) (h1.agreesAt (mem_univ p))) fun i j x => ?_
  rw [QuaternionBundle.curvature_recentre ha.1, add_zero]
  exact ha.2 i j x

end Join

end FurtherProofs.Orbifold
