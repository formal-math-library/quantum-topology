/-
Smooth families of trajectories as pieces of the official moduli spaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TangentVectors
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.RegularFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.VariationJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DecayingForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Families
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ReferenceTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Regular

/-!
# Families of trajectories as pieces of moduli spaces

Smooth families of trajectories of a slice term parametrise pieces of the moduli spaces of the
instanton complex.

## Main results

* `FurtherProofs.InstantonKnot.Official.hasIndex_of_isRegularAt`: the index along a trajectory.
* `FurtherProofs.InstantonKnot.Official.mem_solutions_of_isVariation`: the solutions of the
  linearised equation.
* `FurtherProofs.InstantonKnot.Official.isParametrisation_of_isTrajectoryChart`: the pieces.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory Module InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}

/-- A family of sections over a cylinder is a family over the slice with the time as a further
parameter. -/
theorem MetricBundle.IsSmoothFamily.slices {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} {f : P → ℝ × N → V} (h : F.cylinder.IsSmoothFamily U f) :
    F.IsSmoothFamily (U ×ˢ univ) fun (z : P × ℝ) y => f z.1 (z.2, y) := fun k => by
  refine (h k).comp (t := U ×ˢ T.cylinder.source k)
    (f := fun z : (P × ℝ) × N => (z.1.1, z.1.2, z.2)) ?_ fun z hz => ⟨hz.1.1, hz.2⟩
  exact ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn

/-- The parts of a covariant derivative along a path of connections. -/
theorem QuaternionBundle.covForm_pathForm {F : QuaternionBundle T} {ξ : ℝ × N → ℍ[ℝ]}
    (hξ : F.cylinder.IsSmooth ξ) (a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (t : ℝ) (y : N) :
    F.cylinder.covForm (pathForm a) ξ (t, y) = WithLp.toLp 2 (Fin.cons
      (_root_.deriv (fun s => ξ (s, y)) t) (F.covForm (a t) (fun y => ξ (t, y)) y)) := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · refine (congrArg₂ (· + ·) (MetricBundle.cylinder_deriv_zero (hξ.isDiffAt _))
      (show (0 : ℍ[ℝ]) * ξ (t, y) - ξ (t, y) * 0 = 0 by simp)).trans (add_zero _)
  · exact congrArg (· + _) (MetricBundle.cylinder_deriv_succ (hξ.isDiffAt _) i)

end Slices

namespace Official

section Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' : FrameOneForm A} (hB : P.IsConnection B)

/-- **The covariant derivative of a function**, as a one-form. -/
theorem ofForm_covForm (hB' : P.IsConnection B') {f : M → ℍ[ℝ]}
    (hf : (quaternionBundle (I := I) g ho hA hB).IsSmooth f) (h0 : ∀ x, (f x).re = 0) {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) : ofForm (I := I) g ho hA P
      ((quaternionBundle (I := I) g ho hA hB).covForm (toForm (I := I) g ho hA (B' - B)) f) i x =
        covDeriv B' (ofSection (I := I) g ho hA P f) i x := by
  have h1 := isZeroForm_ofSection g ho hA hB hf
  have h2 := (covForm_toSection g ho hA hB hB' h1).trans (toForm_indicator (I := I) g ho hA _).symm
  rw [toSection_ofSection g ho hA P h0] at h2
  rw [h2, ofForm_toForm g ho hA hB (isOneForm_covDeriv hB' h1)]
  exact indicator_of_mem hx _

end Gauge

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

section Path

variable {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- **The parts of a derivative and a covariant derivative** along a path of connections. -/
theorem pairPath_apply_eq {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ t, (quaternionBundle (I := I) g ho hA hB).IsConnection (a t)) {ξ : ℝ × M → ℍ[ℝ]}
    (hξ : (quaternionBundle (I := I) g ho hA hB).cylinder.IsSmooth ξ) (h0 : ∀ p, (ξ p).re = 0)
    {b : ℝ × M → FormSpace} {f : ℝ × M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ p, b p = (quaternionBundle (I := I) g ho hA hB).cylinder.covForm (pathForm a) ξ p +
      headForm 3 ℍ[ℝ] (f p)) (t : ℝ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    (pairPath (I := I) g ho hA P b t).1 i x =
        deriv (fun s => ofSection (I := I) g ho hA P (fun y => ξ (s, y)) i x) t ∧
      ∀ μ, (pairPath (I := I) g ho hA P b t).2 i x μ =
        covDeriv (B + ofForm (I := I) g ho hA P (a t)) (ofSection (I := I) g ho hA P
          fun y => ξ (t, y)) i x μ + ofForm (I := I) g ho hA P (fun y => f (t, y)) i x μ := by
  have h1 : (quaternionBundle (I := I) g ho hA hB).IsSmoothFamily univ
      fun (s : ℝ) y => ξ (s, y) := fun k => (hξ k).mono fun _ h => h.2
  have h2 (y : M) : HasDerivAt (fun s => ξ (s, y)) (b (t, y) 0) t := by
    have h3 : DifferentiableAt ℝ (fun s => ξ (s, y)) t :=
      ((h1.contDiffOn y).contDiffAt univ_mem).differentiableAt (by simp)
    refine h3.hasDerivAt.congr_deriv ?_
    rw [hb, QuaternionBundle.covForm_pathForm hξ]
    exact (add_zero _).symm
  refine ⟨(hasDerivAt_ofSection ho hA h2 i x).deriv.symm, fun μ => ?_⟩
  have h4 : timeSlice b t - (fun y => f (t, y)) = (quaternionBundle (I := I) g ho hA hB).covForm
      (toForm (I := I) g ho hA (B + ofForm (I := I) g ho hA P (a t) - B)) fun y => ξ (t, y) := by
    rw [toForm_ofForm_add g ho hA hB (ha t), sub_eq_iff_eq_add]
    exact funext fun y => PiLp.ext fun j => congrArg (fun v : FormSpace => v j.succ)
      ((hb (t, y)).trans (congrArg (· + _) (QuaternionBundle.covForm_pathForm hξ a t y)))
  have h5 := ofForm_sub (I := I) g ho hA P (timeSlice b t) fun y => f (t, y)
  rw [h4] at h5
  have h6 := ofForm_covForm g ho hA hB (isConnection_add_ofForm g ho hA hB (ha t))
    (h1.isSmooth (mem_univ t)) (fun y => h0 _) hx
  exact (congrFun (congrFun (congrFun (sub_eq_iff_eq_add.1 h5.symm) i) x) μ).trans
    (congrArg (· + ofForm (I := I) g ho hA P (fun y => f (t, y)) i x μ) (congrFun h6 μ))

end Path

variable [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]

section Trajectory

variable {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) (hS' : S.IsRegular) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a) {C : ℝ≥0}
  (hC : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded C)

include hS hS' h hC

/-- **The index along a trajectory** is the dimension of the space of solutions. -/
theorem hasIndex_of_isRegularAt {k : ℕ} (hk : S.IsRegularAt (pathForm a) k) :
    HasIndex g π L (fun t => B + ofForm (I := I) g ho hA P (a t)) k := by
  have hb := h.exists_norm_le (by simp)
  obtain ⟨h1, h2, h3⟩ := hk h.isInstanton.isConnection hb C hC
  have h4 := hasIndex_of_realises (realises_of_isTrajectory g ho hA hB hS h hS'
    h.isInstanton.isConnection hb hC) h1
  rwa [LinearMap.index_of_surjective h2, h3] at h4

/-- **Variations of a trajectory** are decaying solutions of the linearised equation. -/
theorem mem_solutions_of_isVariation (ξ : UnitField g) {b : ℝ × M → FormSpace}
    (hb : S.IsVariation (pathForm a) b) : pairPath (I := I) g ho hA P b ∈ cylinderSections P ∧
      pathOperator ξ π L (fun t => B + ofForm (I := I) g ho hA P (a t)) (fun _ => 0)
        (pairPath (I := I) g ho hA P b) = 0 := by
  obtain ⟨J, hJ, hJ'⟩ := hb.exists_isJet
  have hb' := h.exists_norm_le (by simp)
  obtain ⟨u, -, hu, h0⟩ := exists_eq_pairPath g ho hA hB (realises_of_isTrajectory g ho hA hB hS h
    hS' h.isInstanton.isConnection hb' hC) (hJ' h.isInstanton.isConnection hb' C hC) hJ
  have h1 : (fun p => InstantonKnot.toForm (imaginaryPart (b p))) = b :=
    funext fun p => toForm_imaginaryPart (hb.isConnection.2 p)
  rw [h1] at hu
  rw [pathOperator_eq_restrictPair, ← hu]
  exact ⟨u.2, h0⟩

end Trajectory

variable {o : Manifold.Orientation I M} {w : Set M}
  {a : InstantonFloer.Admissible.FloerData o w} (hA : ∀ i, Convex ℝ (a.atlas.domain i)) {θ : M → ℂ}
  (hw : IsTransverseCurve I θ w) {c : MarkedConnection a.atlas univ w}
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)
  {d : OrientationData a} (hd : IsOnBundle d c) {x y : a.CriticalClass}

omit [T2Space M] in
/-- The connections along a family of trajectories. -/
private theorem isConnection_of_isTrajectoryChart {X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {Y : {b // S.IsCritical b}} {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectoryChart X Y V φ) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) (t : ℝ) :
    (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).IsConnection (φ s t) := by
  obtain ⟨g, hg, ht⟩ := h.exists_isTrajectory hs
  exact ht.isFlowLine.isConnectionPath.isConnection t

include hd

/-- **The members of a family of trajectories** belong to the official moduli space. -/
theorem mem_trajectories_of_isTrajectoryChart (hS' : S.IsRegular) {C : ℝ≥0}
    (hC : (quaternionBundle (I := I) a.metric a.isOriented hA
      c.isConnection).cylinder.imaginaryForms.IsEmbedded C) {Y : {b // S.IsCritical b}}
    (hY : classEquiv a.toWebData hA hw c hS ⟦Y⟧ = y) {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectoryChart (toForm (I := I) a.metric a.isOriented hA ((d.rep x).form - c.form)) Y
      V φ) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) :
    (fun t => c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle (φ s t)) ∈
      d.trajectories x y k := by
  have hφ := isConnection_of_isTrajectoryChart hA h hs
  obtain ⟨g, hg, ht⟩ := h.exists_isTrajectory hs
  have h1 := hasIndex_of_isRegularAt a.metric a.isOriented hA c.isConnection hS hS' ht hC
    (h.isRegularAt hs)
  refine (hd.mem_trajectories_iff hA hw hS).2 ⟨h1, fun t => isConnection_add_ofForm a.metric
    a.isOriented hA c.isConnection (hφ t), ⟨_, Y.2.gaugeTransform hg⟩, ?_, ?_⟩
  · exact (congrArg _ (Quotient.sound
      (QuaternionBundle.IsGaugeEquivalent.symm ⟨g, hg, rfl⟩))).trans hY
  · have h2 : (fun t => toForm (I := I) a.metric a.isOriented hA (c.form +
        ofForm (I := I) a.metric a.isOriented hA c.bundle (φ s t) - c.form)) = φ s :=
      funext fun t => toForm_ofForm_add a.metric a.isOriented hA c.isConnection (hφ t)
    rw [h2]
    exact ht

/-- **A family of trajectories** parametrises a piece of the official moduli space, if the basis of
the tangent space has a sign. -/
theorem isParametrisation_of_isTrajectoryChart (hS' : S.IsRegular) {C : ℝ≥0}
    (hC : (quaternionBundle (I := I) a.metric a.isOriented hA
      c.isConnection).cylinder.imaginaryForms.IsEmbedded C) {Y : {b // S.IsCritical b}}
    (hY : classEquiv a.toWebData hA hw c hS ⟦Y⟧ = y) {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectoryChart (toForm (I := I) a.metric a.isOriented hA ((d.rep x).form - c.form)) Y
      V φ) {v : EuclideanSpace ℝ (Fin k) → Fin k → ℝ × M → FormSpace}
    (hv : ∀ s ∈ V, ∀ j, ∃ ξ,
      (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).cylinder.IsSmooth ξ ∧
        (∀ p, (ξ p).re = 0) ∧ ∀ p, v s j p =
          (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).cylinder.covForm
            (pathForm (φ s)) ξ p + headForm 3 ℍ[ℝ] (fderiv ℝ (fun s => φ s p.1 p.2) s
              (EuclideanSpace.single j 1)))
    {σ : EuclideanSpace ℝ (Fin k) → ℤ} (hσ : ∀ s ∈ V, d.IsFrameSign x y
      (fun t => c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle (φ s t))
      (fun j => pairPath (I := I) a.metric a.isOriented hA c.bundle (v s j)) (σ s)) :
    d.IsParametrisation x y V
      (fun s t => c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle (φ s t))
      (fun s j => pairPath (I := I) a.metric a.isOriented hA c.bundle (v s j)) σ := by
  have hφ {s} (hs : s ∈ V) := isConnection_of_isTrajectoryChart hA h hs
  refine OrientationData.isParametrisation_iff.2 ⟨h.isOpen,
    fun s hs s' hs' e => h.injOn hs hs' (funext fun t => ?_), fun i μ => ?_, fun s hs => ⟨mem_trajectories_of_isTrajectoryChart hA hw hS hd hS' hC hY h hs, hσ s hs,
      fun j => ?_⟩⟩
  · have h1 := toForm_ofForm_add a.metric a.isOriented hA c.isConnection (hφ hs t)
    have h2 := toForm_ofForm_add a.metric a.isOriented hA c.isConnection (hφ hs' t)
    have h3 := congrFun e t
    beta_reduce at h3
    rw [← h1, h3, h2]
  · have h1 := contDiffOn_ofForm_family a.metric a.isOriented hA c.isConnection
      (h.isOpen.prod isOpen_univ) h.isSmoothFamily.slices i μ
    refine ((c.isConnection.1 i μ).comp (contDiff_snd.comp contDiff_snd).contDiffOn
      fun _ hq => hq.2.2).add (h1.comp (f := fun q : EuclideanSpace ℝ (Fin k) × ℝ × Coord 3 =>
        ((q.1, q.2.1), q.2.2)) (by fun_prop) fun _ hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩)
  · obtain ⟨α, hα, e⟩ := hd x
    obtain ⟨ξ, h2, h3, h4⟩ := hv s hs j
    have h6 : (quaternionBundle (I := I) a.metric a.isOriented hA
        c.isConnection).IsSmoothFamily univ fun (t : ℝ) y => ξ (t, y) :=
      fun k => (h2 k).mono fun _ hq => hq.2
    rw [e]
    refine ⟨fun t => ofSection (I := I) a.metric a.isOriented hA c.bundle
      fun y => ξ (t, y), fun t => isZeroForm_ofSection a.metric a.isOriented hA c.isConnection
        (h6.isSmooth (mem_univ t)), fun i => contDiffOn_ofSection_family a.metric a.isOriented hA
          c.isConnection isOpen_univ h6 i, fun t i r hr => ?_⟩
    obtain ⟨h7, h8⟩ := pairPath_apply_eq a.metric a.isOriented hA c.isConnection (hφ hs) h2 h3 h4 t
      hr
    refine ⟨h7, fun μ => (h8 μ).trans (congrArg₂ (· + ·) rfl ?_)⟩
    have h9 := fderiv_ofForm a.metric a.isOriented hA c.isConnection h.isOpen
      (h.isSmoothFamily.slices.comp_param (φ := fun s => (s, t)) (by fun_prop)
        fun _ hs => ⟨hs, mem_univ t⟩) hs (EuclideanSpace.single j 1) hr μ
    exact h9.symm.trans (DFunLike.congr_fun (fderiv_const_add (c.form i r μ)).symm _)

end Official

end FurtherProofs.InstantonKnot
