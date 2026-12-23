/-
Holonomies in the lift of two connections joined by the path over their rotation transports.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# A path between two holonomies in the lift

For two connections and one frame at the start of a marked loop, the quotient of the two
transports in the lift does not depend on the frame, so it is a path of quaternions from `1` to
`star g * g'`, for `g`, `g'` the holonomies in the lift, over the quotients of the transports of
rotations.  So `g'` is near `g` where those transports are near.

## Main results

* `GaugeAnalysis.FrameSystem.exists_quotient_path`: the quotient of two transports.
* `GaugeAnalysis.exists_spin_path`: the path in the lift.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- **The quotient of two transports** along one curve is one continuous path. -/
theorem FrameSystem.exists_quotient_path {ι : Type*} {𝔸 : Type} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] {F : FrameSystem n I M ι 𝔸}
    {α α' : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M} {a b : ℝ} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t)
    {u u' : ℝ → ι → Coord n → 𝔸} (hu : F.IsTransport α c a b u)
    (hu' : F.IsTransport α' c a b u') :
    ∃ e : ℝ → 𝔸, ContinuousOn e (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
        e t = star (u t i x) * u' t i x := by
  classical
  set e : ℝ → 𝔸 := fun t => if h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t then
    star (u t h.choose h.choose_spec.choose) * u' t h.choose h.choose_spec.choose else 0
  have he : ∀ t ∈ Icc a b, ∀ i, ∀ x ∈ F.dom i, F.chart i x = c t →
      e t = star (u t i x) * u' t i x := fun t ht i x hx hix => by
    have h : ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t := ⟨i, x, hx, hix⟩
    obtain ⟨hy, hjy⟩ := h.choose_spec.choose_spec
    simp only [e, dif_pos h]
    rw [hu.1 t ht i h.choose x hx _ hy hix hjy, hu'.1 t ht i h.choose x hx _ hy hix hjy, star_mul,
      mul_assoc, ← mul_assoc (star (F.trans i h.choose x _)),
      F.star_mul_trans i h.choose x hx _ hy (hix.trans hjy.symm), one_mul]
  refine ⟨e, fun t ht => ?_, he⟩
  obtain ⟨i, x, hx, hix⟩ := hcov t ht
  obtain ⟨V, τ, -, hxV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i x hx
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((himo.preimage hc.continuous).mem_nhds ⟨x, hxV, hix⟩)
  set a' := max a (t - ε)
  set b' := min b (t + ε)
  have hs : ∀ r ∈ Icc a' b', c r ∈ F.chart i '' V := fun r hr => hball (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [le_max_right a (t - ε), min_le_right b (t + ε), hr.1, hr.2])
  set δ := fun r => τ (c r)
  have hδd : ∀ r ∈ Icc a' b', δ r ∈ F.dom i ∧ F.chart i (δ r) = c r := fun r hr => by
    obtain ⟨z, hz, hzr⟩ := hs r hr
    simp only [δ, ← hzr, hτ z hz]
    exact ⟨hVd hz, trivial⟩
  have hδ : ContDiffOn ℝ 1 δ (Icc a' b') := fun r hr =>
    ((contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt (himo.mem_nhds (hs r hr))).comp r
      (hc r))).of_le (by simp)).contDiffWithinAt
  have ht' : t ∈ Icc a' b' := ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  have hw := ((hu.2 a' b' i δ (le_max_left _ _) (min_le_left _ _) hδ hδd).1.star.mul
    (hu'.2 a' b' i δ (le_max_left _ _) (min_le_left _ _) hδ hδd).1).congr fun r hr =>
      he r ⟨(le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩ i _ (hδd r hr).1
        (hδd r hr).2
  refine (hw t ht').mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε)) ?_)
  rintro r ⟨hr, hr'⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr'
  exact ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩

variable {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- A quaternion over the quotient of two rotations. -/
theorem lifts_quotient {g g' : ℍ[ℝ]} {R R' : End3} (h : LiftsRotation g R)
    (h' : LiftsRotation g' R') : LiftsRotation (star g * g') (star R * R') := by
  have hs := (ParallelFrame.lifts_star h).1
  refine ⟨by rw [norm_mul, norm_star, h.1, h'.1, one_mul], fun v => ?_⟩
  rw [show (star R * R') v = star R (R' v) from rfl, hs.2, h'.2, star_mul, star_star]
  simp only [mul_assoc]

/-- **The path in the lift** from `1` to the quotient of the holonomies of two connections around
a marked loop, over the quotient of their transports of rotations. -/
theorem exists_spin_path (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w))) {k : Fin D.l}
    (hk : D.marked k = true) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    {B B' : FrameOneForm A} (hB : P.IsConnection B) (hB' : P.IsConnection B')
    {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x₀ : Coord n} (hx₀ : x₀ ∈ p.2)
    (hc₀ : A.chart p.1 x₀ = D.q k 0 y) {g g' : ℍ[ℝ]}
    (hg : IsSpinHolonomy L B (fun t => D.q k t y) p x₀ g)
    (hg' : IsSpinHolonomy L B' (fun t => D.q k t y) p x₀ g')
    {u u' : ℝ → A.Index → Coord n → End3}
    (hu : (rotationFrames P).IsTransport (formPotential B) (fun t => D.q k t y) 0
      (2 * Real.pi) u)
    (hu' : (rotationFrames P).IsTransport (formPotential B') (fun t => D.q k t y) 0
      (2 * Real.pi) u')
    (hu1 : u 0 p.1 x₀ = 1) (hu1' : u' 0 p.1 x₀ = 1) :
    ∃ e : ℝ → ℍ[ℝ], ContinuousOn e (Icc 0 (2 * Real.pi)) ∧ e 0 = 1 ∧
      e (2 * Real.pi) = star g * g' ∧ ‖g‖ = 1 ∧
      ∀ t ∈ Icc 0 (2 * Real.pi), ∃ (i : A.Index) (x : Coord n),
        A.IsRegularPoint i x ∧ A.chart i x = D.q k t y ∧
          LiftsRotation (e t) (star (u t i x) * u' t i x) := by
  have h2π := Real.two_pi_pos.le
  obtain ⟨v, hv, hv0, hv1⟩ := (isSpinHolonomy_iff hp).1 hg
  obtain ⟨v', hv', hv0', hv1'⟩ := (isSpinHolonomy_iff hp).1 hg'
  have hcov : ∀ t ∈ Icc 0 (2 * Real.pi), ∃ o, ∃ x ∈ (spinFrames L).dom o,
      (spinFrames L).chart o x = D.q k t y := fun t _ => by
    obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (marked_mem D hk hy t)
    exact ⟨⟨o, ho⟩, z, hz, hoz⟩
  obtain ⟨e, hec, he⟩ :=
    FrameSystem.exists_quotient_path (contMDiff_loop D k y) hcov hv hv'
  have hcl : A.chart p.1 x₀ = D.q k (2 * Real.pi) y := hc₀.trans (loop_closed D k y).symm
  have hlift : ∀ {t}, t ∈ Icc 0 (2 * Real.pi) → ∀ {o : L.pieces} {x}, x ∈ o.1.2 →
      A.chart o.1.1 x = D.q k t y → LiftsRotation (v t o x) (u t o.1.1 x) := fun ht _ _ hx hox =>
    liftsRotation_transport L hB (contMDiff_loop D k y) (fun r _ => marked_mem D hk hy r) hu hv
      (p := ⟨p, hp⟩) hx₀ hc₀ hu1 hv0 ht hx hox
  refine ⟨e, hec, ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [he 0 ⟨le_rfl, h2π⟩ ⟨p, hp⟩ x₀ hx₀ hc₀, hv0, hv0', star_one, one_mul]
  · rw [he _ ⟨h2π, le_rfl⟩ ⟨p, hp⟩ x₀ hx₀ hcl, hv1, hv1']
  · rw [← hv1]
    exact (hlift ⟨h2π, le_rfl⟩ (o := ⟨p, hp⟩) hx₀ hcl).1
  · obtain ⟨o, x, hx, hox⟩ := hcov t ht
    refine ⟨o.1.1, x, ((L.isOpen_piece o.1 o.2).2 x hx).1, hox, ?_⟩
    rw [he t ht o x hx hox]
    exact lifts_quotient (hlift ht hx hox) (liftsRotation_transport L hB' (contMDiff_loop D k y)
      (fun r _ => marked_mem D hk hy r) hu' hv' (p := ⟨p, hp⟩) hx₀ hc₀ hu1' hv0' ht hx hox)

end GaugeAnalysis

end
