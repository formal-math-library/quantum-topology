/-
The value of a cylinder datum at a bifold connection exists and is unique.
-/
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy

/-!
# Values of cylinder data

For a connection, holonomy around every loop of a cylinder datum exists and is unique in each
frame, so the datum has exactly one value at each point of the disc: another base frame conjugates
all holonomies at once, and the function of the datum does not see it.

## Main results

* `GaugeAnalysis.exists_near_base`: the tori agree on a band about the base disc.
* `GaugeAnalysis.existsUnique_isValue`, `GaugeAnalysis.value_eq_of_isValue`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  (D : CylinderDatum A U w)

/-- The tori of a cylinder datum agree on a band about the base disc. -/
theorem exists_near_base : ∃ η > 0, ∀ k k' t y, |t| ≤ η → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y := by
  have h : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 ((0 : ℝ), y),
        ∀ k k', ‖z.2‖ ≤ 1 → D.q k z.1 z.2 = D.q k' z.1 z.2 := fun y hy => by
    simp only [eventually_all]
    exact fun k k' => eventually_nhdsWithin_iff.1
      (Quotient.exact (D.base_q k k' y (by simpa using hy)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) =>
        ∀ k k', ‖y‖ ≤ 1 → D.q k t y = D.q k' t y) h)
  refine ⟨ε / 2, half_pos hε, fun k k' t y ht hy => hball ?_ y (by simpa using hy) k k' hy⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith

/-- The loop of a torus through a point of the disc is smooth. -/
theorem contMDiff_loop (k : Fin D.l) (y : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ) I ∞ fun t => D.q k t y :=
  (D.contMDiff_q k).comp (contDiff_id.prodMk contDiff_const).contMDiff

/-- The loop closes up. -/
theorem loop_closed (k : Fin D.l) (y : EuclideanSpace ℝ (Fin 2)) :
    D.q k (2 * Real.pi) y = D.q k 0 y := by
  simpa using D.periodic_q k y 0

/-- The loops of the disc agree at time zero. -/
theorem loop_base (k k' : Fin D.l) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    D.q k 0 y = D.q k' 0 y := by
  obtain ⟨η, hη, h⟩ := exists_near_base D
  exact h k k' 0 y (by simpa using hη.le) hy

/-- A marked loop lies over the lift. -/
theorem marked_mem {k : Fin D.l} (hk : D.marked k = true) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) (t : ℝ) : D.q k t y ∈ U \ (S ∪ w) :=
  ⟨(D.marked_q k t y hk hy).1, fun h =>
    h.elim (D.regular_q k t y hy) (D.marked_q k t y hk hy).2⟩

variable [IsManifold I ∞ M] (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A}
  (hB : P.IsConnection B)

include hB in
/-- Holonomy around a loop exists in each frame over its start. -/
theorem exists_isHolonomy (k : Fin D.l) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) (hc : A.chart i x = D.q k 0 y) :
    ∃ v, IsHolonomy P B (fun t => D.q k t y) i x v := by
  obtain ⟨v, hv⟩ := FrameSystem.exists_endpoint (F := rotationFrames P)
    (isPotential_formPotential hB) (contMDiff_loop D k y) (b := 2 * Real.pi) (a := 0)
      Real.two_pi_pos.le
    (fun t _ => exists_isRegularPoint A (D.regular_q k t y hy)) hx hc
  exact ⟨v, isHolonomy_iff.2 hv⟩

include hB in
/-- Holonomy in the lift around a marked loop exists in each piece over its start. -/
theorem exists_isSpinHolonomy {k : Fin D.l} (hk : D.marked k = true)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {p : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) (hc : A.chart p.1 x = D.q k 0 y) :
    ∃ v, IsSpinHolonomy L B (fun t => D.q k t y) p x v := by
  obtain ⟨v, hv⟩ := FrameSystem.exists_endpoint (F := spinFrames L) (i := ⟨p, hp⟩)
    (isPotential_spinPotential L hB) (contMDiff_loop D k y) (b := 2 * Real.pi) (a := 0)
      Real.two_pi_pos.le
    (fun t _ => by
      obtain ⟨q, hq, z, hz, hqz⟩ := L.exists_piece _ (marked_mem D hk hy t)
      exact ⟨⟨q, hq⟩, z, hz, hqz⟩) hx hc
  exact ⟨v, (isSpinHolonomy_iff hp).2 hv⟩

include hB in
/-- Holonomy in another frame is the conjugate, and it is the only one there. -/
theorem isHolonomy_eq_conj (k : Fin D.l) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    {i j : A.Index} {x x' : Coord n} (hx : A.IsRegularPoint i x) (hx' : A.IsRegularPoint j x')
    (hc : A.chart i x = D.q k 0 y) (hc' : A.chart j x' = D.q k 0 y) {v v' : End3}
    (h : IsHolonomy P B (fun t => D.q k t y) i x v)
    (h' : IsHolonomy P B (fun t => D.q k t y) j x' v') :
    v' = P.transition i j x x' * v * star (P.transition i j x x') :=
  FrameSystem.IsEndpoint.unique (F := rotationFrames P) (isHolonomy_iff.1 h')
    (FrameSystem.IsEndpoint.change (F := rotationFrames P) (isHolonomy_iff.1 h)
      Real.two_pi_pos.le (loop_closed D k y) hx hc hx' hc')
    (isPotential_formPotential hB) (contMDiff_loop D k y) Real.two_pi_pos.le (loop_closed D k y)
    (fun t _ => exists_isRegularPoint A (D.regular_q k t y hy)) hx' hc'

include hB in
/-- Holonomy in the lift in another piece is the conjugate, and it is the only one there. -/
theorem isSpinHolonomy_eq_conj {k : Fin D.l} (hk : D.marked k = true)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {p q : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) {x x' : Coord n} (hx : x ∈ p.2) (hx' : x' ∈ q.2)
    (hc : A.chart p.1 x = D.q k 0 y) (hc' : A.chart q.1 x' = D.q k 0 y) {v v' : ℍ[ℝ]}
    (h : IsSpinHolonomy L B (fun t => D.q k t y) p x v)
    (h' : IsSpinHolonomy L B (fun t => D.q k t y) q x' v') :
    v' = L.lift p q x x' * v * star (L.lift p q x x') :=
  FrameSystem.IsEndpoint.unique (F := spinFrames L) ((isSpinHolonomy_iff hq).1 h')
    (FrameSystem.IsEndpoint.change (F := spinFrames L) (j := ⟨q, hq⟩)
      ((isSpinHolonomy_iff hp).1 h)
      Real.two_pi_pos.le (loop_closed D k y) hx hc hx' hc')
    (isPotential_spinPotential L hB) (contMDiff_loop D k y) Real.two_pi_pos.le (loop_closed D k y)
    (fun t _ => by
      obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (marked_mem D hk hy t)
      exact ⟨⟨o, ho⟩, z, hz, hoz⟩) hx' hc'

include hB in
/-- Two values at a point of the disc agree. -/
theorem isValue_unique {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {v v' : ℝ}
    (h : D.IsValue L B y v) (h' : D.IsValue L B y v') : v = v' := by
  classical
  obtain ⟨p, x, g, R, hx, hp, hk, rfl⟩ := h
  obtain ⟨p', x', g', R', hx', hp', hk', rfl⟩ := h'
  by_cases hl : ∃ k : Fin D.l, True
  swap
  · have hem : IsEmpty (Fin D.l) := ⟨fun k => hl ⟨k, trivial⟩⟩
    rw [Subsingleton.elim g g', Subsingleton.elim R R']
  obtain ⟨k₀, -⟩ := hl
  have hcc : A.chart p.1 x = A.chart p'.1 x' := (hk k₀).1.trans (hk' k₀).1.symm
  have hT := P.isRotation p.1 p'.1 x x' hx hx' hcc
  obtain ⟨s, hs, hsm⟩ : ∃ s, LiftsRotation s (P.transition p.1 p'.1 x x') ∧
      ((∃ k, D.marked k = true) → s = L.lift p p' x x') := by
    by_cases hm : ∃ k, D.marked k = true
    · exact ⟨_, L.liftsRotation p (hp hm).1 p' (hp' hm).1 x (hp hm).2 x' (hp' hm).2 hcc,
        fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := ParallelFrame.exists_lifts hT
      exact ⟨s, hs, fun h => absurd h hm⟩
  rw [← D.invariant_h s _ hs g R]
  congr 2 <;> funext k
  · cases hm : D.marked k
    · rw [(hk k).2.2.2 hm, (hk' k).2.2.2 hm, mul_one, (ParallelFrame.unit_mul_star hs.1).1]
    · rw [hsm ⟨k, hm⟩]
      exact (isSpinHolonomy_eq_conj D L hB hm hy (hp ⟨k, hm⟩).1 (hp' ⟨k, hm⟩).1 (hp ⟨k, hm⟩).2
        (hp' ⟨k, hm⟩).2 (hk k).1 (hk' k).1 ((hk k).2.2.1 hm) ((hk' k).2.2.1 hm)).symm
  · exact (isHolonomy_eq_conj D hB k hy hx hx' (hk k).1 (hk' k).1 (hk k).2.1 (hk' k).2.1).symm

include hB in
/-- In every admissible base frame there is a value. -/
theorem exists_isValue {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    {p : A.Index × Set (Coord n)} {x : Coord n} (hx : A.IsRegularPoint p.1 x)
    (hp : (∃ k, D.marked k = true) → p ∈ L.pieces ∧ x ∈ p.2)
    (hc : ∀ k, A.chart p.1 x = D.q k 0 y) : ∃ v, D.IsValue L B y v := by
  classical
  choose R hR using fun k => exists_isHolonomy D hB k hy hx (hc k)
  have hg : ∀ k, ∃ g, (D.marked k = true → IsSpinHolonomy L B (fun t => D.q k t y) p x g) ∧
      (D.marked k = false → g = 1) := fun k => by
    cases hm : D.marked k
    · exact ⟨1, fun h => absurd h (by simp), fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := exists_isSpinHolonomy D L hB hm hy (hp ⟨k, hm⟩).1 (hp ⟨k, hm⟩).2 (hc k)
      exact ⟨g, fun _ => hg, fun h => absurd h (by simp)⟩
  choose g hg using hg
  exact ⟨_, p, x, g, R, hx, hp, fun k => ⟨hc k, hR k, hg k⟩, rfl⟩

omit [IsManifold I ∞ M] in
/-- A frame to read the value in. -/
theorem exists_baseFrame {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) (k₀ : Fin D.l) :
    ∃ (p : A.Index × Set (Coord n)) (x : Coord n), A.IsRegularPoint p.1 x ∧
      ((∃ k, D.marked k = true) → p ∈ L.pieces ∧ x ∈ p.2) ∧
        ∀ k, A.chart p.1 x = D.q k 0 y := by
  by_cases hm : ∃ k, D.marked k = true
  · obtain ⟨k, hk⟩ := hm
    obtain ⟨p, hp, x, hx, hpx⟩ := L.exists_piece _ (marked_mem D hk hy 0)
    exact ⟨p, x, ((L.isOpen_piece p hp).2 x hx).1, fun _ => ⟨hp, hx⟩,
      fun k' => hpx.trans (loop_base D k k' hy)⟩
  · obtain ⟨i, x, hx, hix⟩ := exists_isRegularPoint A (D.regular_q k₀ 0 y hy)
    exact ⟨(i, ∅), x, hx, fun h => absurd h hm, fun k => hix.trans (loop_base D k₀ k hy)⟩

include hB in
/-- **The value exists uniquely** at each point of the disc, where there is a loop or a regular
point. -/
theorem existsUnique_isValue {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    (hne : 0 < D.l ∨ ∃ i x, A.IsRegularPoint i x) : ∃! v, D.IsValue L B y v := by
  have hex : ∃ (p : A.Index × Set (Coord n)) (x : Coord n), A.IsRegularPoint p.1 x ∧
      ((∃ k, D.marked k = true) → p ∈ L.pieces ∧ x ∈ p.2) ∧
        ∀ k, A.chart p.1 x = D.q k 0 y := by
    by_cases hl : 0 < D.l
    · exact exists_baseFrame D L hy ⟨0, hl⟩
    · obtain ⟨i, x, hx⟩ := hne.resolve_left hl
      exact ⟨(i, ∅), x, hx, fun ⟨k, _⟩ => absurd k.pos hl, fun k => absurd k.pos hl⟩
  obtain ⟨p, x, hx, hp, hc⟩ := hex
  obtain ⟨v, hv⟩ := exists_isValue D L hB hy hx hp hc
  exact ⟨v, hv, fun v' hv' => isValue_unique D L hB hy hv' hv⟩

include hB in
/-- The value is any number with its defining property. -/
theorem value_eq_of_isValue {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {v : ℝ}
    (h : D.IsValue L B y v) : D.value L B y = v := by
  have hu : ∃! v, D.IsValue L B y v := ⟨v, h, fun v' h' => isValue_unique D L hB hy h' h⟩
  rw [CylinderDatum.value, dif_pos hu]
  exact isValue_unique D L hB hy hu.choose_spec.1 h

end GaugeAnalysis

end
