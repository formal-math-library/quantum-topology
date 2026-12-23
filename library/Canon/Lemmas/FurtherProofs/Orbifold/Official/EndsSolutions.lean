/-
Instantons over a bifold with cylindrical ends as solutions over an orbifold with ends.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.WeightedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsBounds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator

/-!
# Instantons over a bifold with ends

The equation of anti-self-duality over a bifold with cylindrical ends has terms on the ends, which
at each time only depend on the connection on the slice.  Its solutions are those of a family of
equations over the orbifold with its ends.  The solutions which tend exponentially to critical
connections are those which have limits.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldSlice.IsTermOf`: perturbations of a slice.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Solves`: the equation.
* `FurtherProofs.Orbifold.Official.BifoldEnds.TendsTo`: the limits.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsTermOf`: the terms over the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_family`: the family of equations.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isSolution_read_iff`: the solutions.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.read_mem_withLimits`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_tendsTo`: the limits.
-/

open scoped Manifold ContDiff NNReal Topology
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open GaugeAnalysis (isConnection_add isOneForm_add isOneForm_sub)
open GaugeAnalysis.WebProductCylinder (isExpSmall_congr)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The slice term `S` is the field `v` of one-forms on the space of connections. -/
def BifoldSlice.IsTermOf (N : BifoldSlice) (S : SliceTerm N.quaternions)
    (v : FrameOneForm N.atlas → FrameOneForm N.atlas) : Prop :=
  ∀ C, N.bundle.IsConnection C → S.toFun (toForm N.metric N.convex_domain (C - N.form)) =
    toForm N.metric N.convex_domain (v C)

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LindelofSpace M] [T2Space M] {K : Set M} {n : ℕ} {A : BifoldAtlas n I M K} {P : BifoldBundle A}
  (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i))

theorem toForm_zero : toForm g hA (0 : FrameOneForm A) = 0 := by
  simpa using toForm_add g hA (0 : FrameOneForm A) 0

/-- One-forms which are zero on the charts. -/
theorem toForm_eq_zero_iff {b : FrameOneForm A}
    (hb : P.IsOneForm fun i => (A.domain i).indicator (b i)) :
    (∀ (y : Bifold A) k, toForm g hA b y k = 0) ↔ ∀ i, ∀ x ∈ A.domain i, ∀ μ, b i x μ = 0 := by
  refine ⟨fun h i x hx μ => ?_, fun h => ?_⟩
  · have h1 := eq_zero_of_toForm g hA hb fun p _ => by
      rw [toForm_indicator]
      exact PiLp.ext (h p)
    exact congrFun ((indicator_of_mem hx _).symm.trans (congrFun (congrFun h1 i) x)) μ
  · have h1 : (fun i => (A.domain i).indicator (b i)) = 0 :=
      funext fun i => indicator_eq_zero.2 (disjoint_left.2 fun x hx hx' => hx (funext (h i x hx')))
    rw [← toForm_indicator, h1, toForm_zero]
    exact fun _ _ => rfl

end Forms

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- The connection `B` is anti-self-dual between the ends, and on the ends it solves the equation of
gradient lines with the terms `V`. -/
def Solves (D : BifoldEnds g P N ε ρ)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas) (B : FrameOneForm A) :
    Prop :=
  (∀ i, ∀ z ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
    A.chart i z ≠ D.collar e p) → ∀ μ ν, selfDual g (curvature B) i z μ ν = 0) ∧
    ∀ e t, ρ e < ε e * t → ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ,
      flowForm (D.index e) (N e).metric B t i x μ + V e t (slicePart (D.index e) B t) i x μ = 0

/-- The connection `B` tends exponentially to the connections `α` on the ends without their first
parts of the length `r`. -/
def TendsTo (D : BifoldEnds g P N ε ρ) (B : FrameOneForm A) (α : ∀ e, FrameOneForm (N e).atlas)
    (r : ℝ) : Prop :=
  ∀ e, InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} fun t =>
    (timePart (D.index e) B t, slicePart (D.index e) B t) - ((0 : FrameZeroForm (N e).atlas), α e)

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {B : FrameOneForm A}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}

/-- On the ends of the orbifold the term `Q` is `V`, and between them it is zero. -/
def IsTermOf (Q : (Bifold A → FormSpace) → Bifold A → FormSpace)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas) : Prop :=
  ∀ B, P.IsConnection B → (∀ x, m.ends.time x ≤ 0 → Q (m.read (B - m.form)) x = 0) ∧
    ∀ e (p : ℝ × (N e).Slice), 0 < ε e * p.1 →
      Q (m.read (B - m.form)) ((m.ends.endAt e).map p) =
        liftForm (toForm (N e).metric (N e).convex_domain
          (V e (D.time δ e p.1) (slicePart (D.index e) B (D.time δ e p.1))) p.2)

/-- The points of the ends of the bifold which belong to the ends of the orbifold. -/
theorem time_collar_pos_iff (hδ : 0 ≤ δ) (e : κ) {p : ℝ × (N e).Space}
    (hp : ρ e < ε e * p.1) :
    0 < m.ends.time (D.collar e p : W) ↔ ρ e + δ < ε e * p.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, q, hq, hqp⟩ := m.ends.isEndSystem.exists_map_eq h
    have hq' : 0 < ε k * q.1 := ((m.ends.endAt k).mem_source_map q).1 hq
    have h1 := (m.map_eq k q hq').symm.trans hqp
    have h2 : D.time δ k q.1 ∈ {t | ρ k < ε k * t} := by
      show ρ k < _
      rw [D.sign_mul_time]
      linarith
    obtain rfl : k = e := by_contra fun hk =>
      disjoint_left.1 (D.disjoint hk) ⟨_, h2, h1⟩ ⟨p, hp, rfl⟩
    have h3 := congrArg Prod.fst ((D.isPiece k).injOn (mk_mem_prod h2 (mem_univ q.2))
      (show p ∈ _ ×ˢ univ from ⟨hp, mem_univ _⟩) h1)
    rw [← h3, D.sign_mul_time]
    linarith
  · obtain ⟨s, h1, h1'⟩ := D.exists_time_eq δ e p.1
    have hs : 0 < ε e * s := by linarith
    have h2 := m.map_eq e (s, p.2) hs
    rw [h1] at h2
    rw [← h2]
    exact (m.ends.isEndSystem.apply_map e (s, p.2) (((m.ends.endAt e).mem_source_map _).2 hs)) ▸ hs

include ho hA S in
/-- The equation on the ends of the bifold. -/
private theorem selfDual_eq_zero_iff_flowForm [Finite κ] (hB : P.IsConnection B) {e : κ} {t : ℝ}
    (ht : ρ e < ε e * t) {y : (N e).Slice} {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (h : A.chart i z = D.collar e (t, y)) : (∀ μ ν, selfDual g (curvature B) i z μ ν = 0) ↔
      ∀ a, toForm (N e).metric (N e).convex_domain
        (flowForm (D.index e) (N e).metric B t) y a = 0 := by
  obtain ⟨δ', hδ', h1⟩ := exists_between (sub_pos.2 ht)
  obtain ⟨m'⟩ := nonempty_model (ho := ho) (hA := hA) (S := S) (D := D) hB hδ'
  obtain ⟨s, rfl, h2⟩ := D.exists_time_eq δ' e t
  have hs : 0 < ε e * s := by linarith
  rw [← m'.selfDualCurvature_read_eq_zero_iff hB hz, h, ← m'.map_eq e (s, y) hs]
  exact forall_congr' fun a =>
    Eq.congr_left (m'.selfDualCurvature_read_map hB hδ'.le e (p := (s, y)) hs a)

/-- **The solutions of the equation** over the bifold and over the orbifold. -/
theorem isSolution_read_iff [Finite κ] (hδ : 0 ≤ δ)
    {Q : (Bifold A → FormSpace) → Bifold A → FormSpace} (hQ : m.IsTermOf Q V)
    (h0 : ∀ e t C, ε e * t ≤ ρ e + δ → V e t C = 0)
    (hV : ∀ e t C, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm (V e t C))
    (hB : P.IsConnection B) : m.bundle.IsSolution Q (m.read (B - m.form)) ↔ D.Solves V B := by
  obtain ⟨hQ0, hQe⟩ := hQ B hB
  set a := m.read (B - m.form)
  have h1 {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) (h : m.ends.time (A.chart i z) ≤ 0) :
      (∀ k : Fin 3, m.bundle.selfDualCurvature a k (A.chart i z) + Q a (A.chart i z) k.succ = 0) ↔
        ∀ μ ν, selfDual g (curvature B) i z μ ν = 0 := by
    rw [← m.selfDualCurvature_read_eq_zero_iff hB hz]
    exact forall_congr' fun k => Eq.congr_left
      ((congrArg (fun v : FormSpace => _ + v k.succ) (hQ0 _ h)).trans (add_zero _))
  have h2 (e : κ) {t : ℝ} (ht : ρ e < ε e * t) : (∀ (y : (N e).Slice) (k : Fin 3),
      m.bundle.selfDualCurvature a k (D.collar e (t, y)) + Q a (D.collar e (t, y)) k.succ = 0) ↔
        ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ, flowForm (D.index e) (N e).metric B t i x μ +
          V e t (slicePart (D.index e) B t) i x μ = 0 := by
    have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB).2
    set C := slicePart (D.index e) B t
    have hb : (N e).bundle.IsOneForm fun i => ((N e).atlas.domain i).indicator
        ((flowForm (D.index e) (N e).metric B t + V e t C) i) := by
      convert isOneForm_add ((D.isPiece e).isOneForm_flowForm ht hB (N e).convex_domain
        (D.isPullBack e) (N e).isOriented) (hV e t C hC) using 1
      funext i x
      by_cases hx : x ∈ (N e).atlas.domain i
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, (hV e t C hC).2.1 i x hx]
    refine Iff.trans (forall_congr' fun y => ?_)
      (toForm_eq_zero_iff (b := flowForm (D.index e) (N e).metric B t + V e t C) (N e).metric
        (N e).convex_domain hb)
    rw [toForm_add]
    by_cases ht' : ρ e + δ < ε e * t
    · obtain ⟨s, rfl, h3⟩ := D.exists_time_eq δ e t
      have hs : 0 < ε e * s := by linarith
      rw [← m.map_eq e (s, y) hs]
      exact forall_congr' fun k => Eq.congr_left
        (congrArg₂ (· + ·) (m.selfDualCurvature_read_map hB hδ e (p := (s, y)) hs k)
          (congrArg (fun v : FormSpace => v k.succ) (hQe e (s, y) hs)))
    · obtain ⟨i, z, hz, hzc⟩ := A.exists_chart (D.collar e (t, y))
      have h3 : m.ends.time (A.chart i z) ≤ 0 := hzc ▸ not_lt.1 fun h =>
        ht' ((m.time_collar_pos_iff hδ e (p := (t, y)) ht).1 h)
      rw [h0 e t C (not_lt.1 ht'), toForm_zero, add_zero, ← hzc]
      exact (h1 hz h3).trans (selfDual_eq_zero_iff_flowForm (ho := ho) (hA := hA) (S := S) hB ht hz
        hzc)
  have h3 {x : W} (hx : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → x ≠ D.collar e p) :
      m.ends.time x ≤ 0 := by
    refine not_lt.1 fun h => ?_
    obtain ⟨e, p, hp, hpx⟩ := m.ends.isEndSystem.exists_map_eq h
    have hp' : 0 < ε e * p.1 := ((m.ends.endAt e).mem_source_map p).1 hp
    exact hx e (D.time δ e p.1, p.2) (by rw [D.sign_mul_time]; linarith)
      (hpx.symm.trans (m.map_eq e p hp'))
  refine ⟨fun h => ⟨fun i z hz hx => (h1 hz (h3 hx)).1 fun k => h.selfDualCurvature_add k _,
    fun e t ht => (h2 e ht).1 fun y k => h.selfDualCurvature_add k _⟩, fun h =>
      ⟨m.isConnection_read (isOneForm_sub hB m.isConnection), fun k (x : W) => ?_⟩⟩
  by_cases hx : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → x ≠ D.collar e p
  · obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
    exact (h1 hz (h3 hx)).2 (h.1 i z hz hx) k
  · push Not at hx
    obtain ⟨e, p, hp, rfl⟩ := hx
    exact (h2 e hp).2 (h.2 e p.1 hp) p.2 k

/-- **All connections over the orbifold** come from the bifold. -/
theorem exists_read_sub_eq {a : Bifold A → FormSpace} (ha : m.bundle.IsConnection a) :
    ∃ B, P.IsConnection B ∧ m.read (B - m.form) = a := by
  obtain ⟨b, hb, rfl⟩ := m.exists_read_eq ha
  exact ⟨m.form + b, isConnection_add m.isConnection hb, by rw [add_sub_cancel_left]⟩

/-- The slices of a connection on the ends. -/
theorem slice_read_sub (hB : P.IsConnection B) (e : κ) {t : ℝ} (ht : 0 < ε e * t) :
    (m.ends.toEnd e).slice (m.read (B - m.form)) t = toForm (N e).metric (N e).convex_domain
      (slicePart (D.index e) B (D.time δ e t) - (N e).form) :=
  funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ) (m.read_map hB e (p := (t, y)) ht)

/-- A term which on the ends is the sum of two perturbations of the slices, with weights that depend
on the time. -/
theorem isTermOf_add {S' : ∀ e, SliceTerm (N e).quaternions}
    {v v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} (hδ : 0 ≤ δ)
    (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
    {φ ψ : κ → ℝ → ℝ} {Q : (Bifold A → FormSpace) → Bifold A → FormSpace}
    (hQ : ∀ a x, m.ends.time x ≤ 0 → Q a x = 0)
    (h : ∀ a, m.bundle.IsConnection a → ∀ e (p : ℝ × (N e).Slice), 0 < ε e * p.1 →
      Q a ((m.ends.endAt e).map p) =
        liftForm (φ e (D.time δ e p.1) • (S e).toFun ((m.ends.toEnd e).slice a p.1) p.2 +
          ψ e (D.time δ e p.1) • (S' e).toFun ((m.ends.toEnd e).slice a p.1) p.2)) :
    m.IsTermOf Q fun e t C => φ e t • v e C + ψ e t • v' e C := by
  refine fun B hB => ⟨hQ _, fun e p hp => ?_⟩
  have ht : ρ e < ε e * D.time δ e p.1 := by
    rw [D.sign_mul_time]
    linarith
  have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB).2
  refine (h _ (m.isConnection_read (isOneForm_sub hB m.isConnection)) e p hp).trans
    (congrArg liftForm ?_)
  rw [m.slice_read_sub hB e hp, toForm_add, toForm_smul, toForm_smul, ← hS e _ hC, ← hS' e _ hC]
  rfl

variable {m} in
/-- Far out on the ends such a term is that of the slices. -/
theorem IsTermOf.isSliceTermAfter {Q : (Bifold A → FormSpace) → Bifold A → FormSpace}
    (hQ : m.IsTermOf Q V) (hδ : 0 ≤ δ)
    {v : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
    (hS : ∀ e, (N e).IsTermOf (S e) (v e)) {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ e t, ρ e + δ + r < ε e * t → V e t = v e) (e : κ) :
    (m.ends.toEnd e).IsSliceTermAfter Q r := fun a ha t y ht => by
  obtain ⟨B, hB, rfl⟩ := m.exists_read_sub_eq ha
  have ht' : 0 < ε e * t := hr.trans_lt ht
  have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) (t := D.time δ e t) (by
    show ρ e < _
    rw [D.sign_mul_time]
    linarith) hB).2
  have h1 := (hQ B hB).2 e (t, y) ht'
  rwa [hV e _ (by
    rw [D.sign_mul_time]
    linarith [show r < ε e * t from ht]), ← hS e _ hC, ← m.slice_read_sub hB e ht'] at h1

variable [MeasurableSpace W] [BorelSpace W] [Finite κ]

/-- **The family of equations** for perturbations of the slices, switched on along the ends, and
further perturbations. -/
theorem exists_family [∀ e, PreconnectedSpace (N e).Space] {S' : ∀ e, SliceTerm (N e).quaternions}
    {v v' : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
    (hδ : 0 ≤ δ) (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hS' : ∀ e, (N e).IsTermOf (S' e) (v' e))
    {Z : ∀ e, Set (N e).Slice} (hZ : ∀ e, IsClosed (Z e))
    (hSZ : ∀ e, DependsOn (S e).majorant.toFun (Z e))
    (hSZ' : ∀ e, DependsOn (S' e).majorant.toFun (Z e))
    {φ ψ : κ → ℝ → ℝ} (hφ : ∀ e, ContDiff ℝ ∞ (φ e)) (hψ : ∀ e, ContDiff ℝ ∞ (ψ e)) {r r' : ℝ}
    (hr : 0 < r) (h0 : ∀ e t, ε e * t ≤ ρ e + δ + r → φ e t = 0 ∧ ψ e t = 0)
    (h1 : ∀ e t, ρ e + δ + r' ≤ ε e * t → φ e t = 1 ∧ ψ e t = 0) :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ Q.IsCylindrical m.ends ∧
      Q.IsSlicedAfter m.ends 0 r ∧
        m.IsTermOf (Q.term ()) (fun e t C => φ e t • v e C + ψ e t • v' e C) ∧
          ((∀ e, (S e).IsSmoothTerm) → (∀ e, (S' e).IsSmoothTerm) →
            Q.fixedTerm.IsSmoothTerm ∧ IsEmpty Q.Index) ∧
              ∀ C, m.ends.region r Z ⊆ C → Q.IsWithin C := by
  have (e : κ) : PreconnectedSpace ((N e).datum (S e)).Slice :=
    inferInstanceAs (PreconnectedSpace (N e).Space)
  obtain ⟨Q, hQ, hQc, hQs, hQ0, hQ', hQS⟩ := m.ends.exists_weightedFamily S' hZ hSZ hSZ'
    (φ := fun e t => φ e (D.time δ e t)) (ψ := fun e t => ψ e (D.time δ e t)) (R' := r')
    (fun e => (hφ e).comp (contDiff_id.add contDiff_const))
    (fun e => (hψ e).comp (contDiff_id.add contDiff_const)) hr
    (fun e t ht => h0 e _ (by rw [D.sign_mul_time]; linarith))
    (fun e t ht => h1 e _ (by rw [D.sign_mul_time]; linarith))
  exact ⟨Q, hQ, hQc, hQs, m.isTermOf_add hδ hS hS' hQ0 hQ', hQS⟩

variable {α : ∀ e, FrameOneForm (N e).atlas} {r : ℝ}

omit [MeasurableSpace W] [BorelSpace W] in
include ho hA in
/-- There are connections with given restrictions to the slices. -/
theorem exists_slicePart_eq (hB : P.IsConnection B)
    (hα : ∀ e, (N e).bundle.IsConnection (α e)) (hr : 0 < r) : ∃ B₁, P.IsConnection B₁ ∧
      ∀ e t, ρ e + r < ε e * t → timePart (D.index e) B₁ t = 0 ∧ slicePart (D.index e) B₁ t = α e :=
  let N' (e : κ) : BifoldSlice := { N e with form := α e, isConnection := hα e }
  let D' : BifoldEnds g P N' ε ρ := ⟨D.collar, D.index, D.isPiece, D.isPullBack, D.sign_mul_self,
    D.disjoint, D.isClosed, D.isCompact⟩
  D'.exists_isConstantAfter ho hA hB hr

omit [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W] [Finite κ] in
/-- The limits of a connection. -/
theorem tendsTo_iff {B₁ : FrameOneForm A} {r' : ℝ} (h : ∀ e t, ρ e + r' < ε e * t →
      timePart (D.index e) B₁ t = 0 ∧ slicePart (D.index e) B₁ t = α e) (hr : r' < r) :
    D.TendsTo B α r ↔ D.IsExpSmall (B - B₁) r := by
  refine forall_congr' fun e => ?_
  have h1 : IsOpen {t | ρ e + r' < ε e * t} := isOpen_lt continuous_const (continuous_const_mul _)
  have h2 : {t | ρ e + r ≤ ε e * t} ⊆ {t | ρ e + r' < ε e * t} := fun t ht =>
    (add_lt_add_right hr (ρ e)).trans_le ht
  have h3 (t : ℝ) (ht : t ∈ {t | ρ e + r' < ε e * t}) :
      (timePart (D.index e) B t, slicePart (D.index e) B t) -
          ((0 : FrameZeroForm (N e).atlas), α e) =
        (timePart (D.index e) (B - B₁) t, slicePart (D.index e) (B - B₁) t) := by
    rw [← (h e t ht).1, ← (h e t ht).2]
    rfl
  exact ⟨isExpSmall_congr h1 h2 fun t ht i x _ => by simp only [h3 t ht, implies_true, and_self],
    isExpSmall_congr h1 h2 fun t ht i x _ => by simp only [h3 t ht, implies_true, and_self]⟩

omit [MeasurableSpace W] [BorelSpace W] [Finite κ] in
/-- One-forms on the orbifold which are constant in time on the ends. -/
theorem read_map_eq {B₁ : FrameOneForm A} (hB₁ : P.IsConnection B₁)
    (h : ∀ e t, ρ e + r < ε e * t →
      timePart (D.index e) B₁ t = 0 ∧ slicePart (D.index e) B₁ t = α e)
    {e : κ} {t : ℝ} (ht : max 0 (r - δ) < ε e * t) (y : (N e).Slice) :
    m.read (B₁ - m.form) ((m.ends.endAt e).map (t, y)) =
      liftForm (toForm (N e).metric (N e).convex_domain (α e - (N e).form) y) := by
  obtain ⟨ht0, ht'⟩ := max_lt_iff.1 ht
  obtain ⟨h1, h2⟩ := h e (D.time δ e t) (by rw [D.sign_mul_time]; linarith)
  have h3 := m.read_map hB₁ e (p := (t, y)) ht0
  have h4 : toSection (0 : FrameZeroForm (N e).atlas) = 0 := by
    simpa using toSection_add (0 : FrameZeroForm (N e).atlas) 0
  rw [h1, h2, h4] at h3
  exact h3

omit [MeasurableSpace W] [BorelSpace W] [Finite κ] in
theorem read_sub (b b' : FrameOneForm A) : m.read (b - b') = m.read b - m.read b' :=
  funext fun x => by simp [read, toForm_sub]

/-- **Connections which tend to critical connections** have limits. -/
theorem read_mem_withLimits (hB : P.IsConnection B) (hα : ∀ e, (N e).bundle.IsConnection (α e))
    {X : ∀ e, {X // (S e).IsCritical X}}
    (hX : ∀ e, (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form)) (hr : 0 < r)
    (h : D.TendsTo B α r) : (∃ C, ∀ x, ‖m.read (B - m.form) x‖ ≤ C) ∧
      m.read (B - m.form) ∈ withLimits m.ends.toEnd fun e => ⟦X e⟧ := by
  obtain ⟨B₁, hB₁, h1⟩ := exists_slicePart_eq (D := D) (ho := ho) (hA := hA) hB hα (half_pos hr)
  have hb := isOneForm_sub hB hB₁
  have h2 : m.read (B - B₁) = m.read (B - m.form) - m.read (B₁ - m.form) := by
    rw [← m.read_sub, sub_sub_sub_cancel_right]
  have h3 := (m.isConnection_read hb).1
  have h4 := m.isConnection_read (isOneForm_sub hB₁ m.isConnection)
  have h5 (e : κ) : (m.ends.toEnd e).IsConstantAfter (m.read (B₁ - m.form)) ⟦X e⟧
      (max 0 (r / 2 - δ)) :=
    ⟨X e, rfl, fun t y ht => (m.read_map_eq hB₁ h1 ht y).trans (by rw [hX e])⟩
  obtain ⟨δ₀, hδ₀, hd⟩ := (m.isExpSmall_iff hb hr).1 ((tendsTo_iff h1 (half_lt_self hr)).1 h)
  obtain ⟨C, hC⟩ := hd 1
  have h6 := (exists_isJet_of_exp (W := m.ends) h3 hδ₀ hC).1
  obtain ⟨-, K, hK⟩ := exists_norm_le_of_exp (W := m.ends) h3 hδ₀ hC
  obtain ⟨K', hK'⟩ := m.ends.exists_norm_le h4 h5
  rw [h2] at h6 hK
  refine ⟨⟨K + K', fun x => ?_⟩, _, _, h4, .of_isNear ⟨h6, K, hK⟩, h5⟩
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hK x) (hK' x))

omit [MeasurableSpace W] [BorelSpace W] in
/-- Connections which differ little from constant ones far out tend to them exponentially. -/
theorem exists_tendsTo_of_orderSize_le {a A₁ : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    {X : ∀ e, {X // (S e).IsCritical X}}
    (hA₁ : ∀ e t y, 1 < ε e * t → A₁ ((m.ends.endAt e).map (t, y)) = liftForm ((X e).1 y)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hd : ∀ k, ∃ C : ℝ≥0, ∀ x, m.bundle.forms.orderSize k (fun x => a x - A₁ x) x ≤
      C * ENNReal.ofReal (Real.exp (-δ₀ * m.ends.time x))) (hr : 0 < r) :
    ∃ B, P.IsConnection B ∧ m.read (B - m.form) = a ∧ ∃ α : ∀ e, FrameOneForm (N e).atlas,
      (∀ e, (N e).bundle.IsConnection (α e) ∧
        (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form)) ∧
          D.TendsTo B α r := by
  obtain ⟨b, hb, hba⟩ := m.exists_read_eq ha
  have hB := isConnection_add m.isConnection hb
  have hα (e : κ) := isConnection_add_ofForm (N e).metric (N e).isOriented (N e).convex_domain
    (N e).isConnection (X e).2.1
  have hαX (e : κ) := toForm_add_ofForm_sub (N e).metric (N e).isOriented (N e).convex_domain
    (N e).isConnection (X e).2.1
  obtain ⟨B₁, hB₁, h1⟩ := exists_slicePart_eq (D := D) (ho := ho) (hA := hA) hB hα (half_pos hr)
  have hbB : m.form + b - m.form = b := add_sub_cancel_left _ _
  have hb₁ := isOneForm_sub hB hB₁
  refine ⟨_, hB, by rw [hbB, hba], _, fun e => ⟨hα e, (hαX e).symm⟩,
    (tendsTo_iff h1 (half_lt_self hr)).2 ((m.isExpSmall_iff hb₁ hr).2 ⟨δ₀, hδ₀, fun k => ?_⟩)⟩
  obtain ⟨C, hC⟩ := hd k
  refine exists_orderSize_le_exp (W := m.ends) (m.isConnection_read hb₁).1 hδ₀ (fun _ => le_rfl)
    fun e => ⟨C, max 1 (r / 2 - δ) + 1, fun p hp => ?_⟩
  have hp' : max 1 (r / 2 - δ) < ε e * p.1 := (lt_add_one _).trans_le hp
  have ht : m.ends.time ((m.ends.endAt e).map p) = ε e * p.1 := m.ends.isEndSystem.apply_map e p
    (((m.ends.endAt e).mem_source_map p).2 (one_pos.trans ((le_max_left _ _).trans_lt hp')))
  have h2 : m.read (m.form + b - B₁) =ᶠ[𝓝 ((m.ends.endAt e).map p)] fun x => a x - A₁ x := by
    filter_upwards [(isOpen_lt continuous_const m.ends.isEndSystem.contMDiff.continuous).mem_nhds
      (hp'.trans_eq ht.symm)] with x hx
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hx
    obtain ⟨e', q, hq, rfl⟩ := m.ends.isEndSystem.exists_map_eq (one_pos.trans h3)
    rw [m.ends.isEndSystem.apply_map e' q hq] at h3 h4
    have h5 := m.read_map_eq hB₁ h1 (max_lt (one_pos.trans h3) h4) q.2
    rw [hαX e'] at h5
    rw [show m.form + b - B₁ = b - (B₁ - m.form) by abel, m.read_sub, hba]
    exact congrArg (_ - ·) (h5.trans (hA₁ e' q.1 q.2 h3).symm)
  rw [MetricBundle.orderSize_congr_of_eventuallyEq k h2, ← ht]
  exact hC _

/-- **Solutions with limits** tend to critical connections after a gauge transformation. -/
theorem exists_tendsTo [∀ e, ConnectedSpace (N e).Space] (hS : ∀ e, (S e).IsRegular)
    {a : Bifold A → FormSpace} (ha : m.bundle.IsConnection a) {x : ∀ e, (S e).CriticalClass}
    (hx : a ∈ withLimits m.ends.toEnd x) (h : ∀ e, ∃ r, (m.ends.toEnd e).IsSolutionAfter a r)
    (hr : 0 < r) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B, P.IsConnection B ∧
      m.read (B - m.form) = m.bundle.gaugeTransform u a ∧
        ∃ (X : ∀ e, {X // (S e).IsCritical X}) (α : ∀ e, FrameOneForm (N e).atlas),
          (∀ e, (⟦X e⟧ : (S e).CriticalClass) = x e) ∧
          (∀ e, (N e).bundle.IsConnection (α e) ∧
            (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form)) ∧
              D.TendsTo B α r := by
  have (e : κ) : ConnectedSpace ((N e).datum (S e)).Slice :=
    inferInstanceAs (ConnectedSpace (N e).Space)
  obtain ⟨u, hu, X, A₁, -, hA₁, hX, δ₀, hδ₀, hd⟩ :=
    QuaternionBundle.Ends.exists_orderSize_sub_le_exp (W := m.ends) hS ha hx h
  obtain ⟨B, hB, hBu, α, hα, h1⟩ := m.exists_tendsTo_of_orderSize_le (ha.gaugeTransform hu) hA₁ hδ₀
    hd hr
  exact ⟨u, hu, B, hB, hBu, X, α, hX, hα, h1⟩

end Model

end BifoldEnds

end FurtherProofs.Orbifold.Official
