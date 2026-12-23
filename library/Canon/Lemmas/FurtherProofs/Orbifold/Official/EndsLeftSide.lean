/-
The left side of the equation of anti-self-duality over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDualPairs

/-!
# The left side of the equation over a bifold with ends

The left side `F⁺ + V` of the perturbed equation of anti-self-duality over a bifold of dimension
four with cylindrical ends is a self-dual two-form.  Over the orbifold with its ends it is the left
side of an equation there.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.IsLeftSide`: the two-form.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isLeftSide_iff`: **the left side** over the
  bifold and over the orbifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isLeftSide`: it exists.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open GaugeAnalysis (isOneForm_add isOneForm_smul isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- The self-dual two-form `v` is the left side of the equation of anti-self-duality at the
connection `B`, with the terms `V` on the ends. -/
def IsLeftSide (D : BifoldEnds g P N ε ρ)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas) (B : FrameOneForm A)
    (v : FrameTwoForm A) : Prop :=
  (∀ i, ∀ z ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
    A.chart i z ≠ D.collar e p) → ∀ μ ν, selfDual g (curvature B) i z μ ν = v i z μ ν) ∧
    ∀ e t, ρ e < ε e * t → ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ,
      flowForm (D.index e) (N e).metric B t i x μ + V e t (slicePart (D.index e) B t) i x μ =
        (2 : ℝ) • v (D.index e i) (timeCons t x) 0 μ.succ

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {B : FrameOneForm A} (hB : P.IsConnection B)
  {v : FrameZeroForm A × FrameTwoForm A}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}

include hB in
/-- The self-dual part of the curvature at a point. -/
private theorem selfDualCurvature_read_eq_iff (hv : v ∈ selfDualPairs g P) {i : A.Index}
    {z : Coord 4} (hz : z ∈ A.domain i) :
    (∀ k : Fin 3, m.bundle.selfDualCurvature (m.read (B - m.form)) k (A.chart i z) =
      m.readValue v (A.chart i z) k.succ) ↔
        ∀ μ ν, selfDual g (curvature B) i z μ ν = v.2 i z μ ν := by
  set β : FrameTwoForm A := fun i => (A.domain i).indicator (curvature B i)
  have h1 := m.readValue_succ_eq_iff (v := (0, β)) (isTwoForm_curvature g ho hA hB) hv.2.1 hz
  refine Iff.trans (forall_congr' fun k => Eq.congr_left ?_)
    (h1.trans (forall₂_congr fun μ ν => ?_))
  · have h2 := m.isBundleMap.selfDualCurvature_eq (fun x _ => m.matrix_mem x)
      (mem_univ (A.chart i z : Bifold A))
        ((isSmooth_toForm g ho hA m.isConnection (isOneForm_sub hB m.isConnection)).isDiffAt _) k
    simp only [Pi.zero_apply, add_zero] at h2
    refine (h2.trans (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_))).trans
      (m.readValue_apply_succ (0, β) (A.chart i z) k).symm
    refine congrArg (PropertyP.selfDual · l) (funext₂ fun j k => ?_)
    rw [toTwoForm_congr g hA (β' := curvature B) fun i x hx => indicator_of_mem hx _]
    exact curvature_toForm g ho hA m.isConnection hB j k _
  · rw [hv.2.2 i z hz]
    simp only [selfDual, β, indicator_of_mem hz]

include ho hA S hB in
/-- The left side on the ends of the bifold. -/
private theorem selfDual_curvature_iff [Finite κ] (hv : v ∈ selfDualPairs g P) {e : κ} {t : ℝ}
    (ht : ρ e < ε e * t) {y : (N e).Slice} {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (h : A.chart i z = D.collar e (t, y)) :
    (∀ μ ν, selfDual g (curvature B) i z μ ν = v.2 i z μ ν) ↔ ∀ a,
      toForm (N e).metric (N e).convex_domain (flowForm (D.index e) (N e).metric B t) y a =
        toForm (N e).metric (N e).convex_domain
          ((2 : ℝ) • timeContraction (D.index e) v.2 t) y a := by
  obtain ⟨δ', hδ', h1⟩ := exists_between (sub_pos.2 ht)
  obtain ⟨m'⟩ := nonempty_model (ho := ho) (hA := hA) (S := S) (D := D) hB hδ'
  obtain ⟨s, rfl, h2⟩ := D.exists_time_eq δ' e t
  have hs : 0 < ε e * s := by linarith
  rw [← m'.selfDualCurvature_read_eq_iff hB hv hz, h, ← m'.map_eq e (s, y) hs]
  exact forall_congr' fun a => Eq.congr (m'.selfDualCurvature_read_map hB hδ'.le e hs a)
    (congrArg (fun v : FormSpace => v a.succ) (m'.readValue_map hv.1 hv.2.1 hv.2.2 e hs))

include hB in
/-- **The left side of the equation** over the bifold and over the orbifold. -/
theorem isLeftSide_iff [Finite κ] (hδ : 0 ≤ δ)
    {Q : (Bifold A → FormSpace) → Bifold A → FormSpace} (hQ : m.IsTermOf Q V)
    (h0 : ∀ e t C, ε e * t ≤ ρ e + δ → V e t C = 0)
    (hV : ∀ e t C, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm (V e t C))
    (hv : v ∈ selfDualPairs g P) (hv0 : v.1 = 0) : D.IsLeftSide V B v.2 ↔
      selfDualForm (m.bundle.selfDualCurvature (m.read (B - m.form))) + Q (m.read (B - m.form)) =
        m.readValue v := by
  obtain ⟨hQ0, hQe⟩ := hQ B hB
  set L := m.bundle.selfDualCurvature (m.read (B - m.form))
  set q := Q (m.read (B - m.form))
  have h2 : selfDualForm L + q = m.readValue v ↔
      ∀ x (k : Fin 3), L k x + q x k.succ = m.readValue v x k.succ := by
    refine ⟨fun h x k => congrArg (fun u : FormSpace => u k.succ) (congrFun h x), fun h =>
      funext fun x => PiLp.ext (Fin.cases ?_ (h x))⟩
    have h1 : q x 0 = 0 := by
      by_cases hx : m.ends.time x ≤ 0
      · rw [hQ0 x hx]
        rfl
      · obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (not_le.1 hx)
        exact congrArg (fun v : FormSpace => v 0)
          (hQe e p (((m.ends.endAt e).mem_source_map p).1 hp))
    have h2 : toSection v.1 x = 0 := (congrArg spinCLM (congrFun₂ hv0 _ _)).trans (map_zero _)
    rw [readValue_apply_zero, h2, map_zero, neg_zero]
    exact (zero_add _).trans h1
  have h3 {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) (h : m.ends.time (A.chart i z) ≤ 0) :
      (∀ k : Fin 3, L k (A.chart i z) + q (A.chart i z) k.succ =
        m.readValue v (A.chart i z) k.succ) ↔
          ∀ μ ν, selfDual g (curvature B) i z μ ν = v.2 i z μ ν := by
    rw [← m.selfDualCurvature_read_eq_iff hB hv hz]
    exact forall_congr' fun k => Eq.congr_left
      ((congrArg (fun v : FormSpace => _ + v k.succ) (hQ0 _ h)).trans (add_zero _))
  have h4 (e : κ) {t : ℝ} (ht : ρ e < ε e * t) : (∀ (y : (N e).Slice) (k : Fin 3),
      L k (D.collar e (t, y)) + q (D.collar e (t, y)) k.succ =
        m.readValue v (D.collar e (t, y)) k.succ) ↔
          ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ, flowForm (D.index e) (N e).metric B t i x μ +
            V e t (slicePart (D.index e) B t) i x μ =
              (2 : ℝ) • v.2 (D.index e i) (timeCons t x) 0 μ.succ := by
    have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB).2
    set C := slicePart (D.index e) B t
    set l := flowForm (D.index e) (N e).metric B t
    have hw := isOneForm_smul (-2 : ℝ) ((D.isPiece e).isOneForm_timeContraction (D.isPullBack e)
      hv.2.1 ht)
    set w := timeContraction (D.index e) v.2 t
    have hb : (N e).bundle.IsOneForm fun i => ((N e).atlas.domain i).indicator
        ((l + V e t C + (-2 : ℝ) • w) i) := by
      convert isOneForm_add (isOneForm_add ((D.isPiece e).isOneForm_flowForm ht hB
        (N e).convex_domain (D.isPullBack e) (N e).isOriented) (hV e t C hC)) hw using 1
      funext i x
      by_cases hx : x ∈ (N e).atlas.domain i
      · simp [indicator_of_mem hx, l]
      · simp only [indicator_of_notMem hx, Pi.add_apply, (hV e t C hC).2.1 i x hx, add_zero,
          hw.2.1 i x hx]
    have h5 := toForm_eq_zero_iff (b := l + V e t C + (-2 : ℝ) • w) (N e).metric
        (N e).convex_domain hb
    rw [toForm_add, toForm_add, toForm_smul] at h5
    refine Iff.trans (forall_congr' fun y => ?_) (h5.trans (forall_congr' fun i =>
      forall₃_congr fun x hx μ => ?_))
    · have h6 (a : Fin 3) : (toForm (N e).metric (N e).convex_domain l +
          toForm (N e).metric (N e).convex_domain (V e t C) +
            (-2 : ℝ) • toForm (N e).metric (N e).convex_domain w) y a = 0 ↔
          toForm (N e).metric (N e).convex_domain l y a +
          toForm (N e).metric (N e).convex_domain (V e t C) y a =
            toForm (N e).metric (N e).convex_domain ((2 : ℝ) • w) y a := by
        rw [toForm_smul, neg_smul, ← sub_eq_add_neg]
        exact sub_eq_zero
      simp only [h6]
      by_cases ht' : ρ e + δ < ε e * t
      · obtain ⟨s, rfl, h7⟩ := D.exists_time_eq δ e t
        have hs : 0 < ε e * s := by linarith
        rw [← m.map_eq e (s, y) hs]
        refine forall_congr' fun a => Eq.congr (congrArg₂ (· + ·)
          (m.selfDualCurvature_read_map hB hδ e (p := (s, y)) hs a)
            (congrArg (fun v : FormSpace => v a.succ) (hQe e (s, y) hs)))
          (congrArg (fun v : FormSpace => v a.succ) (m.readValue_map hv.1 hv.2.1 hv.2.2 e hs))
      · obtain ⟨i, z, hz, hzc⟩ := A.exists_chart (D.collar e (t, y))
        have h7 : m.ends.time (A.chart i z) ≤ 0 := hzc ▸ not_lt.1 fun h =>
          ht' ((m.time_collar_pos_iff hδ e (p := (t, y)) ht).1 h)
        rw [h0 e t C (not_lt.1 ht'), toForm_zero, ← hzc]
        refine (h3 hz h7).trans ((selfDual_curvature_iff (ho := ho) (hA := hA) (S := S) hB hv ht hz
          hzc).trans (forall_congr' fun a => Eq.congr_left (add_zero _).symm))
    · rw [← sub_eq_zero (b := (2 : ℝ) • _)]
      refine Eq.congr_left ?_
      simp only [Pi.add_apply, Pi.smul_apply, w, timeContraction]
      module
  have h5 {x : W} (hx : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → x ≠ D.collar e p) :
      m.ends.time x ≤ 0 := by
    refine not_lt.1 fun h => ?_
    obtain ⟨e, p, hp, hpx⟩ := m.ends.isEndSystem.exists_map_eq h
    have hp' : 0 < ε e * p.1 := ((m.ends.endAt e).mem_source_map p).1 hp
    exact hx e (D.time δ e p.1, p.2) (by rw [D.sign_mul_time]; linarith)
      (hpx.symm.trans (m.map_eq e p hp'))
  rw [h2]
  refine ⟨fun h (x : W) => ?_, fun h => ⟨fun i z hz hx => (h3 hz (h5 hx)).1 (h _),
    fun e t ht => (h4 e ht).1 fun y => h _⟩⟩
  by_cases hx : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → x ≠ D.collar e p
  · obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
    exact (h3 hz (h5 hx)).2 (h.1 i z hz hx)
  · push Not at hx
    obtain ⟨e, p, hp, rfl⟩ := hx
    exact (h4 e hp).2 (h.2 e p.1 hp) p.2

include hB in
/-- **The left side exists.** -/
theorem exists_isLeftSide [MeasurableSpace W] [BorelSpace W] [Finite κ] (hδ : 0 ≤ δ)
    {Q : Perturbation m.bundle} (hQ : m.IsTermOf Q.toFun V)
    (h0 : ∀ e t C, ε e * t ≤ ρ e + δ → V e t C = 0)
    (hV : ∀ e t C, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm (V e t C)) :
    ∃ v, (0, v) ∈ selfDualPairs g P ∧ D.IsLeftSide V B v := by
  have ha := m.isConnection_read (isOneForm_sub hB m.isConnection)
  set a := m.read (B - m.form)
  have h1 : ∀ x k, (selfDualForm (m.bundle.selfDualCurvature a) x k).re = 0 := fun x =>
    Fin.cases rfl fun k => by
      simp [selfDualForm, QuaternionBundle.selfDualCurvature, FurtherProofs.PropertyP.selfDual,
        QuaternionBundle.re_curvature ha.2 (ha.1.isDiffAt x)]
  obtain ⟨v, hv⟩ := m.exists_readValue_eq ((m.bundle.isSmooth_selfDualCurvature ha.1).add
    (Q.isSmooth ha)) fun x k =>
      (congrArg₂ (· + ·) (h1 x k) (Q.re_eq_zero x k ha)).trans (add_zero 0)
  have hv' : (0, v.1.2) ∈ selfDualPairs g P := ⟨(selfDualPairs g P).zero_mem.1, v.2.2⟩
  refine ⟨v.1.2, hv', (m.isLeftSide_iff hB hδ hQ h0 hV hv' rfl).2 (hv.symm.trans ?_)⟩
  refine funext fun x => PiLp.ext (Fin.cases ?_ fun k => ?_)
  · have h2 : toSection (0 : FrameZeroForm A) x = 0 := map_zero spinCLM
    have h3 : m.readValue (0, v.1.2) x 0 = 0 := by
      rw [readValue_apply_zero, h2, map_zero, neg_zero]
    rw [h3, hv]
    exact (zero_add _).trans (Q.apply_zero x ha)
  · rw [readValue_apply_succ, readValue_apply_succ]

end Model

end FurtherProofs.Orbifold.Official.BifoldEnds
