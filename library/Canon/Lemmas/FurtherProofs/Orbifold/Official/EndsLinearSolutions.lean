/-
The solutions of the linearised equation over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CovAdjoint
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinear

/-!
# The solutions of the linearised equation over a bifold with ends

Over a bifold of dimension four with cylindrical ends the linearised equation with gauge fixing has
on the ends the derivatives of the terms of the slices.  Its solutions are those over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds.SolvesLinearized`: the equation over the bifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsDerivOf`: the derivatives of the terms over
  the orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.solvesLinearized_iff`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- The image of the one-form `u` under the linearised equation with gauge fixing at the connection
`B` is `v`.  On the ends the derivatives `V` of the terms are added. -/
def SolvesLinearized (D : BifoldEnds g P N ε ρ)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas)
    (B u : FrameOneForm A) (v : FrameZeroForm A × FrameTwoForm A) : Prop :=
  (∀ i, ∀ z ∈ A.domain i, covAdjoint g B u i z = v.1 i z) ∧
    (∀ i, ∀ z ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
      A.chart i z ≠ D.collar e p) → ∀ μ ν, selfDual g (covCurl B u) i z μ ν = v.2 i z μ ν) ∧
    ∀ e t, ρ e < ε e * t → ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ,
      linearFlowForm (D.index e) (N e).metric B u t i x μ +
          V e t (slicePart (D.index e) B t) (slicePart (D.index e) u t) i x μ =
        (2 : ℝ) • v.2 (D.index e i) (timeCons t x) 0 μ.succ

/-- The left side of the linearised equation is a one-form on the slice. -/
theorem isOneForm_linearFlowForm (D : BifoldEnds g P N ε ρ) {B u : FrameOneForm A} {e : κ} {t : ℝ}
    (ht : ρ e < ε e * t) (hB : P.IsConnection B) (hu : P.IsOneForm u) :
    (N e).bundle.IsOneForm fun i =>
      ((N e).atlas.domain i).indicator (linearFlowForm (D.index e) (N e).metric B u t i) := by
  have h1 (c : ℝ) := (D.isPiece e).isOneForm_flowForm ht (isConnection_add hB (isOneForm_smul c hu))
    (N e).convex_domain (D.isPullBack e) (N e).isOriented
  convert isOneForm_add (isOneForm_smul (2⁻¹ : ℝ) (h1 1)) (isOneForm_smul (-2⁻¹ : ℝ) (h1 (-1)))
    using 1
  have hd {b : FrameOneForm A} (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun z => b i z μ) (A.domain i))
      {i : (N e).atlas.Index} {x : Coord 3} (hx : x ∈ (N e).atlas.domain i) (μ : Fin 4) :
      DifferentiableAt ℝ (fun z => b (D.index e i) z μ) (timeCons t x) :=
    ((hb _ μ).contDiffAt ((A.isOpen_domain _).mem_nhds ((D.isPiece e).timeCons_mem ht hx)))
      |>.differentiableAt (by simp)
  funext i x μ
  by_cases hx : x ∈ (N e).atlas.domain i
  · simp only [Pi.add_apply, Pi.smul_apply, indicator_of_mem hx]
    have h2 := flowForm_sub (g' := (N e).metric) (hd hB.1 hx) (hd hu.1 hx) μ
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h2
  · simp only [Pi.add_apply, Pi.smul_apply, indicator_of_notMem hx, Pi.zero_apply]
    module

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {B u : FrameOneForm A} {v : FrameZeroForm A × FrameTwoForm A}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}

/-- The derivative `Q` of a term over the orbifold is `V` on the ends, and between them it is
zero. -/
def IsDerivOf (Q : (Bifold A → FormSpace) → (Bifold A → FormSpace) → Bifold A → FormSpace)
    (V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas) :
    Prop :=
  ∀ B u, P.IsConnection B → P.IsOneForm u →
    (∀ x, m.ends.time x ≤ 0 → Q (m.read (B - m.form)) (m.read u) x = 0) ∧
    ∀ e (p : ℝ × (N e).Slice), 0 < ε e * p.1 →
      Q (m.read (B - m.form)) (m.read u) ((m.ends.endAt e).map p) =
        liftForm (toForm (N e).metric (N e).convex_domain
          (V e (D.time δ e p.1) (slicePart (D.index e) B (D.time δ e p.1))
            (slicePart (D.index e) u (D.time δ e p.1))) p.2)

/-- Self-dual two-forms between the ends. -/
theorem deformation_read_succ_eq_iff (hB : P.IsConnection B) (hu : P.IsOneForm u)
    (hv₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) {i : A.Index}
    {z : Coord 4} (hz : z ∈ A.domain i) :
    (∀ a : Fin 3, m.bundle.deformation (m.read (B - m.form)) (m.read u) (A.chart i z) a.succ =
      m.readValue v (A.chart i z) a.succ) ↔
        ∀ μ ν, selfDual g (covCurl B u) i z μ ν = v.2 i z μ ν := by
  set x : Bifold A := A.chart i z
  have h1 := m.readValue_succ_eq_iff (v := (0, fun i => (A.domain i).indicator (covCurl B u i)))
    (isTwoForm_covCurl hB hu) hv₂ hz
  refine Iff.trans (forall_congr' fun a => Eq.congr_left ?_)
    (h1.trans (forall₂_congr fun μ ν => ?_))
  · rw [m.deformation_read hB hu, readValue_apply_succ,
      ← toTwoForm_congr g hA (β := fun i => (A.domain i).indicator (covCurl B u i))
        fun i x hx => indicator_of_mem hx _]
    exact (m.readValue_apply_succ (0, fun i => (A.domain i).indicator (covCurl B u i)) x a).symm
  · rw [hv i z hz]
    simp only [selfDual, indicator_of_mem hz]

include ho in
private theorem toSection_covAdjoint_iff (hB : P.IsConnection B) (hu : P.IsOneForm u)
    (hv₁ : P.IsZeroForm v.1) : (∀ x : Bifold A, toSection (covAdjoint g B u) x = toSection v.1 x) ↔
      ∀ i, ∀ z ∈ A.domain i, covAdjoint g B u i z = v.1 i z := by
  set γ : FrameZeroForm A := fun i => (A.domain i).indicator (covAdjoint g B u i)
  have hγ : P.IsZeroForm γ := isZeroForm_covAdjoint g ho hB hu
  have h1 : toSection γ = toSection (covAdjoint g B u) := funext fun x =>
    congrArg spinCLM (indicator_of_mem (Over.coord_mem (OrbifoldSpace.lift x)) _)
  rw [← h1]
  refine ⟨fun h i z hz => ?_, fun h x => ?_⟩
  · have h2 : γ = v.1 := by rw [← ofSection_toSection hγ, funext h, ofSection_toSection hv₁]
    rw [← h2]
    exact (indicator_of_mem hz _).symm
  · have h2 : γ = v.1 := funext₂ fun i z => by
      by_cases hz : z ∈ A.domain i
      · exact (indicator_of_mem hz _).trans (h i z hz)
      · exact (indicator_of_notMem hz _).trans (hv₁.2.1 i z hz).symm
    rw [h2]

include ho hA S in
/-- The linearised equation on the ends of the bifold. -/
private theorem selfDual_covCurl_iff [Finite κ] (hB : P.IsConnection B) (hu : P.IsOneForm u)
    (hv₁ : P.IsZeroForm v.1) (hv₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) {e : κ} {t : ℝ}
    (ht : ρ e < ε e * t) {y : (N e).Slice} {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (h : A.chart i z = D.collar e (t, y)) :
    (∀ μ ν, selfDual g (covCurl B u) i z μ ν = v.2 i z μ ν) ↔ ∀ a,
      toForm (N e).metric (N e).convex_domain (linearFlowForm (D.index e) (N e).metric B u t) y a =
        toForm (N e).metric (N e).convex_domain
          ((2 : ℝ) • timeContraction (D.index e) v.2 t) y a := by
  obtain ⟨δ', hδ', h1⟩ := exists_between (sub_pos.2 ht)
  obtain ⟨m'⟩ := nonempty_model (ho := ho) (hA := hA) (S := S) (D := D) hB hδ'
  obtain ⟨s, rfl, h2⟩ := D.exists_time_eq δ' e t
  have hs : 0 < ε e * s := by linarith
  rw [← m'.deformation_read_succ_eq_iff hB hu hv₂ hv hz, h, ← m'.map_eq e (s, y) hs]
  refine forall_congr' fun a => Eq.congr (m'.deformation_read_map hδ'.le hB hu e hs a) ?_
  exact congrArg (fun v : FormSpace => v a.succ) (m'.readValue_map hv₁ hv₂ hv e hs)

/-- **The solutions of the linearised equation** over the bifold and over the orbifold. -/
theorem solvesLinearized_iff [Finite κ] (hδ : 0 ≤ δ)
    {Q : (Bifold A → FormSpace) → (Bifold A → FormSpace) → Bifold A → FormSpace}
    (hQ : m.IsDerivOf Q V) (h0 : ∀ e t C c, ε e * t ≤ ρ e + δ → V e t C c = 0)
    (hV : ∀ e t C c, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm c →
      (N e).bundle.IsOneForm (V e t C c))
    (hB : P.IsConnection B) (hu : P.IsOneForm u) (hv₁ : P.IsZeroForm v.1) (hv₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) :
    D.SolvesLinearized V B u v ↔ ∀ x, m.bundle.deformation (m.read (B - m.form)) (m.read u) x +
      Q (m.read (B - m.form)) (m.read u) x = m.readValue v x := by
  obtain ⟨hQ0, hQe⟩ := hQ B u hB hu
  set L := m.bundle.deformation (m.read (B - m.form)) (m.read u)
  set q := Q (m.read (B - m.form)) (m.read u)
  have hq (x : Bifold A) : q x 0 = 0 := by
    by_cases hx : m.ends.time x ≤ 0
    · rw [hQ0 x hx]
      rfl
    · obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (not_le.1 hx)
      exact congrArg (fun v : FormSpace => v 0) (hQe e p (((m.ends.endAt e).mem_source_map p).1 hp))
  have h1 : (∀ x, (L x + q x) 0 = m.readValue v x 0) ↔
      ∀ i, ∀ z ∈ A.domain i, covAdjoint g B u i z = v.1 i z := by
    rw [← toSection_covAdjoint_iff (ho := ho) hB hu hv₁]
    refine forall_congr' fun x => ?_
    rw [PiLp.add_apply, hq, add_zero, show L x = _ from m.deformation_read hB hu x,
      readValue_apply_zero, readValue_apply_zero, neg_inj, (m.turn x).symm.injective.eq_iff]
  have h2 : (∀ x, L x + q x = m.readValue v x) ↔ (∀ x, (L x + q x) 0 = m.readValue v x 0) ∧
      ∀ x (a : Fin 3), (L x + q x) a.succ = m.readValue v x a.succ :=
    ⟨fun h => ⟨fun x => by rw [h], fun x a => by rw [h]⟩,
      fun h x => PiLp.ext (Fin.cases (h.1 x) (h.2 x))⟩
  rw [h2, h1]
  refine and_congr_right fun _ => ?_
  have h3 {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) (h : m.ends.time (A.chart i z) ≤ 0) :
      (∀ a : Fin 3, (L (A.chart i z) + q (A.chart i z)) a.succ =
        m.readValue v (A.chart i z) a.succ) ↔
          ∀ μ ν, selfDual g (covCurl B u) i z μ ν = v.2 i z μ ν := by
    rw [← m.deformation_read_succ_eq_iff hB hu hv₂ hv hz]
    exact forall_congr' fun a => Eq.congr_left
      ((congrArg (fun v : FormSpace => _ + v a.succ) (hQ0 _ h)).trans (add_zero _))
  have h4 (e : κ) {t : ℝ} (ht : ρ e < ε e * t) : (∀ (y : (N e).Slice) (a : Fin 3),
      (L (D.collar e (t, y)) + q (D.collar e (t, y))) a.succ =
        m.readValue v (D.collar e (t, y)) a.succ) ↔
          ∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ μ,
            linearFlowForm (D.index e) (N e).metric B u t i x μ +
              V e t (slicePart (D.index e) B t) (slicePart (D.index e) u t) i x μ =
                (2 : ℝ) • v.2 (D.index e i) (timeCons t x) 0 μ.succ := by
    have hC := ((D.isPiece e).isConnection_slicePart (D.isPullBack e) ht hB).2
    have hc := ((D.isPiece e).isOneForm_slicePart (D.isPullBack e) ht hu).2
    set C := slicePart (D.index e) B t
    set c := slicePart (D.index e) u t
    set l := linearFlowForm (D.index e) (N e).metric B u t
    have hw := isOneForm_smul (-2 : ℝ) ((D.isPiece e).isOneForm_timeContraction (D.isPullBack e)
      hv₂ ht)
    set w := timeContraction (D.index e) v.2 t
    have hb : (N e).bundle.IsOneForm fun i => ((N e).atlas.domain i).indicator
        ((l + V e t C c + (-2 : ℝ) • w) i) := by
      convert isOneForm_add (isOneForm_add (D.isOneForm_linearFlowForm ht hB hu) (hV e t C c hC hc))
        hw using 1
      funext i x
      by_cases hx : x ∈ (N e).atlas.domain i
      · simp [indicator_of_mem hx, l]
      · simp only [indicator_of_notMem hx, Pi.add_apply, (hV e t C c hC hc).2.1 i x hx, add_zero,
          hw.2.1 i x hx]
    have h5 := toForm_eq_zero_iff (b := l + V e t C c + (-2 : ℝ) • w) (N e).metric
        (N e).convex_domain hb
    rw [toForm_add, toForm_add, toForm_smul] at h5
    refine Iff.trans (forall_congr' fun y => ?_) (h5.trans (forall_congr' fun i =>
      forall₃_congr fun x hx μ => ?_))
    · have h6 (a : Fin 3) : (toForm (N e).metric (N e).convex_domain l +
          toForm (N e).metric (N e).convex_domain (V e t C c) +
            (-2 : ℝ) • toForm (N e).metric (N e).convex_domain w) y a = 0 ↔
          toForm (N e).metric (N e).convex_domain l y a +
          toForm (N e).metric (N e).convex_domain (V e t C c) y a =
            toForm (N e).metric (N e).convex_domain ((2 : ℝ) • w) y a := by
        rw [toForm_smul, neg_smul, ← sub_eq_add_neg]
        exact sub_eq_zero
      simp only [h6]
      by_cases ht' : ρ e + δ < ε e * t
      · obtain ⟨s, rfl, h7⟩ := D.exists_time_eq δ e t
        have hs : 0 < ε e * s := by linarith
        rw [← m.map_eq e (s, y) hs]
        refine forall_congr' fun a => Eq.congr (congrArg₂ (· + ·)
          (m.deformation_read_map hδ hB hu e hs a)
            (congrArg (fun v : FormSpace => v a.succ) (hQe e (s, y) hs)))
          (congrArg (fun v : FormSpace => v a.succ) (m.readValue_map hv₁ hv₂ hv e hs))
      · obtain ⟨i, z, hz, hzc⟩ := A.exists_chart (D.collar e (t, y))
        have h7 : m.ends.time (A.chart i z) ≤ 0 := hzc ▸ not_lt.1 fun h =>
          ht' ((m.time_collar_pos_iff hδ e (p := (t, y)) ht).1 h)
        rw [h0 e t C c (not_lt.1 ht'), toForm_zero, ← hzc]
        refine (h3 hz h7).trans ((selfDual_covCurl_iff (ho := ho) (hA := hA) (S := S) hB hu hv₁ hv₂
          hv ht hz hzc).trans (forall_congr' fun a => Eq.congr_left (add_zero _).symm))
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
  refine ⟨fun h (x : W) => ?_, fun h => ⟨fun i z hz hx => (h3 hz (h5 hx)).1 (h _),
    fun e t ht => (h4 e ht).1 fun y => h _⟩⟩
  by_cases hx : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → x ≠ D.collar e p
  · obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
    exact (h3 hz (h5 hx)).2 (h.1 i z hz hx)
  · push Not at hx
    obtain ⟨e, p, hp, rfl⟩ := hx
    exact (h4 e hp).2 (h.2 e p.1 hp) p.2

end Model

end FurtherProofs.Orbifold.Official.BifoldEnds
