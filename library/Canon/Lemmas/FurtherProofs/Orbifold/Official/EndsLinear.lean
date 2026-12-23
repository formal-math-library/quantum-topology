/-
The linearised equation over bifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions

/-!
# The linearised equation over a bifold with ends

The linearised equation with gauge fixing over a bifold of dimension four with cylindrical ends is
the one over the orbifold with its ends.

## Main definitions

* `FurtherProofs.Orbifold.Official.linearFlowForm`: the linearised equation on a product piece.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readValue`: sections and two-forms on the
  bifold over the orbifold.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.deformation_read`: the linearised equation.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.deformation_read_map`: on the ends.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.InstantonKnot (consForm formMap)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

section Piece

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {K : Set M} {A' : BifoldAtlas 3 J M K}

/-- The left side of the linearised equation of gradient lines, without a perturbation, at the time
`t` for the connection `B` and the one-form `u` over a piece. -/
def linearFlowForm (k : A'.Index → A.Index) (g : BifoldMetric A') (B u : FrameOneForm A) (t : ℝ) :
    FrameOneForm A' := fun i x μ =>
  covCurl B u (k i) (timeCons t x) 0 μ.succ +
    starTwo g (covCurl (slicePart k B t) (slicePart k u t)) i x μ

/-- The curvatures of two connections. -/
private theorem curvature_sub {n : ℕ} {A : BifoldAtlas n I W R} {B u : FrameOneForm A} {i : A.Index}
    {x : Coord n} (hB : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x)
    (hu : ∀ μ, DifferentiableAt ℝ (fun y => u i y μ) x) (μ ν : Fin n) :
    curvature (B + (1 : ℝ) • u) i x μ ν - curvature (B + (-1 : ℝ) • u) i x μ ν =
      (2 : ℝ) • covCurl B u i x μ ν := by
  rw [curvature_line hB hu, curvature_line hB hu, neg_one_sq, one_pow]
  module

theorem flowForm_sub {k : A'.Index → A.Index} {g' : BifoldMetric A'} {B u : FrameOneForm A}
    {t : ℝ} {i : A'.Index} {x : Coord 3}
    (hB : ∀ μ, DifferentiableAt ℝ (fun z => B (k i) z μ) (timeCons t x))
    (hu : ∀ μ, DifferentiableAt ℝ (fun z => u (k i) z μ) (timeCons t x)) (μ : Fin 3) :
    flowForm k g' (B + (1 : ℝ) • u) t i x μ - flowForm k g' (B + (-1 : ℝ) • u) t i x μ =
      (2 : ℝ) • linearFlowForm k g' B u t i x μ := by
  have h1 {b : FrameOneForm A} (hb : ∀ μ, DifferentiableAt ℝ (fun z => b (k i) z μ) (timeCons t x))
      (μ : Fin 3) : DifferentiableAt ℝ (fun y => slicePart k b t i y μ) x :=
    DifferentiableAt.comp x (f := fun y => timeCons t y) (hb μ.succ)
      (timeEquiv.differentiableAt.comp x ((differentiableAt_const t).prodMk differentiableAt_id))
  have h2 := curvature_sub (h1 hB) (h1 hu)
  have h3 : starTwo g' (curvature (slicePart k (B + (1 : ℝ) • u) t)) i x μ -
      starTwo g' (curvature (slicePart k (B + (-1 : ℝ) • u) t)) i x μ =
        (2 : ℝ) • starTwo g' (covCurl (slicePart k B t) (slicePart k u t)) i x μ := by
    simp only [starTwo, smul_comm (2 : ℝ), ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← h2]
    exact Finset.sum_congr rfl fun d _ => congrArg _ (smul_sub _ _ _).symm
  rw [linearFlowForm, smul_add, ← h3, ← curvature_sub hB hu]
  exact add_sub_add_comm _ _ _ _

end Piece

/-- The linearised equation by the self-dual parts of the curvatures of two connections. -/
private theorem selfDualCurvature_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
    [I.Boundaryless] {F : QuaternionBundle T} {a b : X → FormSpace} (ha : F.forms.IsSmooth a)
    (hb : F.forms.IsSmooth b) (i : Fin 3) (x : X) :
    F.selfDualCurvature (a + (1 : ℝ) • b) i x - F.selfDualCurvature (a + (-1 : ℝ) • b) i x =
      (2 : ℝ) • F.deformation a b x i.succ := by
  have h (c : ℝ) : F.selfDualCurvature (a + c • b) i x = F.selfDualCurvature a i x +
      c • F.deformation a b x i.succ +
        (c * c) • ((1 / 2 : ℝ) • PropertyP.formBracket (b x) (b x) i.succ) := by
    have h1 := QuaternionBundle.selfDualCurvature_add (ha.isDiffAt x) ((hb.const_smul c).isDiffAt x)
      i
    have h2 : F.deformation a (fun y => c • b y) x = c • F.deformation a b x :=
      QuaternionBundle.deformation_const_smul a c (hb.isDiffAt x)
    rw [h2] at h1
    refine h1.trans ?_
    simp [smul_smul, mul_comm, mul_assoc]
  rw [h, h]
  module

section Combinations

variable {n : ℕ} {A : BifoldAtlas n I W R} {P : BifoldBundle A}

set_option maxSynthPendingDepth 3 in
/-- Sections combine linearly. -/
theorem isZeroForm_add_smul {a b : FrameZeroForm A} (ha : P.IsZeroForm a) (hb : P.IsZeroForm b)
    (c : ℝ) : P.IsZeroForm (a + c • b) :=
  ⟨fun i => (ha.1 i).add ((hb.1 i).const_smul c),
    fun i x hx => by simp [ha.2.1 i x hx, hb.2.1 i x hx],
    fun i x => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [star_add, star_smul, ha.2.2.1 i x, hb.2.2.1 i x, star_trivial, smul_neg, neg_add],
    fun i j V ψ h x hr hf => by
      simp only [Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        ha.2.2.2 i j V ψ h x hr hf, hb.2.2.2 i j V ψ h x hr hf]⟩

theorem isZeroForm_neg {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) : P.IsZeroForm (-γ) := by
  convert isZeroForm_add_smul hγ hγ (-2) using 1
  module

set_option maxSynthPendingDepth 3 in
/-- Two-forms combine linearly. -/
theorem isTwoForm_add_smul {a b : FrameTwoForm A} (ha : P.IsTwoForm a) (hb : P.IsTwoForm b)
    (c : ℝ) : P.IsTwoForm (a + c • b) :=
  ⟨fun i μ ν => (ha.1 i μ ν).add ((hb.1 i μ ν).const_smul c),
    fun i x hx => by simp [ha.2.1 i x hx, hb.2.1 i x hx],
    fun i x μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [star_add, star_smul, ha.2.2.1 i x, hb.2.2.1 i x, star_trivial, smul_neg, neg_add],
    fun i x μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [ha.2.2.2.1 i x, hb.2.2.2.1 i x, smul_neg, neg_add],
    fun i j V ψ h x hr hf μ ν => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ c, Finset.sum_add_distrib,
        ← Finset.smul_sum, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        ha.2.2.2.2 i j V ψ h x hr hf, hb.2.2.2.2 i j V ψ h x hr hf]⟩

end Combinations

set_option maxSynthPendingDepth 3 in
/-- The self-dual part is linear. -/
theorem selfDual_add_smul (g : BifoldMetric A) (a b : FrameTwoForm A) (c : ℝ) (i : A.Index)
    (z : Coord 4) (μ ν : Fin 4) :
    selfDual g (a + c • b) i z μ ν = selfDual g a i z μ ν + c • selfDual g b i z μ ν := by
  simp only [selfDual, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm _ c, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  abel

namespace BifoldEnds

variable {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {B u : FrameOneForm A} {v : FrameZeroForm A × FrameTwoForm A}

/-- Sections and two-forms on the bifold as values of the linearised equation over the orbifold. -/
def readValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) : FormSpace :=
  formMap (valueTurn (m.matrix x)) (m.turn x).symm (toValue g hA (-v.1, v.2) x)

theorem read_add_smul (b b' : FrameOneForm A) (c : ℝ) :
    m.read (b + c • b') = m.read b + c • m.read b' :=
  funext fun x => by simp [read, toForm_add, toForm_smul]

/-- **The linearised equation** over the bifold and over the orbifold. -/
theorem deformation_read (hB : P.IsConnection B) (hu : P.IsOneForm u) (x : Bifold A) :
    m.bundle.deformation (m.read (B - m.form)) (m.read u) x =
      m.readValue (covAdjoint g B u, covCurl B u) x := by
  have h1 {b : FrameOneForm A} (hb : P.IsOneForm b) :=
    (isSmooth_toForm g ho hA m.isConnection hb).isDiffAt x
  have h2 := m.isBundleMap.deformation_eq
    (fun x _ => m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)) (mem_univ x)
      (h1 (isOneForm_sub hB m.isConnection)) (h1 hu)
  simp only [Pi.zero_apply, add_zero] at h2
  refine h2.trans (congrArg _ (PiLp.ext (Fin.cases ?_ fun i => ?_)))
  · exact (divergence_toForm_add g ho hA m.isConnection hB hu x).trans
      (congrFun (toSection_neg (covAdjoint g B u)) x).symm
  · exact congrArg (PropertyP.selfDual · i) (funext₂ fun j k =>
      covExtDeriv_toForm g ho hA m.isConnection hB hu j k x)

/-- The linearised equation on the ends. -/
theorem deformation_read_map (hδ : 0 ≤ δ) (hB : P.IsConnection B) (hu : P.IsOneForm u) (e : κ)
    {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) (a : Fin 3) :
    m.bundle.deformation (m.read (B - m.form)) (m.read u) ((m.ends.endAt e).map p) a.succ =
      toForm (N e).metric (N e).convex_domain
        (linearFlowForm (D.index e) (N e).metric B u (D.time δ e p.1)) p.2 a := by
  have ht : ρ e < ε e * D.time δ e p.1 := by
    rw [D.sign_mul_time]
    linarith
  have h1 (c : ℝ) := m.selfDualCurvature_read_map (isConnection_add hB (isOneForm_smul c hu)) hδ e
    hp a
  have h2 := selfDualCurvature_sub (m.isConnection_read (isOneForm_sub hB m.isConnection)).1
    (m.isConnection_read hu).1 a ((m.ends.endAt e).map p)
  rw [← m.read_add_smul, ← m.read_add_smul] at h2
  simp only [sub_add_eq_add_sub, h1] at h2
  have hd {b : FrameOneForm A} (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun z => b i z μ) (A.domain i))
      {i : (N e).atlas.Index} {x : Coord 3} (hx : x ∈ (N e).atlas.domain i) (μ : Fin 4) :
      DifferentiableAt ℝ (fun z => b (D.index e i) z μ) (timeCons (D.time δ e p.1) x) :=
    ((hb _ μ).contDiffAt ((A.isOpen_domain _).mem_nhds ((D.isPiece e).timeCons_mem ht hx)))
      |>.differentiableAt (by simp)
  have h3 := toForm_congr (N e).metric (N e).convex_domain (b := flowForm (D.index e) (N e).metric
    (B + (1 : ℝ) • u) (D.time δ e p.1) - flowForm (D.index e) (N e).metric (B + (-1 : ℝ) • u)
      (D.time δ e p.1)) (b' := (2 : ℝ) • linearFlowForm (D.index e) (N e).metric B u
        (D.time δ e p.1)) fun i x hx => funext fun μ => flowForm_sub (hd hB.1 hx) (hd hu.1 hx) μ
  rw [toForm_sub, toForm_smul] at h3
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) (h2.symm.trans
    (congrArg (fun f : Bifold (N e).atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => f p.2 a) h3))

/-- Sections and self-dual two-forms on the ends of the orbifold. -/
theorem readValue_map (h₁ : P.IsZeroForm v.1) (h₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) (e : κ)
    {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) : m.readValue v ((m.ends.endAt e).map p) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2
        (-toSection (fun i x => v.1 (D.index e i) (timeCons (D.time δ e p.1) x)) p.2,
          toForm (N e).metric (N e).convex_domain
            ((2 : ℝ) • timeContraction (D.index e) v.2 (D.time δ e p.1)) p.2)) :=
  (m.formMap_toValue (v := (-v.1, v.2)) e p (isZeroForm_neg h₁) h₂ hv hp).trans
    (congrArg (fun s => consForm 3 ℍ[ℝ] (WithLp.toLp 2 (s, _)))
      (congrFun (toSection_neg fun i x => v.1 (D.index e i) (timeCons (D.time δ e p.1) x)) p.2))

theorem readValue_apply_zero (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) :
    m.readValue v x 0 = -(m.turn x).symm (toSection v.1 x) := by
  refine (FurtherProofs.InstantonKnot.formMap_apply_eq _ _ _ _).trans ?_
  rw [← map_neg]
  refine congrArg _ ((PropertyP.formTurn_valueTurn_zero _ _).trans ?_)
  exact congrFun (toSection_neg v.1) x

theorem readValue_apply_succ (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) (a : Fin 3) :
    m.readValue v x a.succ = (m.turn x).symm (∑ b, PropertyP.selfDualTurn (m.matrix x) a b •
      PropertyP.selfDual (fun j k => toTwoForm g hA v.2 j k x) b) :=
  (FurtherProofs.InstantonKnot.formMap_apply_eq _ _ _ _).trans
    (congrArg _ (PropertyP.formTurn_valueTurn_succ _ _ _))

private theorem toTwoForm_add (β β' : FrameTwoForm A) (j k : Fin 4) (p : Bifold A) :
    toTwoForm g hA (β + β') j k p = toTwoForm g hA β j k p + toTwoForm g hA β' j k p := by
  simp only [toTwoForm, InstantonKnot.Official.toTwoForm, ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    congrArg _ (map_add spinCLM _ _)

private theorem toTwoForm_smul (c : ℝ) (β : FrameTwoForm A) (j k : Fin 4) (p : Bifold A) :
    toTwoForm g hA (c • β) j k p = c • toTwoForm g hA β j k p := by
  simp only [toTwoForm, InstantonKnot.Official.toTwoForm, Finset.smul_sum, smul_comm c]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    congrArg _ (map_smul spinCLM c _)

theorem readValue_add (v w : FrameZeroForm A × FrameTwoForm A) :
    m.readValue (v + w) = m.readValue v + m.readValue w := by
  refine funext fun x => PiLp.ext (Fin.cases ?_ fun a => ?_)
  · rw [readValue_apply_zero, Prod.fst_add, toSection_add]
    simp [readValue_apply_zero, add_comm]
  · simp only [Pi.add_apply, PiLp.add_apply, readValue_apply_succ, Prod.snd_add, PropertyP.selfDual,
      toTwoForm_add, smul_add, Finset.sum_add_distrib, map_add]
    abel

theorem readValue_smul (c : ℝ) (v : FrameZeroForm A × FrameTwoForm A) :
    m.readValue (c • v) = c • m.readValue v := by
  refine funext fun x => PiLp.ext (Fin.cases ?_ fun a => ?_)
  · rw [readValue_apply_zero, Prod.smul_fst, toSection_smul]
    simp [readValue_apply_zero]
  · simp only [Pi.smul_apply, PiLp.smul_apply, readValue_apply_succ, Prod.smul_snd,
      PropertyP.selfDual, toTwoForm_smul, ← smul_add, smul_comm _ c, ← Finset.smul_sum, map_smul]

set_option maxSynthPendingDepth 3 in
/-- Two-forms with the same self-dual part at a point. -/
theorem readValue_succ_eq_iff {v w : FrameZeroForm A × FrameTwoForm A} (hv : P.IsTwoForm v.2)
    (hw : P.IsTwoForm w.2) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    (∀ a : Fin 3, m.readValue v (A.chart i z) a.succ = m.readValue w (A.chart i z) a.succ) ↔
      ∀ μ ν, selfDual g v.2 i z μ ν = selfDual g w.2 i z μ ν := by
  set x : Bifold A := A.chart i z
  have hR := m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)
  have h1 (a : Fin 3) :
      PropertyP.selfDual (fun j k => toTwoForm g hA (v.2 + (-1 : ℝ) • w.2) j k x) a =
        PropertyP.selfDual (fun j k => toTwoForm g hA v.2 j k x) a -
          PropertyP.selfDual (fun j k => toTwoForm g hA w.2 j k x) a := by
    simp only [PropertyP.selfDual, toTwoForm_add, toTwoForm_smul]
    module
  have h2 : (∀ μ ν, selfDual g v.2 i z μ ν = selfDual g w.2 i z μ ν) ↔
      ∀ a, PropertyP.selfDual (fun j k => toTwoForm g hA v.2 j k x) a -
        PropertyP.selfDual (fun j k => toTwoForm g hA w.2 j k x) a = 0 := by
    refine Iff.trans (forall₂_congr fun μ ν => ?_)
      ((selfDual_eq_zero_iff g ho hA (isTwoForm_add_smul hv hw (-1)) hz).trans
        (forall_congr' fun a => Eq.congr_left (h1 a)))
    rw [selfDual_add_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero]
  refine Iff.trans ⟨fun h => congrFun (PropertyP.eq_zero_of_sum_selfDualTurn hR fun a => ?_),
    fun h a => ?_⟩ h2.symm
  · have h2 := (m.turn x).symm.injective
      (((m.readValue_apply_succ v x a).symm.trans (h a)).trans (m.readValue_apply_succ w x a))
    simp only [smul_sub, Finset.sum_sub_distrib, h2, sub_self]
  · rw [readValue_apply_succ, readValue_apply_succ]
    simp only [sub_eq_zero.1 (h _)]

end Model

end BifoldEnds

end FurtherProofs.Orbifold.Official
