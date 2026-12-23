/-
Sections of the trivial bundle on the flat torus over the cylinder, as periodic functions.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index

/-!
# The product connection of the trivial bundle on the flat torus

Paths of pairs of the trivial bundle on the flat torus correspond to quadruples of triples of
periodic functions of time and place, and at the product connection, without perturbation, the
linearised operator acts on them as the operator of the cylinder.

## Main results

* `GaugeAnalysis.WebObstructed.components_spec`, `GaugeAnalysis.WebObstructed.pairOf_mem`: the
  correspondence.
* `GaugeAnalysis.WebObstructed.agree_pairOf`: the linearised operator.
-/

open Set Filter InstantonWeb
open scoped ContDiff Topology
open InstantonFloer.Admissible.TorusModel (atlas bundle self_mem_domain metric star_so3 jacobian_lift Torus)
open GaugeAnalysis.WebIndexValue
open GaugeAnalysis.TwistedTorus (coordinate emptyLift)

noncomputable section

namespace GaugeAnalysis.WebObstructed

/-- A section takes one value at each point. -/
theorem zeroForm_eq {θ : FrameZeroForm atlas} (hθ : bundle.IsZeroForm θ) {i j : atlas.Index}
    {x y : Coord 3} (hx : x ∈ atlas.domain i) (hy : y ∈ atlas.domain j)
    (h : atlas.chart i x = atlas.chart j y) : θ i x = θ j y := by
  obtain ⟨U, ψ, hU, hxU, hsub, rfl, hm, hs, hc⟩ := atlas.exists_lift i j x hx y hy h
  simpa [bundle] using
    (hθ.2.2.2 i j U ψ ⟨hU, hsub, hm, hs, hc⟩ x hxU (FlatModel.isFree_empty x)).symm

/-- A 1-form is three sections. -/
theorem isOneForm_iff {b : FrameOneForm atlas} :
    bundle.IsOneForm b ↔ ∀ μ, bundle.IsZeroForm fun i x => b i x μ := by
  refine ⟨fun h μ => ⟨fun i => h.1 i μ, fun i x hx => congrFun (h.2.1 i x hx) μ,
    fun i x => h.2.2.1 i x μ, fun i j V ψ hl r hr hf => ?_⟩,
    fun h => ⟨fun i μ => (h μ).1 i, fun i x hx => funext fun μ => (h μ).2.1 i x hx,
      fun i x μ => (h μ).2.2.1 i x, fun i j V ψ hl r hr hf μ => ?_⟩⟩
  · simpa [jacobian_lift hl hr, Matrix.one_apply, FlatModel.zero_smul_end] using
      h.2.2.2 i j V ψ hl r hr hf μ
  · simpa [jacobian_lift hl hr, Matrix.one_apply, FlatModel.zero_smul_end] using
      (h μ).2.2.2 i j V ψ hl r hr hf

variable {h : ℝ → FrameZeroForm atlas} (hh : ∀ t, bundle.IsZeroForm (h t))
include hh

/-- On each chart a path of sections is its reading in the centred charts. -/
theorem apply_eq (t : ℝ) {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    h t i x = unfoldPath h (t, x) :=
  zeroForm_eq (hh t) hx (self_mem_domain x) rfl

/-- A path of sections is the field of its components. -/
theorem fieldOf_component : fieldOf (component h) = h := by
  funext t i x
  by_cases hx : x ∈ atlas.domain i
  · rw [fieldOf, if_pos hx, apply_eq hh t hx]
    have e : ofPlain (toPlain (t, x)) = (t, x) := by simp [ofPlain, toPlain]
    simp only [valueAt, component, e]
    exact ofEntries_coordinate ((hh t).2.2.1 x x)
  · rw [fieldOf, if_neg hx, (hh t).2.1 i x hx]

/-- The reading is periodic. -/
theorem unfoldPath_periodic (t : ℝ) {x y : Coord 3}
    (e : Manifold.FlatTorus.proj x = Manifold.FlatTorus.proj y) :
    unfoldPath h (t, x) = unfoldPath h (t, y) :=
  zeroForm_eq (hh t) (self_mem_domain x) (self_mem_domain y) e

/-- The components are periodic. -/
theorem isSlicePeriodic_component (l : Fin 3) : IsSlicePeriodic (component h l) := fun t x n => by
  refine congrArg (coordinate l) (unfoldPath_periodic hh t ?_)
  exact (Manifold.FlatTorus.proj_eq_proj_iff.2 fun k => ⟨-n k, by simp⟩)

/-- Smooth paths that are exponentially small on each chart have decaying components. -/
theorem isDecaying_component {δ : ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => h p.1 i p.2) (univ ×ˢ atlas.domain i))
    (hb : ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∀ k : ℕ, ∃ c : ℝ,
      ∀ (t : ℝ), ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => h p.1 i p.2) (t, x)‖ ≤
          c * Real.exp (-δ * |t|))
    (l : Fin 3) : IsDecaying δ (component h l) := by
  have hev : ∀ (c : Coord 3) (t : ℝ), ∀ x ∈ atlas.domain c,
      unfoldPath h =ᶠ[𝓝 (t, x)] fun p => h p.1 c p.2 := fun c t x hx => by
    filter_upwards [(isOpen_univ.prod (atlas.isOpen_domain c)).mem_nhds ⟨mem_univ t, hx⟩] with p hp
    exact (apply_eq hh p.1 hp.2).symm
  have hsm : ContDiff ℝ ∞ (unfoldPath h) := contDiff_iff_contDiffAt.2 fun p =>
    ((hs p.2).contDiffAt ((isOpen_univ.prod (atlas.isOpen_domain p.2)).mem_nhds
      ⟨mem_univ _, self_mem_domain p.2⟩)).congr_of_eventuallyEq
        (hev p.2 p.1 p.2 (self_mem_domain p.2))
  have hd : IsDecaying δ (unfoldPath h) := by
    refine ⟨hsm, fun k => ?_⟩
    let K : Set (Coord 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Icc 0 1
    have hK : IsCompact K := isCompact_Icc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun c : Coord 3 => Metric.ball c (1 / 4))
      (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by norm_num)⟩
    choose c hc using fun a : Coord 3 => hb a (Metric.closedBall a (1 / 4))
      (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by norm_num)) k
    refine ⟨∑ a ∈ T, |c a|, fun p => ?_⟩
    set y : Coord 3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => Int.fract (p.2 i)
    have hy : Manifold.FlatTorus.proj y = Manifold.FlatTorus.proj p.2 :=
      Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ⟨⌊p.2 i⌋, Int.self_sub_fract (p.2 i)⟩
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hT (show y ∈ K from
      ⟨_, ⟨fun i => Int.fract_nonneg (p.2 i), fun i => (Int.fract_lt_one (p.2 i)).le⟩, rfl⟩))
    have e : unfoldPath h = fun q => unfoldPath h (q + ((0 : ℝ), p.2 - y)) := by
      funext q
      refine (unfoldPath_periodic hh q.1 (y := q.2 + (p.2 - y))
        (Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_)).trans
        (congrArg (unfoldPath h) (Prod.ext (add_zero q.1).symm rfl))
      obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hy i
      exact ⟨n, by simpa using hn⟩
    have key : iteratedFDeriv ℝ k (unfoldPath h) p = iteratedFDeriv ℝ k (unfoldPath h) (p.1, y) := by
      conv_rhs => rw [e]
      rw [iteratedFDeriv_comp_add_right]
      simp
    rw [key, ((hev a p.1 y (Metric.ball_subset_ball (by norm_num) hya)).iteratedFDeriv
      (𝕜 := ℝ) k).eq_of_nhds]
    refine (hc a p.1 y (Metric.ball_subset_closedBall hya)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Real.exp_pos _).le)
    exact Finset.single_le_sum (fun b _ => abs_nonneg (c b)) ha
  have := (hd.clm_comp (coordinate l)).comp_linear ofPlain (r := 1) fun p => by simp [ofPlain]
  simp only [abs_one, mul_one] at this
  exact this

omit hh

/-- Periodic triples give sections. -/
theorem isZeroForm_fieldOf {f : Fin 3 → WebIndexValue.SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    (hp : ∀ l, IsSlicePeriodic (f l)) (t : ℝ) : bundle.IsZeroForm (fieldOf f t) := by
  refine ⟨fun i => ?_, fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · refine (ContDiff.contDiffOn ?_).congr fun x hx => if_pos hx
    exact ofEntries.contDiff.comp (contDiff_pi.2 fun l =>
      (hf l).comp (toPlain.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  · dsimp [fieldOf, valueAt]
    split_ifs
    · rw [ofEntries_apply, star_so3]
    · rw [FlatModel.star_zero_end, neg_zero]
  · choose n hn using Manifold.FlatTorus.proj_eq_proj_iff.1 (hl.2.2.2.2 r hr).symm
    have e : toPlain (t, ψ r) = (t, (toPlain (t, r)).2 + fun i => (n i : ℝ)) :=
      Prod.ext rfl (funext fun k => by
        have := hn k
        simp [toPlain]
        linarith)
    have e' : (fun l => f l (toPlain (t, ψ r))) = fun l => f l (toPlain (t, r)) :=
      funext fun l => by rw [e]; exact hp l t _ n
    simp [fieldOf, valueAt, bundle, hl.2.1 hr, hl.2.2.1 hr, e']

/-- Decaying periodic quadruples of triples give decaying paths of sections. -/
theorem pairOf_mem {δ : ℝ} (hδ : 0 < δ) {F : Quadruples}
    (hF : ∀ k l, IsDecaying δ (F k l) ∧ IsSlicePeriodic (F k l)) :
    pairOf F ∈ cylinderSections bundle := by
  have hz : ∀ k t, bundle.IsZeroForm (fieldOf (F k) t) := fun k =>
    WebObstructed.isZeroForm_fieldOf (fun l => (hF k l).1.contDiff) fun l => (hF k l).2
  have hn := fun k => norm_iteratedFDeriv_fieldOf_le fun l => (hF k l).1
  refine ⟨fun t => ⟨hz 0 t, isOneForm_iff.2 fun μ => hz μ.succ t⟩,
    fun i => ⟨(hn 0).1 i, fun μ => (hn μ.succ).1 i⟩, δ, hδ, fun i C _ hCi k => ?_⟩
  choose c hc using fun j => (hn j).2 k
  refine ⟨∑ j, |c j|, fun t _ x hx => ?_⟩
  have hle : ∀ j, c j * Real.exp (-δ * |t|) ≤ (∑ j, |c j|) * Real.exp (-δ * |t|) := fun j =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ j))) (Real.exp_pos _).le
  exact ⟨(hc 0 i t x (hCi hx)).trans (hle 0),
    fun μ => (hc μ.succ i t x (hCi hx)).trans (hle μ.succ)⟩

/-- A decaying path of pairs is that of decaying periodic components, at some rate at most one
half. -/
theorem components_spec {u : ℝ → FramePair atlas} (hu : u ∈ cylinderSections bundle) :
    pairOf (fun k => component (slot u k)) = u ∧ ∃ δ > 0, δ ≤ 1 / 2 ∧
      ∀ k l, IsDecaying δ (component (slot u k) l) ∧ IsSlicePeriodic (component (slot u k) l) := by
  obtain ⟨hu₁, hu₂, δ, hδ, hb⟩ := hu
  have hz : ∀ k t, bundle.IsZeroForm (slot u k t) := fun k t => by
    refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hu₁ t).1, isOneForm_iff.1 (hu₁ t).2 μ]
  refine ⟨funext fun t => Prod.ext (congrFun (fieldOf_component (hz 0)) t)
      (funext fun i => funext fun x => funext fun μ =>
        congrFun (congrFun (congrFun (fieldOf_component (hz μ.succ)) t) i) x),
    min δ (1 / 2), lt_min hδ one_half_pos, min_le_right _ _,
    fun k l => ⟨(isDecaying_component (hz k) (fun i => ?_) (fun i C hC hCi j => ?_) l).mono
      (min_le_left _ _), isSlicePeriodic_component (hz k) l⟩⟩
  · refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hu₂ i).1, (hu₂ i).2 μ]
  · obtain ⟨c, hc⟩ := hb i C hC hCi j
    refine ⟨c, fun t x hx => ?_⟩
    refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hc t (mem_univ t) x hx).1, (hc t (mem_univ t) x hx).2 μ]

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- At the product connection, without perturbation, the linearised operator acts on components as
the operator of the cylinder. -/
theorem agree_pairOf {F : Quadruples} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    AgreeOnCharts
      (linearizedOperator metric ([] : Perturbation atlas U w) L (fun _ => 0) (pairOf F))
      (pairOf (opOf F)) := by
  have e : linearizedOperator metric ([] : Perturbation atlas U w) L (fun _ => 0) (pairOf F) =
      linearizedOperator metric ([] : Perturbation atlas (∅ : Set Torus) (∅ : Set Torus)) emptyLift
        (fun _ => 0) (pairOf F) := by
    funext t
    simp [linearizedOperator, extendedHessian, GaugeAnalysis.gradientDeriv_nil_eq]
  rw [e]
  exact linearizedOperator_pairOf emptyLift hF

end GaugeAnalysis.WebObstructed

end
