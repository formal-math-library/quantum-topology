/-
The sections of the twisted bundle on the flat three-torus as twisted functions on the cylinder.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.TwistedTorus
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderOperator
import Canon.Lemmas.InstantonFloer.Admissible.TorusKernel

/-!
# Paths of sections of the twisted bundle

In each component of `so(3)` the sections of `GaugeAnalysis.TwistedTorus.bundle` change sign along
some period.  Paths of sections over the cylinder correspond to functions of `(t, x)` twisted by
these signs, and exponential smallness on the compact sets of the charts becomes decay with all
derivatives.

## Main definitions

* `GaugeAnalysis.WebIndexValue.latticePoint`, `GaugeAnalysis.WebIndexValue.periodSign`.
* `GaugeAnalysis.WebIndexValue.fieldOf`, `GaugeAnalysis.WebIndexValue.component`.
* `GaugeAnalysis.WebIndexValue.pairOf`, `GaugeAnalysis.WebIndexValue.slot`: all four fields of a path of pairs.

## Main results

* `GaugeAnalysis.WebIndexValue.component_translate`, `GaugeAnalysis.WebIndexValue.fieldOf_component`,
  `GaugeAnalysis.WebIndexValue.isZeroForm_fieldOf`, `GaugeAnalysis.WebIndexValue.isDecaying_component`.
-/

open Set Filter
open scoped ContDiff Topology
open InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.TwistedTorus (bundle twist signs diag parity parity_intCast parity_sq int_sub
  coordinate isUnfolded_zeroForm)
open InstantonFloer.Admissible.TorusModel (so3 entry_so3 eq_so3_of_star so3_eq_sum star_so3
  atlas self_mem_domain)

noncomputable section

namespace GaugeAnalysis.WebIndexValue

/-! ### The signs -/

/-- An integer vector as a point. -/
def latticePoint (n : Fin 3 → ℤ) : Coord 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => (n i : ℝ)

/-- Its coordinates. -/
theorem latticePoint_apply (n : Fin 3 → ℤ) (k : Fin 3) : latticePoint n k = n k := rfl

/-- The signs of the component `l` along the periods. -/
def periodSign (l : Fin 3) : SignTwist where
  sign n := signs (latticePoint n) l
  sign_double n := by
    fin_cases l <;> simp [signs, latticePoint_apply, -Int.cast_add, parity_intCast,
      (Even.add_self (n 0)).neg_one_zpow, (Even.add_self (n 1)).neg_one_zpow]
  exists_neg := by
    have h0 := parity_intCast 0
    have h1 := parity_intCast 1
    norm_num at h0 h1
    fin_cases l
    exacts [⟨Pi.single 1 1, by simp [signs, latticePoint_apply, h1]⟩,
      ⟨Pi.single 0 1, by simp [signs, latticePoint_apply, h1]⟩,
      ⟨Pi.single 1 1, by simp [signs, latticePoint_apply, h0, h1]⟩]

/-- The change of frames acts on the components by the signs. -/
theorem so3_mul_twist (v : Coord 3) (a b c : ℝ) :
    so3 (signs v 0 * a) (signs v 1 * b) (signs v 2 * c) * twist v = twist v * so3 a b c := by
  have h0 := parity_sq (v 0)
  have h1 := parity_sq (v 1)
  simp only [so3, twist, diag, ofMatrix, ← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signs] <;> grind

/-- The changes of frames are orthogonal. -/
theorem mul_star_twist (v : Coord 3) : twist v * star (twist v) = 1 := by
  have h0 := parity_sq (v 0)
  have h1 := parity_sq (v 1)
  rw [twist, diag, ofMatrix, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)), ← Matrix.diagonal_one]
  congr 2
  funext k
  fin_cases k <;> simp [signs] <;> grind

/-! ### Fields and their components -/

/-- The element of `so(3)` of a triple, linearly. -/
def ofEntries : (Fin 3 → ℝ) →L[ℝ] End3 :=
  (ContinuousLinearMap.proj 0).smulRight (so3 1 0 0) +
    (ContinuousLinearMap.proj 1).smulRight (so3 0 1 0) +
    (ContinuousLinearMap.proj 2).smulRight (so3 0 0 1)

/-- It is that element. -/
theorem ofEntries_apply (a : Fin 3 → ℝ) : ofEntries a = so3 (a 0) (a 1) (a 2) := by
  simp [ofEntries, so3_eq_sum (a 0)]

/-- The coordinates recover a triple. -/
theorem coordinate_ofEntries (a : Fin 3 → ℝ) (l : Fin 3) : coordinate l (ofEntries a) = a l := by
  obtain ⟨h0, h1, h2⟩ := entry_so3 (a 0) (a 1) (a 2)
  fin_cases l <;> simp [coordinate, ofEntries_apply, h0, h1, h2]

/-- A skew endomorphism is that of its coordinates. -/
theorem ofEntries_coordinate {A : End3} (h : star A = -A) :
    (ofEntries fun l => coordinate l A) = A := by
  rw [ofEntries_apply]
  exact (eq_so3_of_star h).symm

/-- A point of the chart model as a triple, with the time. -/
def toPlain : ℝ × Coord 3 →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).prod
    ((EuclideanSpace.equiv (Fin 3) ℝ : Coord 3 →L[ℝ] Fin 3 → ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Coord 3)))

/-- A triple as a point of the chart model, with the time. -/
def ofPlain : SpaceTime →L[ℝ] ℝ × Coord 3 :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
    (((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Coord 3).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))

/-- The value of a triple of functions at a point. -/
def valueAt (f : Fin 3 → SpaceTime → ℝ) (p : ℝ × Coord 3) : End3 :=
  ofEntries fun l => f l (toPlain p)

open Classical in
/-- The path of sections with the components `f`. -/
def fieldOf (f : Fin 3 → SpaceTime → ℝ) : ℝ → FrameZeroForm atlas :=
  fun t i x => if x ∈ atlas.domain i then valueAt f (t, x) else 0

/-- A path of sections, read in the chart centred at each point. -/
def unfoldPath (h : ℝ → FrameZeroForm atlas) (p : ℝ × Coord 3) : End3 := h p.1 p.2 p.2

/-- Its three components. -/
def component (h : ℝ → FrameZeroForm atlas) (l : Fin 3) (p : SpaceTime) : ℝ :=
  coordinate l (unfoldPath h (ofPlain p))

variable {h : ℝ → FrameZeroForm atlas}

/-- A section is read the same in the chart centred at the point. -/
theorem apply_eq_unfoldPath (hh : ∀ t, bundle.IsZeroForm (h t)) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) (t : ℝ) : h t i x = unfoldPath h (t, x) :=
  (isUnfolded_zeroForm (hh t)).eq_unfold hx

/-- The components of sections are twisted by the signs. -/
theorem component_translate (hh : ∀ t, bundle.IsZeroForm (h t)) (l : Fin 3) (t : ℝ)
    (x : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    component h l (t, x + fun i => (n i : ℝ)) = (periodSign l).sign n * component h l (t, x) := by
  set z : Coord 3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm x
  have hl : atlas.IsLift z (z + latticePoint n : Coord 3) (Metric.ball z (1 / 2))
      fun w => w + latticePoint n :=
    ⟨Metric.isOpen_ball, subset_rfl, fun w hw => by
      show w + _ ∈ Metric.ball (z + _) (1 / 2)
      simpa using hw,
      by fun_prop, fun w _ => Manifold.FlatTorus.proj_eq_proj_iff.2 fun k =>
        ⟨-n k, by simp [latticePoint_apply]⟩⟩
  have h1 := (isUnfolded_zeroForm (hh t)).carried z (z + latticePoint n : Coord 3) _ _ hl z
    (self_mem_domain z)
  rw [add_sub_cancel_left] at h1
  set a : Fin 3 → ℝ := fun k => coordinate k (h t z z)
  have ha : h t z z = so3 (a 0) (a 1) (a 2) :=
    (ofEntries_coordinate ((hh t).2.2.1 z z)).symm.trans (ofEntries_apply _)
  have h2 : h t (z + latticePoint n : Coord 3) (z + latticePoint n) =
      ofEntries fun k => (periodSign k).sign n * a k := by
    rw [ofEntries_apply]
    have h3 := h1.trans (by rw [ha, ← so3_mul_twist (latticePoint n)])
    have h4 := congrArg (fun A => A * star (twist (latticePoint n))) h3
    simpa only [mul_assoc, mul_star_twist, mul_one, periodSign] using h4
  show coordinate l (h t _ _) = _ * coordinate l (h t z z)
  rw [show (ofPlain (t, x + fun i => (n i : ℝ))).2 = z + latticePoint n by
    simp [ofPlain, z, latticePoint]]
  rw [h2, coordinate_ofEntries]

/-- Triples twisted by the signs give sections. -/
theorem isZeroForm_fieldOf {f : Fin 3 → SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    (ht : ∀ l t x (n : Fin 3 → ℤ), f l (t, x + fun i => (n i : ℝ)) =
      (periodSign l).sign n * f l (t, x)) (t : ℝ) :
    bundle.IsZeroForm (fieldOf f t) := by
  refine ⟨fun i => ?_, fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · refine (ContDiff.contDiffOn ?_).congr fun x hx => if_pos hx
    exact ofEntries.contDiff.comp (contDiff_pi.2 fun l =>
      (hf l).comp (toPlain.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  · dsimp [fieldOf, valueAt]
    split_ifs
    · rw [ofEntries_apply, star_so3]
    · rw [star_zero_end, neg_zero]
  · choose n hn using int_sub (i := i) (j := j) (hl.2.2.2.2 r hr).symm
    have hk : ψ r - r = latticePoint n := coord_ext fun k => by rw [hn k, latticePoint_apply]
    simp only [fieldOf, if_pos (hl.2.1 hr), if_pos (hl.2.2.1 hr), bundle, hk, valueAt]
    have e : toPlain (t, ψ r) = (t, (toPlain (t, r)).2 + fun i => (n i : ℝ)) :=
      Prod.ext rfl (funext fun k => by
        have := hn k
        simp only [PiLp.sub_apply, sub_eq_iff_eq_add] at this
        simp [toPlain, this, add_comm])
    rw [ofEntries_apply, ofEntries_apply, e, ht 0, ht 1, ht 2]
    exact so3_mul_twist _ _ _ _

/-- A path of sections is the field of its components. -/
theorem fieldOf_component (hh : ∀ t, bundle.IsZeroForm (h t)) :
    fieldOf (component h) = h := by
  funext t i x
  by_cases hx : x ∈ atlas.domain i
  · rw [fieldOf, if_pos hx, apply_eq_unfoldPath hh hx]
    have e : ofPlain (toPlain (t, x)) = (t, x) := by simp [ofPlain, toPlain]
    simp only [valueAt, component, e]
    exact ofEntries_coordinate ((hh t).2.2.1 x x)
  · rw [fieldOf, if_neg hx, (hh t).2.1 i x hx]

/-- The components of smooth paths read alike in all charts are smooth. -/
theorem contDiff_component {h : ℝ → FrameZeroForm atlas}
    (he : ∀ i, ∀ x ∈ atlas.domain i, ∀ t, h t i x = unfoldPath h (t, x))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => h p.1 i p.2) (univ ×ˢ atlas.domain i))
    (l : Fin 3) : ContDiff ℝ ∞ (component h l) := by
  have hu : ContDiff ℝ ∞ (unfoldPath h) := contDiff_iff_contDiffAt.2 fun p => ?_
  · exact (coordinate l).contDiff.comp (hu.comp ofPlain.contDiff)
  refine ((hs p.2).contDiffAt ((isOpen_univ.prod (atlas.isOpen_domain p.2)).mem_nhds
    ⟨mem_univ _, self_mem_domain p.2⟩)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod (atlas.isOpen_domain p.2)).mem_nhds
    ⟨mem_univ p.1, self_mem_domain p.2⟩] with q hq
  exact (he p.2 q.2 hq.2 q.1).symm

/-- Bounds on the charts at the times in `S` give bounds of the components there. -/
theorem exists_bound_component {h : ℝ → FrameZeroForm atlas}
    (he : ∀ i, ∀ x ∈ atlas.domain i, ∀ t, h t i x = unfoldPath h (t, x))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => h p.1 i p.2) (univ ×ˢ atlas.domain i))
    {l : Fin 3} {ε : (Fin 3 → ℤ) → ℝ} (hε : ∀ n, ‖ε n‖ = 1)
    (htr : ∀ t x (n : Fin 3 → ℤ),
      component h l (t, x + fun i => (n i : ℝ)) = ε n * component h l (t, x))
    {k : ℕ} {S : Set ℝ} {β : ℝ → ℝ} (hβ : ∀ t, 0 ≤ β t)
    (hb : ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∃ c : ℝ,
      ∀ t ∈ S, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => h p.1 i p.2) (t, x)‖ ≤ c * β t) :
    ∃ C, ∀ p : SpaceTime, p.1 ∈ S → ‖iteratedFDeriv ℝ k (component h l) p‖ ≤ C * β p.1 := by
  have hev : ∀ (c : Coord 3) (t : ℝ), ∀ x ∈ atlas.domain c,
      unfoldPath h =ᶠ[𝓝 (t, x)] fun p => h p.1 c p.2 := fun c t x hx => by
    filter_upwards [(isOpen_univ.prod (atlas.isOpen_domain c)).mem_nhds ⟨mem_univ t, hx⟩] with p hp
    exact (he c p.2 hp.2 p.1).symm
  have hsm : ContDiff ℝ ∞ (unfoldPath h) := contDiff_iff_contDiffAt.2 fun p =>
    (((hs p.2).contDiffAt ((isOpen_univ.prod (atlas.isOpen_domain p.2)).mem_nhds
      ⟨mem_univ _, self_mem_domain p.2⟩)).congr_of_eventuallyEq
        (hev p.2 p.1 p.2 (self_mem_domain p.2)))
  have hsc : ContDiff ℝ ∞ (component h l) := contDiff_component he hs l
  let K : Set (Coord 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun c : Coord 3 => Metric.ball c (1 / 4))
    (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (by norm_num)⟩
  choose c hc using fun a : Coord 3 => hb a (Metric.closedBall a (1 / 4))
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by norm_num))
  refine ⟨‖coordinate l‖ * (∑ a ∈ T, |c a|) * ‖ofPlain‖ ^ k, ?_⟩
  rintro ⟨t, x⟩ ht
  let n : Fin 3 → ℤ := fun i => ⌊x i⌋
  let y : Fin 3 → ℝ := fun i => x i - n i
  have hy : (EuclideanSpace.equiv (Fin 3) ℝ).symm y ∈ K :=
    ⟨y, ⟨fun i => Int.fract_nonneg (x i), fun i => (Int.fract_lt_one (x i)).le⟩, rfl⟩
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hT hy)
  have key : ‖iteratedFDeriv ℝ k (component h l) (t, x)‖ =
      ‖iteratedFDeriv ℝ k (component h l) (t, y)‖ := by
    have e : (fun p : SpaceTime => component h l (p + (0, fun i => (n i : ℝ)))) =
        ε n • component h l := funext fun ⟨s, w⟩ => by
      simpa using htr s w n
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := component h l) k
      ((0 : ℝ), fun i => (n i : ℝ)) (t, y)
    rw [e, iteratedFDeriv_const_smul_apply (hsc.contDiffAt.of_le (by exact_mod_cast le_top))] at h1
    rw [show (t, x) = (t, y) + ((0 : ℝ), fun i => (n i : ℝ)) by simp [y]; funext i; simp,
      ← h1, norm_smul, hε, one_mul]
  rw [key]
  have e1 : component h l = fun p => coordinate l ((unfoldPath h ∘ ofPlain) p) := rfl
  have hya' : (EuclideanSpace.equiv (Fin 3) ℝ).symm y ∈ atlas.domain a :=
    Metric.ball_subset_ball (by norm_num) hya
  rw [e1]
  refine ((coordinate l).norm_iteratedFDeriv_comp_left (hsm.comp ofPlain.contDiff).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [ofPlain.iteratedFDeriv_comp_right hsm _ (by exact_mod_cast le_top), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show ofPlain (t, y) = (t, (EuclideanSpace.equiv (Fin 3) ℝ).symm y) from rfl,
    ((hev a t _ hya').iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, ← mul_assoc, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  refine (hc a t ht _ (Metric.ball_subset_closedBall hya)).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hβ _))
  exact Finset.single_le_sum (fun b _ => abs_nonneg (c b)) ha

/-- Smooth paths that are exponentially small on each chart have decaying components. -/
theorem isDecaying_component {δ : ℝ} (hh : ∀ t, bundle.IsZeroForm (h t))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => h p.1 i p.2) (univ ×ˢ atlas.domain i))
    (hb : ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∀ k : ℕ, ∃ c : ℝ,
      ∀ (t : ℝ), ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => h p.1 i p.2) (t, x)‖ ≤
          c * Real.exp (-δ * |t|))
    (l : Fin 3) : IsDecaying δ (component h l) := by
  have he := fun i x hx t => apply_eq_unfoldPath hh (i := i) (x := x) hx t
  refine ⟨contDiff_component he hs l, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_component he hs (l := l) (ε := (periodSign l).sign) (k := k)
    (S := univ) (β := fun t => Real.exp (-δ * |t|))
    (fun n => by fin_cases l <;> simp [periodSign, signs, parity, norm_zpow])
    (fun t x n => component_translate hh l t x n) (fun t => (Real.exp_pos _).le)
    fun i C hC hCi => (hb i C hC hCi k).imp fun c hc t _ => hc t
  exact ⟨C, fun p => hC p (mem_univ _)⟩

/-- Smooth components give smooth paths. -/
theorem contDiffOn_fieldOf {f : Fin 3 → SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    (i : atlas.Index) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => fieldOf f p.1 i p.2) (univ ×ˢ atlas.domain i) :=
  (ofEntries.contDiff.comp (contDiff_pi.2 fun l => (hf l).comp toPlain.contDiff)).contDiffOn.congr
    fun _ hp => if_pos hp.2

/-- Bounds of the components at the times in `S` give bounds of the path there. -/
theorem exists_bound_fieldOf {f : Fin 3 → SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l)) {k : ℕ}
    {S : Set ℝ} {β : ℝ → ℝ} (hβ : ∀ t, 0 ≤ β t)
    (hb : ∀ l, ∃ C, ∀ p : SpaceTime, p.1 ∈ S → ‖iteratedFDeriv ℝ k (f l) p‖ ≤ C * β p.1) :
    ∃ c : ℝ, ∀ i, ∀ t ∈ S, ∀ x ∈ atlas.domain i,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => fieldOf f p.1 i p.2) (t, x)‖ ≤ c * β t := by
  let L : Fin 3 → ℝ →L[ℝ] End3 := fun l => ofEntries.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) l)
  choose C hC using hb
  refine ⟨∑ l, ‖L l‖ * (|C l| * ‖toPlain‖ ^ k), fun i t ht x hx => ?_⟩
  have hs : ∀ l, ContDiff ℝ ∞ fun p => L l (f l (toPlain p)) := fun l =>
    (L l).contDiff.comp ((hf l).comp toPlain.contDiff)
  have e : (fun p : ℝ × Coord 3 => fieldOf f p.1 i p.2) =ᶠ[𝓝 (t, x)]
      fun p => ∑ l, L l (f l (toPlain p)) := by
    filter_upwards [(isOpen_univ.prod (atlas.isOpen_domain i)).mem_nhds ⟨mem_univ t, hx⟩] with p hp
    rw [fieldOf, if_pos hp.2]
    simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply, ← map_sum, valueAt]
    refine congrArg ofEntries (funext fun l => ?_)
    simp [Finset.sum_apply]
  rw [(e.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun l _ => (hs l).contDiffAt.of_le (by exact_mod_cast le_top),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  refine ((L l).norm_iteratedFDeriv_comp_left ((hf l).comp toPlain.contDiff).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [toPlain.iteratedFDeriv_comp_right (hf l) _ (by exact_mod_cast le_top), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((hC l (toPlain (t, x)) ht).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hβ t))) (pow_nonneg (norm_nonneg _) _)

/-- Decaying components give small paths. -/
theorem norm_iteratedFDeriv_fieldOf_le {δ : ℝ} {f : Fin 3 → SpaceTime → ℝ}
    (hf : ∀ l, IsDecaying δ (f l)) :
    (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => fieldOf f p.1 i p.2)
      (univ ×ˢ atlas.domain i)) ∧
    ∀ k : ℕ, ∃ c : ℝ, ∀ i, ∀ (t : ℝ), ∀ x ∈ atlas.domain i,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => fieldOf f p.1 i p.2) (t, x)‖ ≤
        c * Real.exp (-δ * |t|) := by
  refine ⟨contDiffOn_fieldOf fun l => (hf l).1, fun k => ?_⟩
  obtain ⟨c, hc⟩ := exists_bound_fieldOf (fun l => (hf l).1) (k := k) (S := univ)
    (fun t => (Real.exp_pos (-δ * |t|)).le) fun l => ((hf l).2 k).imp fun C hC p _ => hC p
  exact ⟨c, fun i t => hc i t (mem_univ t)⟩

/-! ### Quadruples of triples of functions -/

/-- Quadruples of triples of functions. -/
abbrev Quadruples : Type := Fin 4 → Fin 3 → SpaceTime → ℝ

/-- The path of pairs with the components `F`. -/
def pairOf (F : Quadruples) : ℝ → FramePair atlas :=
  fun t => (fieldOf (F 0) t, fun i x μ => fieldOf (F μ.succ) t i x)

/-- The four fields of a path of pairs. -/
def slot (u : ℝ → FramePair atlas) : Fin 4 → ℝ → FrameZeroForm atlas :=
  Fin.cons (fun t => (u t).1) fun μ t i x => (u t).2 i x μ

/-- The operator, componentwise. -/
def opOf (F : Quadruples) : Quadruples := fun k l => cylinderOp (fun j => F j l) k

/-- The components of a field are recovered. -/
theorem component_fieldOf (f : Fin 3 → SpaceTime → ℝ) (l : Fin 3) :
    component (fieldOf f) l = f l := by
  funext p
  simp only [component, unfoldPath, fieldOf]
  rw [if_pos (self_mem_domain _), valueAt, coordinate_ofEntries]
  simp [toPlain, ofPlain]
  rfl

/-- Agreeing paths given by components have the same components. -/
theorem eq_of_agreeOnCharts {F G : Quadruples} (h : AgreeOnCharts (pairOf F) (pairOf G)) :
    F = G := by
  funext k l p
  rw [← component_fieldOf (F k), ← component_fieldOf (G k)]
  refine congrArg (coordinate l) ?_
  have e := h (ofPlain p).1 (ofPlain p).2 (ofPlain p).2 (self_mem_domain _)
  refine Fin.cases ?_ (fun μ => ?_) k
  exacts [e.1, congrFun e.2 μ]

/-- The derivative along space of a path with smooth components. -/
theorem pderiv_fieldOf {f : Fin 3 → SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l)) {t : ℝ}
    {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    pderiv μ (fun y => fieldOf f t i y) x =
      ofEntries fun l => spaceDiff μ (f l) (toPlain (t, x)) := by
  have hd : HasFDerivAt (valueAt f) (ofEntries.comp (ContinuousLinearMap.pi fun l =>
      (fderiv ℝ (f l) (toPlain (t, x))).comp toPlain)) (t, x) :=
    ofEntries.hasFDerivAt.comp _ (hasFDerivAt_pi.2 fun l =>
      (((hf l).differentiable (by simp)) (toPlain (t, x))).hasFDerivAt.comp _ toPlain.hasFDerivAt)
  have hx' : (fun y => fieldOf f t i y) =ᶠ[𝓝 x] fun y => valueAt f (t, y) := by
    filter_upwards [(atlas.isOpen_domain i).mem_nhds hx] with y hy
    exact if_pos hy
  rw [pderiv, hx'.fderiv_eq, show (fun y => valueAt f (t, y)) = valueAt f ∘ fun y => (t, y) from rfl,
    (hd.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  refine congrArg ofEntries (funext fun l => ?_)
  simp [toPlain, spaceDiff, dirDeriv, WebIndexValue.axis]
  rfl

/-- The derivative in time of a path with smooth components. -/
theorem deriv_fieldOf {f : Fin 3 → SpaceTime → ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l)) {t : ℝ}
    {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    deriv (fun s => fieldOf f s i x) t = ofEntries fun l => timeDiff (f l) (toPlain (t, x)) := by
  have hd : HasFDerivAt (valueAt f) (ofEntries.comp (ContinuousLinearMap.pi fun l =>
      (fderiv ℝ (f l) (toPlain (t, x))).comp toPlain)) (t, x) :=
    ofEntries.hasFDerivAt.comp _ (hasFDerivAt_pi.2 fun l =>
      (((hf l).differentiable (by simp)) (toPlain (t, x))).hasFDerivAt.comp _ toPlain.hasFDerivAt)
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Coord 3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rw [show (fun s => fieldOf f s i x) = valueAt f ∘ fun s => (s, x) from
    funext fun s => if_pos hx, (hd.comp_hasDerivAt t h2).deriv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  refine congrArg ofEntries (funext fun l => ?_)
  simp [toPlain, timeDiff, dirDeriv, WebIndexValue.axis]

end GaugeAnalysis.WebIndexValue

end
