/-
The components of a curve in the half-plane between two levels.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarArcs
import Canon.Lemmas.Topology.CircleReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Separation.Connected

/-!
# A picture consists of arcs

A picture without compact components is a finite disjoint union of arcs with two ends each.  The
half-plane between the levels `0` and `1` is folded from the plane, along the real axis.  The part
of the picture between the levels unfolds to a closed curve, symmetric about the axis.  Each of its
circles meets the axis, so it is symmetric, and it meets the axis in exactly two points.

## Main result

* `FurtherNotions.AnnularCobordism.Picture.exists_arcs`: the arcs of a picture.
-/

open Set Function Filter Topology Metric Manifold
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.AnnularCobordism

open PlaneCurve (IsCurveAt)

/-- A connected set covered by finitely many disjoint closed sets lies in one of them. -/
theorem subset_of_mem_of_subset_sUnion {X : Type*} [TopologicalSpace X] {𝒞 : Set (Set X)}
    (hf : 𝒞.Finite) (hc : ∀ C ∈ 𝒞, IsClosed C) (hd : 𝒞.PairwiseDisjoint id) {S C : Set X}
    (hS : IsPreconnected S) (hSC : S ⊆ ⋃₀ 𝒞) (hC : C ∈ 𝒞) {x : X} (hxS : x ∈ S) (hxC : x ∈ C) :
    S ⊆ C := by
  have hrest : IsClosed (⋃₀ (𝒞 \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (hf.subset sdiff_subset).isClosed_biUnion fun D hD => hc D hD.1
  have hdis : Disjoint C (⋃₀ (𝒞 \ {C})) := by
    rw [disjoint_sUnion_right]
    exact fun D hD => hd hC hD.1 fun e => hD.2 e.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hc C hC) hrest ?_
    (by rw [hdis.inter_eq, inter_empty])).resolve_right fun h1 => hdis.le_bot ⟨hxC, h1 hxS⟩
  intro w hw
  obtain ⟨D, hD, hwD⟩ := hSC hw
  by_cases e : D = C
  · exact Or.inl (e ▸ hwD)
  · exact Or.inr ⟨D, ⟨hD, e⟩, hwD⟩

/-! ### Folding the plane -/

/-- The plane folded along the real axis: the distance from the origin, and the angle from the
positive half-axis as a height between `0` and `1`. -/
def fold (w : ℂ) : ℂ := ⟨‖w‖, Real.arccos (w.re / ‖w‖) / Real.pi⟩

/-- The upper half of the plane, unfolded. -/
def unfold (p : ℂ) : ℂ := p.re * Complex.exp ((Real.pi * p.im : ℝ) * Complex.I)

/-- Unfolding is a smooth map of the plane. -/
theorem contDiff_unfold : ContDiff ℝ ∞ unfold := by
  have h : ContDiff ℝ ∞ fun p : ℂ => ((Real.pi * p.im : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul h.cexp

/-- The real part of an unfolded point. -/
theorem unfold_re (p : ℂ) : (unfold p).re = p.re * Real.cos (Real.pi * p.im) := by
  rw [unfold, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of an unfolded point. -/
theorem unfold_im (p : ℂ) : (unfold p).im = p.re * Real.sin (Real.pi * p.im) := by
  rw [unfold, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- An unfolded point of positive radius has this radius as its distance from the origin. -/
theorem norm_unfold {p : ℂ} (hp : 0 < p.re) : ‖unfold p‖ = p.re := by
  rw [unfold, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hp.le]

/-- Folding undoes unfolding on the half-plane between the levels `0` and `1`. -/
theorem fold_unfold {p : ℂ} (hp : 0 < p.re) (h0 : 0 ≤ p.im) (h1 : p.im ≤ 1) :
    fold (unfold p) = p := by
  apply Complex.ext
  · exact norm_unfold hp
  · show Real.arccos ((unfold p).re / ‖unfold p‖) / Real.pi = p.im
    rw [norm_unfold hp, unfold_re, mul_div_cancel_left₀ _ hp.ne', Real.arccos_cos
      (by positivity) (by nlinarith [Real.pi_pos]), mul_div_cancel_left₀ _ Real.pi_pos.ne']

/-- Unfolding undoes folding on the closed upper half of the plane, off the origin. -/
theorem unfold_fold {w : ℂ} (hw : w ≠ 0) (h : 0 ≤ w.im) : unfold (fold w) = w := by
  have h1 : Real.pi * (fold w).im = w.arg := by
    rw [Complex.arg_of_im_nonneg_of_ne_zero h hw]
    exact mul_div_cancel₀ _ Real.pi_pos.ne'
  rw [unfold, h1]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- Complex conjugate points are folded together. -/
theorem fold_conj (w : ℂ) : fold (conj w) = fold w := by
  simp only [fold, Complex.norm_conj, Complex.conj_re]

/-- The positive half-axis is the edge at the level `0`. -/
theorem fold_of_pos {w : ℂ} (h : w.im = 0) (hw : 0 < w.re) : fold w = ⟨w.re, 0⟩ := by
  have hn : ‖w‖ = w.re := by rw [← Complex.abs_re_eq_norm.2 h, abs_of_pos hw]
  rw [fold, hn, div_self hw.ne', Real.arccos_one, zero_div]

/-- The negative half-axis is the edge at the level `1`. -/
theorem fold_of_neg {w : ℂ} (h : w.im = 0) (hw : w.re < 0) : fold w = ⟨-w.re, 1⟩ := by
  have hn : ‖w‖ = -w.re := by rw [← Complex.abs_re_eq_norm.2 h, abs_of_neg hw]
  rw [fold, hn, div_neg, div_self hw.ne, Real.arccos_neg_one, div_self Real.pi_pos.ne']

/-- Folding is continuous off the origin. -/
theorem continuousAt_fold {w : ℂ} (hw : w ≠ 0) : ContinuousAt fold w := by
  have h1 : ContinuousAt (fun w : ℂ => Real.arccos (w.re / ‖w‖) / Real.pi) w :=
    (Real.continuous_arccos.continuousAt.comp (Complex.continuous_re.continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))).div_const _
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (continuous_norm.continuousAt.prodMk h1)

/-- Folding is smooth off the real axis. -/
theorem contDiffOn_fold : ContDiffOn ℝ ∞ fold {w | w.im ≠ 0} := fun w hw => by
  have hw0 : w ≠ 0 := fun h => hw (by rw [h, Complex.zero_im])
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : |w.re / ‖w‖| < 1 := by
    rw [abs_div, abs_norm, div_lt_one hn]
    exact Complex.abs_re_lt_norm.2 hw
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw0
  have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.arccos (w.re / ‖w‖) / Real.pi) w := by
    refine ContDiffAt.div_const (ContDiffAt.comp (g := Real.arccos) w ?_
      (Complex.reCLM.contDiff.contDiffAt.div h2 hn.ne')) _
    exact Real.contDiffAt_arccos (neg_lt_of_abs_lt h1).ne' (lt_of_abs_lt h1).ne
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    (h2.prodMk h3)).contDiffWithinAt

/-- In the open upper half of the plane the differential of folding is surjective. -/
theorem surjective_fderiv_fold {w : ℂ} (hw : 0 < w.im) : Surjective (fderiv ℝ fold w) := by
  have hw0 : w ≠ 0 := fun h => hw.ne' (by rw [h, Complex.zero_im])
  have h1 : HasFDerivAt fold (fderiv ℝ fold w) (unfold (fold w)) := by
    rw [unfold_fold hw0 hw.le]
    exact ((contDiffOn_fold.contDiffAt ((isOpen_ne_fun Complex.continuous_im
      continuous_const).mem_nhds hw.ne')).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp (fold w) (contDiff_unfold.differentiable (by simp) _).hasFDerivAt
  have h3 : fold w ∈ {p : ℂ | 0 < p.re ∧ 0 < p.im ∧ p.im < 1} := by
    have h4 : |w.re / ‖w‖| < 1 := by
      rw [abs_div, abs_norm, div_lt_one (norm_pos_iff.2 hw0)]
      exact Complex.abs_re_lt_norm.2 hw.ne'
    refine ⟨norm_pos_iff.2 hw0, div_pos (Real.arccos_pos.2 (lt_of_abs_lt h4)) Real.pi_pos,
      (div_lt_one Real.pi_pos).2 ((Real.arccos_le_pi _).lt_of_ne fun h => ?_)⟩
    exact (neg_lt_of_abs_lt h4).not_ge (Real.arccos_eq_pi.1 h)
  have h4 : fold ∘ unfold =ᶠ[𝓝 (fold w)] id := by
    have : IsOpen {p : ℂ | 0 < p.re ∧ 0 < p.im ∧ p.im < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    filter_upwards [this.mem_nhds h3] with p hp using fold_unfold hp.1 hp.2.1.le hp.2.2.le
  have h5 := h2.unique ((hasFDerivAt_id (𝕜 := ℝ) (fold w)).congr_of_eventuallyEq h4)
  exact fun v => ⟨_, congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h5⟩

namespace Picture

variable {n m : ℕ} (α : Picture n m)

/-- The part of a picture between the levels, unfolded on both sides of the real axis. -/
def double : Set ℂ := fold ⁻¹' α.carrier

/-- The doubled picture is symmetric about the real axis. -/
theorem conj_mem_double {w : ℂ} : conj w ∈ α.double ↔ w ∈ α.double := by
  rw [double, mem_preimage, fold_conj, mem_preimage]

/-- The doubled picture misses the origin. -/
theorem ne_zero_of_mem_double {w : ℂ} (hw : w ∈ α.double) : w ≠ 0 := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  exact norm_pos_iff.1 (ha.trans_le (hab _ hw).1)

/-- The doubled picture is compact. -/
theorem isCompact_double : IsCompact α.double := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  have h1 : α.double = {w | a ≤ ‖w‖} ∩ fold ⁻¹' α.carrier := by
    ext w
    exact ⟨fun h => ⟨(hab _ h).1, h⟩, fun h => h.2⟩
  have h2 : IsClosed α.double := by
    rw [h1]
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun w hw =>
      (continuousAt_fold (norm_pos_iff.1 (ha.trans_le hw))).continuousWithinAt)
      (isClosed_le continuous_const continuous_norm) α.isClosed
  exact isCompact_of_isClosed_isBounded h2 ((isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset
    fun w hw => mem_closedBall_zero_iff.2 (hab _ hw).2)

/-- The doubled picture is a smooth curve. -/
theorem isCurveAt_double {w : ℂ} (hw : w ∈ α.double) : IsCurveAt α.double w := by
  have hw0 := α.ne_zero_of_mem_double hw
  have key : ∀ w ∈ α.double, 0 < w.im → IsCurveAt α.double w := fun w hw h =>
    isCurveAt_preimage_of_isOpen (α.isCurveAt _ hw) (isOpen_ne_fun Complex.continuous_im
      continuous_const) h.ne' contDiffOn_fold (surjective_fderiv_fold h)
  rcases lt_trichotomy w.im 0 with h | h | h
  · -- below the axis, by symmetry
    have h1 := key (conj w) (α.conj_mem_double.2 hw) (by rw [Complex.conj_im]; linarith)
    have h2 : conj ⁻¹' α.double = α.double := by
      ext z
      exact α.conj_mem_double
    rw [← h2]
    refine isCurveAt_preimage h1 Complex.conjCLE.contDiff ?_
    rw [show (conj : ℂ → ℂ) = Complex.conjCLE from rfl, Complex.conjCLE.fderiv]
    exact Complex.conjCLE.surjective
  · -- on the axis the curve is round
    obtain ⟨ε, hε, hc⟩ := α.exists_collar
    have round : ∀ l : ℕ, (∀ᶠ z in 𝓝 w, z ∈ α.double ↔ z ∈ circles l) → IsCurveAt α.double w :=
      fun l hl => by
        obtain ⟨V, hV, hVo, hwV⟩ := _root_.eventually_nhds_iff.1 hl
        refine (isCurveAt_circles ((hV w hwV).1 hw)).of_inter_eq hVo hwV ?_
        ext z
        exact ⟨fun h => ⟨(hV z h.2).2 h.1, h.2⟩, fun h => ⟨(hV z h.2).1 h.1, h.2⟩⟩
    have hcont : ContinuousAt (fun z => (fold z).im) w :=
      Complex.continuous_im.continuousAt.comp (continuousAt_fold hw0)
    have hre : w.re ≠ 0 := fun h1 => hw0 (Complex.ext h1 h)
    rcases hre.lt_or_gt with h1 | h1
    · have h2 : (fold w).im = 1 := by rw [fold_of_neg h h1]
      exact round m ((hcont.eventually_const_lt (u := 1 - ε) (by linarith)).mono fun z hz =>
        (hc (fold z)).2 hz)
    · have h2 : (fold w).im = 0 := by rw [fold_of_pos h h1]
      exact round n ((hcont.eventually_lt_const (u := ε) (by linarith)).mono fun z hz =>
        (hc (fold z)).1 hz)
  · exact key w hw h

/-- The point of the closed slab at the same radius. -/
def clamp (p : ℂ) : ℂ := ⟨p.re, max 0 (min p.im 1)⟩

/-- The map that moves the half-plane into the closed slab is continuous. -/
theorem continuous_clamp : Continuous clamp := Complex.equivRealProdCLM.symm.continuous.comp
  (Complex.continuous_re.prodMk (continuous_const.max (Complex.continuous_im.min continuous_const)))

/-- The points between the levels `0` and `1` are not moved. -/
theorem clamp_of_mem {p : ℂ} (h0 : 0 ≤ p.im) (h1 : p.im ≤ 1) : clamp p = p :=
  Complex.ext rfl (by simp only [clamp, min_eq_left h1, max_eq_right h0])

/-- The points of a picture that are moved into the closed slab stay on the picture. -/
theorem clamp_mem {p : ℂ} (hp : p ∈ α.carrier) : clamp p ∈ α.carrier := by
  obtain ⟨ε, hε, hc⟩ := α.exists_collar
  rcases lt_or_ge p.im 0 with h0 | h0
  · have h1 : (clamp p).im = 0 := by simp only [clamp, min_eq_left (by linarith : p.im ≤ 1),
      max_eq_left h0.le]
    exact ((hc _).1 (by linarith)).2 (((hc p).1 (by linarith)).1 hp)
  · rcases le_or_gt p.im 1 with h1 | h1
    · rwa [clamp_of_mem h0 h1]
    · have h2 : (clamp p).im = 1 := by simp only [clamp, min_eq_right h1.le,
        max_eq_right zero_le_one]
      exact ((hc _).2 (by linarith)).2 (((hc p).2 (by linarith)).1 hp)

/-- Folding undoes unfolding on the points of positive radius that are moved into the closed slab.
-/
theorem fold_unfold_clamp {p : ℂ} (hp : 0 < p.re) : fold (unfold (clamp p)) = clamp p :=
  fold_unfold (p := clamp p) hp (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))

/-- A point of the picture, moved into the closed slab and unfolded, lies on the doubled picture. -/
theorem unfold_clamp_mem {p : ℂ} (hp : p ∈ α.carrier) : unfold (clamp p) ∈ α.double := by
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  rw [double, mem_preimage, fold_unfold_clamp (ha.trans_le (hab p hp).1)]
  exact α.clamp_mem hp

/-- Folding takes the plane into the closed slab. -/
theorem fold_im_mem (w : ℂ) : 0 ≤ (fold w).im ∧ (fold w).im ≤ 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

/-- A point of the closed upper half of the plane, other than the origin, is folded into the closed
slab and unfolded to itself. -/
theorem unfold_clamp_fold {w : ℂ} (hw : w ≠ 0) (h : 0 ≤ w.im) : unfold (clamp (fold w)) = w := by
  rw [clamp_of_mem (fold_im_mem w).1 (fold_im_mem w).2, unfold_fold hw h]

/-- **A picture without compact components is a disjoint union of arcs.** -/
theorem exists_arcs (h : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) :
    ∃ (ι : Type) (_ : Finite ι) (K : ι → Set ℂ) (e e' : ι → Bool × ℝ),
      (∀ i, IsArc (K i) (e i) (e' i)) ∧ (∀ i, e i ≠ e' i) ∧ Pairwise (Disjoint on K) ∧
        ⋃ i, K i = α.carrier := by
  obtain ⟨𝒞, hfin, hU, hdis, h𝒞⟩ := PlaneCurve.exists_circles α.isCompact_double
    fun p hp => α.isCurveAt_double hp
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  obtain ⟨ε, hε, hc⟩ := α.exists_collar
  have hcl : ∀ C ∈ 𝒞, IsClosed C := fun C hC => by
    obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
    exact (isCompact_range hγ).isClosed
  have hsub := fun {S C : Set ℂ} (hS : IsPreconnected S) (hSC : S ⊆ α.double) (hC : C ∈ 𝒞) {x : ℂ}
    (hxS : x ∈ S) (hxC : x ∈ C) =>
      subset_of_mem_of_subset_sUnion hfin hcl hdis hS (hU.symm ▸ hSC) hC hxS hxC
  set g : ℂ → ℂ := fun p => unfold (clamp p) with hg
  have hgc : Continuous g := contDiff_unfold.continuous.comp continuous_clamp
  have hgf : ∀ w, w ≠ 0 → g (fold w) = w ∨ g (fold w) = conj w := fun w hw => by
    rcases le_total 0 w.im with h1 | h1
    · exact Or.inl (unfold_clamp_fold hw h1)
    · refine Or.inr ?_
      rw [← fold_conj]
      exact unfold_clamp_fold ((map_ne_zero conj).2 hw) (by rw [Complex.conj_im]; linarith)
  -- a circle with a real point is symmetric
  have hsymm : ∀ C ∈ 𝒞, ∀ x ∈ C, x.im = 0 → ∀ w ∈ C, conj w ∈ C := fun C hC x hx hx0 => by
    obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
    have h1 : conj '' range γ ⊆ range γ :=
      hsub ((isPreconnected_range hγ).image _ Complex.continuous_conj.continuousOn)
        (by
          rintro _ ⟨w, hw, rfl⟩
          exact α.conj_mem_double.2 (hU ▸ mem_sUnion_of_mem hw hC)) hC
        ⟨x, hx, Complex.conj_eq_iff_im.2 hx0⟩ hx
    exact fun w hw => h1 ⟨w, hw, rfl⟩
  -- every circle has a real point
  have hreal : ∀ C ∈ 𝒞, ∃ x ∈ C, x.im = 0 := fun C hC => by
    obtain ⟨w, hw⟩ : C.Nonempty := by
      obtain ⟨⟨γ, -, -, rfl⟩, -⟩ := h𝒞 C hC
      exact range_nonempty γ
    have hwd : w ∈ α.double := hU ▸ mem_sUnion_of_mem hw hC
    have hw0 := α.ne_zero_of_mem_double hwd
    have hcomp : IsClosed (connectedComponentIn α.carrier (fold w)) := by
      rw [connectedComponentIn_eq_image (show fold w ∈ α.carrier from hwd)]
      exact α.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    obtain ⟨q, hq, hq0⟩ : ∃ q ∈ connectedComponentIn α.carrier (fold w), (g q).im = 0 := by
      by_contra! h1
      refine h _ hwd (isCompact_of_isClosed_isBounded hcomp
        ((isBounded_closedBall (x := (0 : ℂ)) (r := b + 1)).subset fun q hq => ?_))
      have h2 := h1 q hq
      rw [hg] at h2
      simp only [unfold_im, clamp] at h2
      have h3 : 0 < q.im := lt_of_not_ge fun h3 => h2 (by
        rw [min_eq_left (by linarith), max_eq_left h3, mul_zero, Real.sin_zero, mul_zero])
      have h4 : q.im < 1 := lt_of_not_ge fun h4 => h2 (by
        rw [min_eq_right h4, max_eq_right zero_le_one, mul_one, Real.sin_pi, mul_zero])
      have h5 := hab q (connectedComponentIn_subset _ _ hq)
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
      rw [abs_of_pos h3, abs_of_pos (ha.trans_le h5.1)]
      linarith
    obtain ⟨D, hD, hpD⟩ : ∃ D ∈ 𝒞, g (fold w) ∈ D := by
      have := α.unfold_clamp_mem hwd
      rw [← hU] at this
      exact this
    have h1 : g '' connectedComponentIn α.carrier (fold w) ⊆ D :=
      hsub (isPreconnected_connectedComponentIn.image _ hgc.continuousOn)
        (by
          rintro _ ⟨q, hq, rfl⟩
          exact α.unfold_clamp_mem (connectedComponentIn_subset _ _ hq)) hD
        ⟨_, mem_connectedComponentIn hwd, rfl⟩ hpD
    have hqD := h1 ⟨q, hq, rfl⟩
    have hwD : w ∈ D := by
      rcases hgf w hw0 with h2 | h2
      · rwa [h2] at hpD
      · have := hsymm D hD _ hqD hq0 _ hpD
        rwa [h2, Complex.conj_conj] at this
    have : C = D := by
      by_contra hne
      exact (hdis hC hD hne).le_bot ⟨hw, hwD⟩
    exact ⟨g q, this ▸ hqD, hq0⟩
  -- and exactly two of them
  have hpair : ∀ C ∈ 𝒞, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ w ∈ C, w.im = 0 ↔ w = x ∨ w = y :=
    fun C hC => by
      obtain ⟨x, hx, hx0⟩ := hreal C hC
      have hcon := hsymm C hC x hx hx0
      obtain ⟨⟨γ, hγ, hγi, rfl⟩, -⟩ := h𝒞 C hC
      let E : Circle ≃ₜ range γ := (hγ.isClosedEmbedding hγi).isEmbedding.toHomeomorph
      have hE : ∀ w : range γ, γ (E.symm w) = w := fun w =>
        congrArg Subtype.val (E.apply_symm_apply w)
      let σ : Circle → Circle := fun z => E.symm ⟨conj (γ z), hcon _ (mem_range_self z)⟩
      have hσ : ∀ z, γ (σ z) = conj (γ z) := fun z => hE _
      have hσc : Continuous σ := E.symm.continuous.comp
        ((Complex.continuous_conj.comp hγ).subtype_mk _)
      have hfix : ∀ z, σ z = z ↔ (γ z).im = 0 := fun z => by
        rw [← hγi.eq_iff, hσ, Complex.conj_eq_iff_im]
      obtain ⟨z, rfl⟩ := hx
      -- not all points are real, since the real points are isolated
      obtain ⟨u, hu⟩ : ∃ u, (γ u).im ≠ 0 := by
        by_contra! h1
        have h2 : (range γ).Infinite := (isPreconnected_range hγ).infinite_of_nontrivial
          ⟨γ 1, mem_range_self 1, γ (-1), mem_range_self _, fun h3 => by
            have := congrArg (fun z : Circle => (z : ℂ)) (hγi h3)
            norm_num at this⟩
        refine h2 (((finite_Iio (n + m)).image fun i : ℕ => ((i + 1 : ℝ) : ℂ)).union
          ((finite_Iio (n + m)).image fun i : ℕ => (-(i + 1 : ℝ) : ℂ)) |>.subset ?_)
        rintro _ ⟨z, rfl⟩
        have h3 : γ z ∈ α.double := hU ▸ mem_sUnion_of_mem (mem_range_self z) hC
        have h4 : (γ z).re ≠ 0 := fun h4 => α.ne_zero_of_mem_double h3 (Complex.ext h4 (h1 z))
        rw [double, mem_preimage] at h3
        rcases h4.lt_or_gt with h5 | h5
        · rw [fold_of_neg (h1 z) h5, (hc _).2 (sub_lt_self 1 hε)] at h3
          obtain ⟨i, hi, hi'⟩ := h3
          refine Or.inr ⟨i, mem_Iio.2 (by omega), Complex.ext ?_ ?_⟩
          · have : (γ z).re = -((i : ℝ) + 1) := by linarith
            simp [this]
          · simp [h1 z]
        · rw [fold_of_pos (h1 z) h5, (hc _).1 hε] at h3
          obtain ⟨i, hi, hi'⟩ := h3
          refine Or.inl ⟨i, mem_Iio.2 (by omega), Complex.ext ?_ ?_⟩
          · simp [show (γ z).re = (i : ℝ) + 1 from hi']
          · simp [h1 z]
      obtain ⟨v, hvz, hv⟩ := Circle.exists_fixed_pair hσc (fun z => hγi (by
        rw [hσ, hσ, Complex.conj_conj])) ((hfix z).2 hx0) (mt (hfix u).1 hu)
      refine ⟨γ z, mem_range_self z, γ v, mem_range_self v, fun h => hvz (hγi h).symm, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [← hfix, hv, hγi.eq_iff, hγi.eq_iff]
  have harc : ∀ C ∈ 𝒞, ∃ e e' : Bool × ℝ, IsArc (α.carrier ∩ g ⁻¹' C) e e' ∧ e ≠ e' :=
    fun C hC => by
      obtain ⟨x, hx, y, hy, hxy, hC0⟩ := hpair C hC
      have hCd : ∀ w ∈ C, w ∈ α.double := fun w hw => hU ▸ mem_sUnion_of_mem hw hC
      -- the picture is vertical in the collars, so it stays in the circle there
      have hvert : ∀ S : Set ℂ, Convex ℝ S → S ⊆ α.carrier → ∀ p ∈ S, ∀ q ∈ S, g p ∈ C → g q ∈ C :=
        fun S hS hSα p hp q hq hpC => hsub (hS.isPreconnected.image g hgc.continuousOn)
          (by
            rintro _ ⟨z, hz, rfl⟩
            exact α.unfold_clamp_mem (hSα hz)) hC ⟨p, hp, rfl⟩ hpC ⟨q, hq, rfl⟩
      have hbot : ∀ p : ℂ, p.im < ε → (p ∈ α.carrier ∩ g ⁻¹' C ↔ 0 < p.re ∧ (p.re : ℂ) ∈ C) := by
        intro p hp
        have hS : Convex ℝ {q : ℂ | q.re = p.re ∧ q.im < ε} :=
          (convex_hyperplane Complex.reLm.isLinear p.re).inter (convex_halfSpace_im_lt ε)
        have hSα : (∃ i < n, p.re = i + 1) → {q : ℂ | q.re = p.re ∧ q.im < ε} ⊆ α.carrier :=
          fun h1 q hq => ((hc q).1 hq.2).2 (by rwa [hq.1])
        have h0 : g ⟨p.re, 0⟩ = (p.re : ℂ) := by
          rw [hg]
          simp only [clamp, unfold]
          simp
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨ha.trans_le (hab p h1).1, h0 ▸ ?_⟩
          exact hvert _ hS (hSα (((hc p).1 hp).1 h1)) p ⟨rfl, hp⟩ ⟨p.re, 0⟩ ⟨rfl, hε⟩ h2
        · rintro ⟨h1, h2⟩
          have h3 := hCd _ h2
          rw [double, mem_preimage, fold_of_pos (Complex.ofReal_im _) (by simpa using h1)] at h3
          have h4 := ((hc _).1 hε).1 h3
          rw [Complex.ofReal_re] at h4
          exact ⟨((hc p).1 hp).2 h4, hvert _ hS (hSα h4) ⟨p.re, 0⟩ ⟨rfl, hε⟩ p ⟨rfl, hp⟩
            (h0.symm ▸ h2)⟩
      have htop : ∀ p : ℂ, 1 - ε < p.im →
          (p ∈ α.carrier ∩ g ⁻¹' C ↔ 0 < p.re ∧ (-p.re : ℂ) ∈ C) := by
        intro p hp
        have hε1 : 1 - ε < 1 := sub_lt_self 1 hε
        have hS : Convex ℝ {q : ℂ | q.re = p.re ∧ 1 - ε < q.im} :=
          (convex_hyperplane Complex.reLm.isLinear p.re).inter (convex_halfSpace_im_gt (1 - ε))
        have hSα : (∃ i < m, p.re = i + 1) → {q : ℂ | q.re = p.re ∧ 1 - ε < q.im} ⊆ α.carrier :=
          fun h1 q hq => ((hc q).2 hq.2).2 (by rwa [hq.1])
        have h0 : g ⟨p.re, 1⟩ = (-p.re : ℂ) := by
          rw [hg]
          simp only [clamp, unfold]
          simp
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨ha.trans_le (hab p h1).1, h0 ▸ ?_⟩
          exact hvert _ hS (hSα (((hc p).2 hp).1 h1)) p ⟨rfl, hp⟩ ⟨p.re, 1⟩ ⟨rfl, hε1⟩ h2
        · rintro ⟨h1, h2⟩
          have h3 := hCd _ h2
          rw [double, mem_preimage, fold_of_neg (by simp) (by simpa using h1)] at h3
          have h4 := ((hc _).2 hε1).1 h3
          rw [Complex.neg_re, Complex.ofReal_re, neg_neg] at h4
          exact ⟨((hc p).2 hp).2 h4, hvert _ hS (hSα h4) ⟨p.re, 1⟩ ⟨rfl, hε1⟩ p ⟨rfl, hp⟩
            (h0.symm ▸ h2)⟩
      have hx0 := (hC0 x hx).2 (Or.inl rfl)
      have hy0 := (hC0 y hy).2 (Or.inr rfl)
      have hne : ∀ w ∈ C, w.im = 0 → w.re ≠ 0 := fun w hw h1 h2 =>
        α.ne_zero_of_mem_double (hCd w hw) (Complex.ext h2 h1)
      have hfalse : ∀ w ∈ C, w.im = 0 → ∀ r : ℝ,
          ((false, r) = (decide (w.re < 0), |w.re|) ↔ 0 < r ∧ w = (r : ℂ)) := fun w hw h1 r => by
        rw [Prod.mk.injEq, eq_comm, decide_eq_false_iff_not, not_lt]
        constructor
        · rintro ⟨h2, rfl⟩
          rw [abs_of_nonneg h2]
          exact ⟨h2.lt_of_ne' (hne w hw h1), Complex.ext rfl (by simp [h1])⟩
        · rintro ⟨h2, rfl⟩
          exact ⟨h2.le, (abs_of_pos h2).symm⟩
      have htrue : ∀ w ∈ C, w.im = 0 → ∀ r : ℝ,
          ((true, r) = (decide (w.re < 0), |w.re|) ↔ 0 < r ∧ w = (-r : ℂ)) := fun w hw h1 r => by
        rw [Prod.mk.injEq, eq_comm, decide_eq_true_iff]
        constructor
        · rintro ⟨h2, rfl⟩
          rw [abs_of_neg h2]
          exact ⟨neg_pos.2 h2, Complex.ext (by simp) (by simp [h1])⟩
        · rintro ⟨h2, rfl⟩
          have h3 : (-r : ℂ).re = -r := by simp
          rw [h3, abs_neg, abs_of_pos h2]
          exact ⟨neg_neg_iff_pos.2 h2, rfl⟩
      refine ⟨(decide (x.re < 0), |x.re|), (decide (y.re < 0), |y.re|),
        ⟨α.isClosed.inter ((hcl C hC).preimage hgc), ?_, fun p hp => ?_,
          ⟨a, b, ha, fun p hp => hab p hp.1⟩, ε, hε, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩,
        fun h1 => ?_⟩
      · -- the arc is the image of the circle with half-lines attached
        have hCp : IsPreconnected (fold '' C) := by
          obtain ⟨⟨γ, hγ, -, rfl⟩, -⟩ := h𝒞 C hC
          exact (isPreconnected_range hγ).image _ fun w hw =>
            (continuousAt_fold (α.ne_zero_of_mem_double (hCd w hw))).continuousWithinAt
        have hCK : fold '' C ⊆ α.carrier ∩ g ⁻¹' C := by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨hCd w hw, ?_⟩
          rcases hgf w (α.ne_zero_of_mem_double (hCd w hw)) with h1 | h1
          · rwa [mem_preimage, h1]
          · rw [mem_preimage, h1]
            exact hsymm C hC x hx hx0 w hw
        refine isPreconnected_of_forall (fold x) fun p hp => ?_
        have hcp : clamp p ∈ fold '' C :=
          ⟨g p, hp.2, fold_unfold_clamp (ha.trans_le (hab p hp.1).1)⟩
        have hseg : ∀ S : Set ℂ, Convex ℝ S → S ⊆ α.carrier ∩ g ⁻¹' C → p ∈ S → clamp p ∈ S →
            ∃ t ⊆ α.carrier ∩ g ⁻¹' C, fold x ∈ t ∧ p ∈ t ∧ IsPreconnected t :=
          fun S hS hSK h1 h2 => ⟨fold '' C ∪ S, union_subset hCK hSK, Or.inl ⟨x, hx, rfl⟩,
            Or.inr h1, hCp.union (clamp p) hcp h2 hS.isPreconnected⟩
        rcases lt_or_ge p.im 0 with h1 | h1
        · refine hseg {q | q.re = p.re ∧ q.im < ε}
            ((convex_hyperplane Complex.reLm.isLinear p.re).inter (convex_halfSpace_im_lt ε))
            (fun q hq => (hbot q hq.2).2 (hq.1 ▸ (hbot p (h1.trans hε)).1 hp)) ⟨rfl, h1.trans hε⟩
            ⟨rfl, ?_⟩
          simpa only [clamp, min_eq_left (by linarith : p.im ≤ 1), max_eq_left h1.le] using hε
        · rcases le_or_gt p.im 1 with h2 | h2
          · exact ⟨_, hCK, ⟨x, hx, rfl⟩, by rwa [clamp_of_mem h1 h2] at hcp, hCp⟩
          · refine hseg {q | q.re = p.re ∧ 1 - ε < q.im}
              ((convex_hyperplane Complex.reLm.isLinear p.re).inter
                (convex_halfSpace_im_gt (1 - ε)))
              (fun q hq => (htop q hq.2).2 (hq.1 ▸ (htop p (by linarith)).1 hp))
              ⟨rfl, by linarith⟩ ⟨rfl, ?_⟩
            simpa only [clamp, min_eq_right h2.le, max_eq_right (zero_le_one (α := ℝ))] using
              sub_lt_self 1 hε
      · -- near the arc there is no other part of the picture
        have hrest : IsClosed (⋃₀ (𝒞 \ {C})) := by
          rw [sUnion_eq_biUnion]
          exact (hfin.subset sdiff_subset).isClosed_biUnion fun D hD => hcl D hD.1
        refine (α.isCurveAt p hp.1).of_inter_eq (hrest.isOpen_compl.preimage hgc) ?_ ?_
        · rintro ⟨D, hD, hpD⟩
          exact (hdis hC hD.1 fun h1 => hD.2 h1.symm).le_bot ⟨hp.2, hpD⟩
        · ext q
          refine ⟨fun h1 => ⟨⟨h1.1, ?_⟩, h1.2⟩, fun h1 => ⟨h1.1.1, h1.2⟩⟩
          obtain ⟨D, hD, hqD⟩ : g q ∈ ⋃₀ 𝒞 := hU ▸ α.unfold_clamp_mem h1.1
          by_cases h2 : D = C
          · exact h2 ▸ hqD
          · exact absurd ⟨D, ⟨hD, h2⟩, hqD⟩ h1.2
      · rw [hbot p hp, hfalse x hx hx0, hfalse y hy hy0, ← and_or_left]
        refine and_congr_right fun _ => ⟨fun h1 => ?_, ?_⟩
        · simpa only [eq_comm] using (hC0 _ h1).1 (Complex.ofReal_im _)
        · rintro (h1 | h1)
          exacts [h1 ▸ hx, h1 ▸ hy]
      · rw [htop p hp, htrue x hx hx0, htrue y hy hy0, ← and_or_left]
        refine and_congr_right fun _ => ⟨fun h1 => ?_, ?_⟩
        · simpa only [eq_comm] using (hC0 _ h1).1 (by simp)
        · rintro (h1 | h1)
          exacts [h1 ▸ hx, h1 ▸ hy]
      · refine hxy (Complex.ext ?_ (hx0.trans hy0.symm))
        rw [Prod.mk.injEq, decide_eq_decide] at h1
        rcases lt_or_ge x.re 0 with h2 | h2
        · have h3 := h1.2
          rw [abs_of_neg h2, abs_of_neg (h1.1.1 h2)] at h3
          linarith
        · have h3 := h1.2
          rw [abs_of_nonneg h2, abs_of_nonneg (not_lt.1 fun h4 => h2.not_gt (h1.1.2 h4))] at h3
          exact h3
  choose e e' he hne using fun C : 𝒞 => harc C C.2
  refine ⟨𝒞, hfin, fun C => α.carrier ∩ g ⁻¹' C, e, e', he, hne, fun C D hCD => ?_, ?_⟩
  · exact ((hdis C.2 D.2 fun h => hCD (Subtype.ext h)).preimage g).mono inter_subset_right
      inter_subset_right
  · rw [← inter_iUnion, ← preimage_iUnion, ← sUnion_eq_iUnion, hU, inter_eq_left]
    exact fun p hp => α.unfold_clamp_mem hp

end Picture

end FurtherNotions.AnnularCobordism
