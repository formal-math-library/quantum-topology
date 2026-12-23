/-
The complement of a disc in a four-ball as an annulus.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlitCover

/-!
# Lifts over a ball less a disc

A four-ball less a disc that runs through its centre is a disc times an annulus.  So the lifts of a
bundle over it are determined by their restrictions to a thick shell around the disc.

## Main definitions

* `FurtherTheorems.DottedFoams.discCover`: the ball less the disc is covered by two slit balls.
* `FurtherTheorems.DottedFoams.ballShell`: the shell.

## Main results

* `FurtherTheorems.DottedFoams.isCompatible_of_ballShell`: the shell determines the lifts.
* `FurtherTheorems.DottedFoams.isCompatible_or_of_ball`: there are at most two lifts.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision PlaneModel

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The preimage of a cover under an embedding over it. -/
def SlitCover.preimage {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {R : Set M}
    {R' : Set N} (K : SlitCover R) {φ : N → M} (hφ : Topology.IsEmbedding φ) (hR : R ⊆ range φ)
    (hR' : φ ⁻¹' R = R') : SlitCover R' where
  slit a := φ ⁻¹' K.slit a
  part a := φ ⁻¹' K.part a
  isOpen_slit a := (K.isOpen_slit a).preimage hφ.continuous
  simplyConnected_slit a :=
    have := K.simplyConnected_slit a
    (hφ.homeomorphOfSubsetRange ((K.slit_subset a).trans hR)).toHomotopyEquiv.simplyConnectedSpace
  locallyPathConnected_slit a :=
    have := K.locallyPathConnected_slit a
    (hφ.homeomorphOfSubsetRange
      ((K.slit_subset a).trans hR)).isOpenEmbedding.locallyPathConnectedSpace
  union_slit := by rw [← preimage_union, K.union_slit, hR']
  inter_slit := by rw [← preimage_inter, K.inter_slit, preimage_union]
  isPreconnected_part a := by
    rw [← hφ.isInducing.isPreconnected_image, image_preimage_eq_of_subset
      ((K.part_subset a true).trans ((K.slit_subset true).trans hR))]
    exact K.isPreconnected_part a

/-- The open unit ball, in a plane times the complex plane. -/
def productBall : Set ((ℝ × ℝ) × ℂ) := toPlane.symm ⁻¹' Metric.ball 0 1

/-- The point with the given coordinates. -/
theorem toPlane_symm_apply (p : (ℝ × ℝ) × ℂ) :
    toPlane.symm p = pt p.1.1 p.1.2 p.2.re p.2.im := rfl

/-- The ball by coordinates. -/
theorem mem_productBall {p : (ℝ × ℝ) × ℂ} :
    p ∈ productBall ↔ p.1.1 ^ 2 + p.1.2 ^ 2 + ‖p.2‖ ^ 2 < 1 := by
  rw [productBall, mem_preimage, mem_ball_zero_iff, toPlane_symm_apply, EuclideanSpace.norm_eq,
    Real.sqrt_lt' one_pos, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp only [pt_0, pt_1, pt_2, pt_3, Real.norm_eq_abs, sq_abs, one_pow]
  constructor <;> intro h <;> linarith

/-- The ball is open. -/
theorem isOpen_productBall : IsOpen productBall :=
  Metric.isOpen_ball.preimage toPlane.symm.continuous

/-- The ball is convex. -/
theorem convex_productBall : Convex ℝ productBall := by
  refine (convex_ball (0 : Coord 4) 1).is_linear_preimage ⟨fun p q => ?_, fun c p => ?_⟩ <;>
    refine FlatModel.coord_ext fun k => ?_ <;> fin_cases k <;> simp [toPlane_symm_apply]

/-- The ball less the disc with one angle left out, which is `π` for `σ = 1` and `0` for
`σ = -1`. -/
def slitBall (σ : ℝ) : Set ((ℝ × ℝ) × ℂ) := {p ∈ productBall | σ * p.2 ∈ Complex.slitPlane}

/-- A slit ball is open. -/
theorem isOpen_slitBall (σ : ℝ) : IsOpen (slitBall σ) :=
  isOpen_productBall.inter (Complex.isOpen_slitPlane.preimage
    (continuous_const.mul continuous_snd))

/-- A slit ball by coordinates. -/
theorem mem_slitBall {σ : ℝ} (hσ : σ ≠ 0) {p : (ℝ × ℝ) × ℂ} :
    p ∈ slitBall σ ↔ p ∈ productBall ∧ (0 < σ * p.2.re ∨ p.2.im ≠ 0) := by
  show p ∈ productBall ∧ _ ↔ _
  rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_ne_zero_iff]
  simp only [ne_eq, hσ, not_false_eq_true, true_and]

/-- A slit ball is star-shaped. -/
theorem starConvex_slitBall {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    StarConvex ℝ ((0, 0), ((σ / 2 : ℝ) : ℂ)) (slitBall σ) ∧
      ((0, 0), ((σ / 2 : ℝ) : ℂ)) ∈ slitBall σ := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : ((0, 0), ((σ / 2 : ℝ) : ℂ)) ∈ productBall := by
    rw [mem_productBall, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  refine ⟨fun p hp a b ha hb hab => ?_, (mem_slitBall h0).2 ⟨hc, Or.inl ?_⟩⟩
  · refine ⟨convex_productBall hc hp.1 ha hb hab, ?_⟩
    have := Complex.starConvex_ofReal_slitPlane (x := 1 / 2) (by norm_num) hp.2 ha hb hab
    convert this using 1
    have h1 : (σ : ℂ) * σ = 1 := by rw [← Complex.ofReal_mul, hs, Complex.ofReal_one]
    simp only [Prod.smul_mk, Prod.snd_add, Prod.smul_snd, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (a / 2 : ℂ) * h1
  · simp only [Complex.ofReal_re]
    nlinarith

/-- The ball less the disc is covered by two slit balls. -/
def ballCover : SlitCover {p ∈ productBall | p.2 ≠ 0} where
  slit a := slitBall (cond a 1 (-1))
  part a := {p ∈ productBall | 0 < cond a 1 (-1) * p.2.im}
  isOpen_slit a := isOpen_slitBall _
  simplyConnected_slit a := by
    have h := starConvex_slitBall (σ := cond a 1 (-1)) (by cases a <;> simp)
    have := h.1.contractibleSpace ⟨_, h.2⟩
    infer_instance
  locallyPathConnected_slit a := (isOpen_slitBall _).locallyPathConnectedSpace
  union_slit := by
    ext p
    simp only [cond_true, cond_false, mem_union, mem_slitBall one_ne_zero,
      mem_slitBall (neg_ne_zero.2 one_ne_zero), mem_ofPred_eq, ← and_or_left, and_congr_right_iff]
    intro _
    have h0 : p.2 ≠ 0 ↔ p.2.re ≠ 0 ∨ p.2.im ≠ 0 := by
      rw [ne_eq, Complex.ext_iff, not_and_or]
      rfl
    rw [h0]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (by rintro e; simp [e] at h)
      · exact Or.inr h
      · exact Or.inl (by rintro e; simp [e] at h)
      · exact Or.inr h
    · rintro (h | h)
      · rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inl (Or.inl (by simpa using h))
      · exact Or.inl (Or.inr h)
  inter_slit := by
    ext p
    simp only [cond_true, cond_false, mem_inter_iff, mem_union, mem_slitBall one_ne_zero,
      mem_slitBall (neg_ne_zero.2 one_ne_zero), mem_ofPred_eq, ← and_or_left, ← and_and_left,
      and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · linarith
      · rcases lt_or_gt_of_ne h' with h | h <;> [right; left] <;> linarith
      · rcases lt_or_gt_of_ne h with h | h <;> [right; left] <;> linarith
      · rcases lt_or_gt_of_ne h with h | h <;> [right; left] <;> linarith
    · rintro (h | h)
      · have : p.2.im ≠ 0 := by rintro e; simp [e] at h
        exact ⟨Or.inr this, Or.inr this⟩
      · have : p.2.im ≠ 0 := by rintro e; simp [e] at h
        exact ⟨Or.inr this, Or.inr this⟩
  isPreconnected_part a := by
    refine (convex_productBall.inter (convex_halfSpace_gt (f := fun p : (ℝ × ℝ) × ℂ =>
      cond a 1 (-1) * p.2.im) ⟨fun p q => ?_, fun c p => ?_⟩ 0)).isPreconnected
    · simp [mul_add]
    · simp [mul_left_comm]

/-- A thick shell around the disc. -/
def shell : Set ((ℝ × ℝ) × ℂ) :=
  (Ioo (-1 / 3) (1 / 3) ×ˢ Ioo (-1 / 3) (1 / 3)) ×ˢ {c | 1 / 4 < ‖c‖ ∧ ‖c‖ < 3 / 4}

/-- The closed shell. -/
def closedShell : Set ((ℝ × ℝ) × ℂ) :=
  (Icc (-1 / 3) (1 / 3) ×ˢ Icc (-1 / 3) (1 / 3)) ×ˢ {c | 1 / 4 ≤ ‖c‖ ∧ ‖c‖ ≤ 3 / 4}

/-- The shell is open. -/
theorem isOpen_shell : IsOpen shell :=
  (isOpen_Ioo.prod isOpen_Ioo).prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))

/-- The shell lies in the closed shell. -/
theorem shell_subset_closedShell : shell ⊆ closedShell :=
  prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) fun _ h => ⟨h.1.le, h.2.le⟩

/-- The closed shell is compact. -/
theorem isCompact_closedShell : IsCompact closedShell :=
  (isCompact_Icc.prod isCompact_Icc).prod ((isCompact_closedBall (0 : ℂ) (3 / 4)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun c h => by simpa using h.2)

/-- The closed shell lies in the ball less the disc. -/
theorem closedShell_subset : closedShell ⊆ {p ∈ productBall | p.2 ≠ 0} := by
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨ha, hb⟩, hc⟩
  simp only [mem_Icc, mem_ofPred_eq] at ha hb hc
  refine ⟨mem_productBall.2 ?_, fun h => ?_⟩
  · nlinarith [norm_nonneg c]
  · rw [show c = 0 from h, norm_zero] at hc
    linarith [hc.1]

/-- The shell less the points at one angle is connected. -/
theorem isPreconnected_shell_inter (a : Bool) : IsPreconnected (shell ∩ ballCover.slit a) := by
  have hA : IsPreconnected ({c : ℂ | 1 / 4 < ‖c‖ ∧ ‖c‖ < 3 / 4} ∩ Complex.slitPlane) := by
    have e : {c : ℂ | 1 / 4 < ‖c‖ ∧ ‖c‖ < 3 / 4} ∩ Complex.slitPlane =
        Complex.polarCoord.symm '' (Ioo (1 / 4) (3 / 4) ×ˢ Ioo (-Real.pi) Real.pi) := by
      ext c
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨Complex.polarCoord c, ?_, Complex.polarCoord.left_inv h3⟩
        have := Complex.polarCoord.map_source h3
        rw [Complex.polarCoord_apply] at this ⊢
        exact ⟨⟨h1, h2⟩, this.2⟩
      · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
        have h0 : 0 < r := by linarith [hr.1]
        refine ⟨?_, Complex.polarCoord.map_target ⟨h0, hθ⟩⟩
        rw [mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos h0]
        exact hr
    rw [e]
    refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (Complex.polarCoord.continuousOn_symm.mono ?_)
    exact prod_mono_left fun r hr => lt_trans (by norm_num) hr.1
  have e : shell ∩ ballCover.slit a = (Ioo (-1 / 3) (1 / 3) ×ˢ Ioo (-1 / 3) (1 / 3)) ×ˢ
      ((fun c : ℂ => ((cond a 1 (-1) : ℝ) : ℂ) * c) ''
        ({c : ℂ | 1 / 4 < ‖c‖ ∧ ‖c‖ < 3 / 4} ∩ Complex.slitPlane)) := by
    have hσ : ((cond a 1 (-1) : ℝ) : ℂ) * ((cond a 1 (-1) : ℝ) : ℂ) = 1 := by cases a <;> simp
    have hn : ‖((cond a 1 (-1) : ℝ) : ℂ)‖ = 1 := by cases a <;> simp
    ext ⟨w, c⟩
    constructor
    · rintro ⟨⟨hw, hc⟩, -, hc'⟩
      refine ⟨hw, _, ⟨?_, hc'⟩, ?_⟩
      · rwa [mem_ofPred_eq, norm_mul, hn, one_mul]
      · simp only [← mul_assoc, hσ, one_mul]
    · rintro ⟨hw, c', ⟨hc, hc'⟩, rfl⟩
      have hs : (w, ((cond a 1 (-1) : ℝ) : ℂ) * c') ∈ shell :=
        ⟨hw, by rwa [mem_ofPred_eq, norm_mul, hn, one_mul]⟩
      refine ⟨hs, (closedShell_subset (shell_subset_closedShell hs)).1, ?_⟩
      simpa only [← mul_assoc, hσ, one_mul] using hc'
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).prod
    (hA.image _ (continuous_const.mul continuous_id).continuousOn)

/-- The shell meets both parts. -/
theorem nonempty_shell_inter (a : Bool) : (shell ∩ ballCover.part a).Nonempty := by
  have h : (((0 : ℝ), (0 : ℝ)), ((cond a 1 (-1) / 2 : ℝ) : ℂ) * Complex.I) ∈ shell := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    cases a <;> norm_num
  refine ⟨_, h, (closedShell_subset (shell_subset_closedShell h)).1, ?_⟩
  cases a <;> norm_num

variable {M : Type*} [TopologicalSpace M] {S B : Set M} (hB : IsOpen B)
  (h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥B) (hS : ∀ z, (h z : M) ∈ S ↔ z.1 2 = 0 ∧ z.1 3 = 0)

include hB hS in
/-- The ball less the disc is open. -/
theorem isOpen_diff_disc : IsOpen (B \ S) := by
  have e : B \ S = (fun z => (h z : M)) '' {z | ¬ (z.1 2 = 0 ∧ z.1 3 = 0)} := by
    ext m
    constructor
    · rintro ⟨hm, hm'⟩
      refine ⟨h.symm ⟨m, hm⟩, fun h0 => hm' ?_, by simp⟩
      simpa using (hS (h.symm ⟨m, hm⟩)).2 h0
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(h z).2, fun h' => hz ((hS z).1 h')⟩
  have hc : ∀ k : Fin 4, Continuous fun z : ↥(Metric.ball (0 : Coord 4) 1) => z.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  rw [e]
  exact (hB.isOpenEmbedding_subtypeVal.isOpenMap.comp h.isOpenMap) _
    ((isClosed_eq (hc 2) continuous_const).inter (isClosed_eq (hc 3) continuous_const)).isOpen_compl

/-- The ball less the disc. -/
def offDisc : TopologicalSpace.Opens M := ⟨B \ S, isOpen_diff_disc hB h hS⟩

/-- The coordinates of a point of the ball. -/
def ballCoord (m : offDisc hB h hS) : (ℝ × ℝ) × ℂ := toPlane (h.symm ⟨m, m.2.1⟩).1

/-- The coordinates are an embedding. -/
theorem isEmbedding_ballCoord : Topology.IsEmbedding (ballCoord hB h hS) :=
  toPlane.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.comp (h.symm.isEmbedding.comp
    (Topology.IsEmbedding.inclusion (show (offDisc hB h hS : Set M) ⊆ B from fun _ hm => hm.1))))

/-- The values of the coordinates. -/
theorem range_ballCoord : range (ballCoord hB h hS) = {p ∈ productBall | p.2 ≠ 0} := by
  ext p
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨?_, fun h0 => m.2.2 ?_⟩
    · rw [productBall, mem_preimage, ballCoord, Homeomorph.symm_apply_apply]
      exact (h.symm ⟨m, m.2.1⟩).2
    · have := (hS (h.symm ⟨m, m.2.1⟩)).2 ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
      simpa using this
  · rintro ⟨hp, h0⟩
    refine ⟨⟨h ⟨toPlane.symm p, hp⟩, (h _).2, fun h' => h0 ?_⟩, ?_⟩
    · exact Complex.ext ((hS _).1 h').1 ((hS _).1 h').2
    · simp [ballCoord]

/-- The ball less the disc is covered by two slit balls. -/
def discCover : SlitCover (((↑) : offDisc hB h hS → M) ⁻¹' (B \ S)) :=
  ballCover.preimage (isEmbedding_ballCoord hB h hS) (range_ballCoord hB h hS).superset (by
    rw [← range_ballCoord hB h hS, preimage_range]
    exact (eq_univ_of_forall fun m => m.2).symm)

/-- The shell in the ball. -/
def ballShell : Set M := (↑) '' (ballCoord hB h hS ⁻¹' shell)

/-- The shell in the ball is open. -/
theorem isOpen_ballShell : IsOpen (ballShell hB h hS) :=
  (offDisc hB h hS).isOpen.isOpenMap_subtype_val _
    (isOpen_shell.preimage (isEmbedding_ballCoord hB h hS).continuous)

/-- The points of the shell are coordinates. -/
theorem shell_subset_range : shell ⊆ range (ballCoord hB h hS) :=
  (shell_subset_closedShell.trans closedShell_subset).trans (range_ballCoord hB h hS).superset

/-- The shell in the ball is connected. -/
theorem isConnected_ballShell : IsConnected (ballShell hB h hS) := by
  have hs : IsConnected shell := by
    obtain ⟨p, hp, hp'⟩ := nonempty_shell_inter true
    have e : shell = shell ∩ ballCover.slit true ∪ shell ∩ ballCover.slit false := by
      rw [← inter_union_distrib_left, ballCover.union_slit, inter_eq_left.2
        (shell_subset_closedShell.trans closedShell_subset)]
    refine ⟨⟨p, hp⟩, e ▸ IsPreconnected.union p ⟨hp, ballCover.part_subset true true hp'⟩
      ⟨hp, ballCover.part_subset true false hp'⟩ (isPreconnected_shell_inter true)
        (isPreconnected_shell_inter false)⟩
  have := (isEmbedding_ballCoord hB h hS).isInducing
  refine IsConnected.image ⟨?_, ?_⟩ _ continuous_subtype_val.continuousOn
  · obtain ⟨p, hp⟩ := hs.1
    obtain ⟨m, rfl⟩ := shell_subset_range hB h hS hp
    exact ⟨m, hp⟩
  · rw [← this.isPreconnected_image, image_preimage_eq_of_subset (shell_subset_range hB h hS)]
    exact hs.2

/-- The closure of the shell in the ball is compact and avoids the disc. -/
theorem isCompact_closure_ballShell [T2Space M] :
    IsCompact (closure (ballShell hB h hS)) ∧ closure (ballShell hB h hS) ⊆ B \ S := by
  have hc : IsCompact (((↑) : offDisc hB h hS → M) '' (ballCoord hB h hS ⁻¹' closedShell)) :=
    (((isEmbedding_ballCoord hB h hS).isInducing.isCompact_preimage_iff
      (closedShell_subset.trans (range_ballCoord hB h hS).superset)).2
        isCompact_closedShell).image continuous_subtype_val
  have hsub := closure_minimal (image_mono (f := ((↑) : offDisc hB h hS → M))
    (preimage_mono (f := ballCoord hB h hS) shell_subset_closedShell)) hc.isClosed
  refine ⟨hc.of_isClosed_subset isClosed_closure hsub, hsub.trans ?_⟩
  rintro _ ⟨m, -, rfl⟩
  exact m.2

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- **The shell determines the lifts** over the ball less the disc. -/
theorem isCompatible_of_ballShell {L L' : SpinLift P (B \ S)}
    (hc : L.IsCompatible L' (ballShell hB h hS ∩ (B \ S)) fun _ _ => 1) :
    L.IsCompatible L' (B \ S) fun _ _ => 1 := by
  have hO : Disjoint (offDisc hB h hS : Set M) S := disjoint_left.2 fun _ hm => hm.2
  have e : (offDisc hB h hS : Set M) = B \ S := rfl
  have hφ := (isEmbedding_ballCoord hB h hS).isInducing
  have e' : ((↑) : offDisc hB h hS → M) ⁻¹' ballShell hB h hS = ballCoord hB h hS ⁻¹' shell :=
    preimage_image_eq _ Subtype.val_injective
  have hr := shell_subset_range hB h hS
  have key := (discCover hB h hS).isCompatible_of_subset (L := openLift hO L)
    (L' := openLift hO L') (X := ((↑) : offDisc hB h hS → M) ⁻¹' ballShell hB h hS)
    (fun a => ?_) (fun a => ?_) ?_
  · have := (isCompatible_openLift_iff (hO := hO) (T := B \ S) (τ := fun _ _ => 1)).1 key
    rwa [e, inter_self] at this
  · show IsPreconnected (_ ∩ ballCoord hB h hS ⁻¹' ballCover.slit a)
    rw [e', ← preimage_inter, ← hφ.isPreconnected_image, image_preimage_eq_of_subset
      (inter_subset_left.trans hr)]
    exact isPreconnected_shell_inter a
  · obtain ⟨p, hp, hp'⟩ := nonempty_shell_inter a
    obtain ⟨m, rfl⟩ := hr hp
    exact ⟨m, e'.superset hp, hp'⟩
  · have := (isCompatible_openLift_iff (hO := hO) (T := ballShell hB h hS ∩ (B \ S))
      (τ := fun _ _ => 1)).2 (by rwa [e, inter_assoc, inter_self])
    exact this

include h hB hS in
/-- **At most two lifts** over the ball less the disc: of three lifts two are isomorphic. -/
theorem isCompatible_or_of_ball (L L' L'' : SpinLift P (B \ S)) :
    (L.IsCompatible L' (B \ S) fun _ _ => 1) ∨ (L'.IsCompatible L'' (B \ S) fun _ _ => 1) ∨
      L.IsCompatible L'' (B \ S) fun _ _ => 1 := by
  have hO : Disjoint (offDisc hB h hS : Set M) S := disjoint_left.2 fun _ hm => hm.2
  have e : ∀ K K' : SpinLift P (B \ S), ((openLift hO K).IsCompatible (openLift hO K')
      (((↑) : offDisc hB h hS → M) ⁻¹' (B \ S)) fun _ _ => 1) →
        K.IsCompatible K' (B \ S) fun _ _ => 1 := fun K K' hK => by
    have := (isCompatible_openLift_iff (hO := hO) (T := B \ S) (τ := fun _ _ => 1)).1 hK
    rwa [show (offDisc hB h hS : Set M) = B \ S from rfl, inter_self] at this
  exact ((discCover hB h hS).isCompatible_or (openLift hO L) (openLift hO L')
    (openLift hO L'')).imp (e _ _) (Or.imp (e _ _) (e _ _))

end FurtherTheorems.DottedFoams

end
