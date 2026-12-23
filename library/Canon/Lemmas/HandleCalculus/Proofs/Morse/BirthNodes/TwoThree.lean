/-
The tube of the new zero of index two in the level below a birth of indices two and three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree.Moves

/-!
# The tube of a birth of indices two and three

The side of the box at the new zero of index two, followed backwards, crosses the level
`flat = -100000` of the chart in the tube `(s, w) ↦ (f exp(i s), v.im / (3200 f))`, `v = squash w`,
of the coordinates of that level, with `f (s, v)` a twentieth of the radius reached.  As the sides
are immersed, `f` is strictly monotone along the real direction of `v`, so the tube is made by
moves.

## Main results

* `HandleCalculus.Cerf.exists_tube_twoThree`: the box, its tube, and the birth and the isotopies
  making the tube.
-/

noncomputable section

open Set Filter Metric Function Real Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The points of the side of the box in the model. -/
theorem saddlePoint_side {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1) :
    radSq (saddlePoint q) = 1 ∧ saddlePoint q 0 ∈ Icc (0 : ℝ) 2 ∧ |saddlePoint q 3| ≤ 1 := by
  have hu := saddleAxis_mem
    (((Complex.abs_re_le_norm q.2).trans_lt h2).trans one_lt_two)
  have hv := abs_le.1 ((Complex.abs_im_le_norm q.2).trans h2.le)
  refine ⟨?_, ?_, ?_⟩
  · have e := Complex.sq_norm q.1
    rw [h1, Complex.normSq_apply] at e
    simp [radSq, saddlePoint]
    linarith
  · simp only [saddlePoint, PiLp.toLp_apply, Matrix.cons_val_zero, mem_Icc]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simp only [saddlePoint, abs_le]
    constructor <;> simp <;> linarith

/-- The squared length of the coordinates of negative sign of a point of the box. -/
theorem radSq_saddlePoint (q : ℂ × ℂ) : radSq (saddlePoint q) = ‖q.1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [radSq, saddlePoint]
  ring

end BirthModel

namespace Cerf

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The box at the new zero of index two. -/
def saddleBox (ψ : OpenPartialHomeomorph M (BirthModel.Space 3)) (q : ℂ × ℂ) : M :=
  ψ.symm (BirthModel.saddlePoint q)

variable [T2Space M] {Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ} {α : ℝ}
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}
  (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ht : closedBall 0 128 ⊆ ψ.target)
  (hα : 0 < α)
  (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
  (hφ : IsFlowOf φ Y)
  (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
    differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 2) (ψ x))
  (hh : IsFlowCut Y h) (hcut : ∀ x ∈ ψ.source, h x = α * (flat (morseSign 2) (ψ x) + 100000))

include ht in
omit [IsManifold (𝓡 4) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M] in
theorem saddleBox_mem {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    saddleBox ψ q ∈ ψ.source ∧ ψ (saddleBox ψ q) = BirthModel.saddlePoint q :=
  have hm : BirthModel.saddlePoint q ∈ ψ.target :=
    ht (mem_closedBall_zero_iff.2 ((norm_saddlePoint_le hq).trans (by norm_num)))
  ⟨ψ.map_target hm, ψ.right_inv hm⟩

include hψ ht hα hφ hread hh hcut

/-- The crossing of the orbit of a point of the side. -/
theorem exists_side_crossing {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1) :
    ∃ τ, 0 ≤ τ ∧ h (φ (-τ) (saddleBox ψ q)) = 0 ∧
      saddleBox ψ q ∈ IsFlowCut.crossed φ h ∧
      crossPoint φ h (saddleBox ψ q) = φ (-τ) (saddleBox ψ q) ∧
      ∀ σ ∈ Icc 0 τ, φ (-σ) (saddleBox ψ q) ∈ ψ.source ∧
        ‖ψ (φ (-σ) (saddleBox ψ q))‖ ≤ 110 := by
  obtain ⟨hx, e⟩ := saddleBox_mem ht (ψ := ψ) (q := q)
    ⟨h1.trans_lt one_lt_two, h2.trans one_lt_two⟩
  obtain ⟨hr, hu, hv⟩ := saddlePoint_side h1 h2
  rw [← e] at hr hu hv
  obtain ⟨τ, hτ, hτ0, hin⟩ := exists_back_crossing hψ hφ hread ht hh.contMDiff.continuous hα
    hcut hx hr hu hv
  obtain ⟨hc, hp⟩ := crossPoint_eq_of_flow_eq hh hφ rfl hτ0
  exact ⟨τ, hτ, hτ0, hc, hp, hin⟩

/-- The coordinates of the crossing. -/
theorem sideTube_mem {s : ℝ} {w : ℂ} :
    sideTube φ h (saddleBox ψ) (s, w) ∈ ψ.source ∧
    1 ≤ radSq (ψ (sideTube φ h (saddleBox ψ) (s, w))) ∧
    radSq (ψ (sideTube φ h (saddleBox ψ) (s, w))) ≤ 3025 ∧
    levelTube ψ (fun p => √(radSq (ψ (sideTube φ h (saddleBox ψ) p))) / 20)
      (fun p => (squash p.2).im *
        (1 / (3200 * (√(radSq (ψ (sideTube φ h (saddleBox ψ) p))) / 20)))) (s, w) =
      sideTube φ h (saddleBox ψ) (s, w) := by
  have hn := norm_boxSide_fst (s, w)
  have hw := norm_squash_lt_one w
  obtain ⟨τ, hτ, hτ0, -, hp, hin⟩ :=
    exists_side_crossing hψ ht hα hφ hread hh hcut (q := boxSide (s, w)) hn hw
  obtain ⟨-, e⟩ := saddleBox_mem ht (ψ := ψ) (boxSide_mem_boxDomain (s, w))
  obtain ⟨hr, hu, -⟩ := saddlePoint_side (q := boxSide (s, w)) hn hw
  rw [← e] at hr hu
  obtain ⟨-, hinv⟩ := back_invariants hψ hφ hread hin hr hu.2
  obtain ⟨-, h1, h2, e1, e2, e3⟩ := hinv τ (right_mem_Icc.2 hτ)
  obtain ⟨hsrc, -⟩ := hin τ (right_mem_Icc.2 hτ)
  have eT : sideTube φ h (saddleBox ψ) (s, w) = φ (-τ) (saddleBox ψ (boxSide (s, w))) := hp
  rw [eT]
  refine ⟨hsrc, h1, h2, ?_⟩
  set P := ψ (φ (-τ) (saddleBox ψ (boxSide (s, w))))
  have hflat : flat (morseSign 2) P = -100000 := by
    have := hcut _ hsrc
    rw [hτ0] at this
    have := (mul_eq_zero.1 this.symm).resolve_left hα.ne'
    linarith
  have hR : 0 < √(radSq P) := Real.sqrt_pos.2 (one_pos.trans_le h1)
  have hη : polarPair (fun p => √(radSq (ψ (sideTube φ h (saddleBox ψ) p))) / 20)
      (fun p => (squash p.2).im *
        (1 / (3200 * (√(radSq (ψ (sideTube φ h (saddleBox ψ) p))) / 20)))) (s, w) =
      levelCoord P := by
    rw [e] at e1 e2 e3
    have f1 : BirthModel.saddlePoint (boxSide (s, w)) 1 = Real.cos s := by
      simp [BirthModel.saddlePoint, boxSide, Complex.exp_ofReal_mul_I_re]
    have f2 : BirthModel.saddlePoint (boxSide (s, w)) 2 = Real.sin s := by
      simp [BirthModel.saddlePoint, boxSide, Complex.exp_ofReal_mul_I_im]
    have f3 : BirthModel.saddlePoint (boxSide (s, w)) 3 = (squash w).im / 8 := by
      simp [BirthModel.saddlePoint, boxSide]
    rw [f1] at e1
    rw [f2] at e2
    rw [f3] at e3
    simp only [polarPair, levelCoord, eT]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, e1]
      ring
    · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, e2]
      ring
    · show _ * (1 / (3200 * (√(radSq P) / 20))) = _
      rw [show (squash w).im = 8 * (√(radSq P) * P 3) by linarith]
      field_simp
      ring
  rw [levelTube, hη, levelPoint_levelCoord hflat, ψ.left_inv hsrc]

include hY

/-- Two points of the side on one orbit are equal. -/
theorem side_once {q q' : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1) (h1' : ‖q'.1‖ = 1)
    (h2' : ‖q'.2‖ < 1) {t : ℝ} (e : φ t (saddleBox ψ q) = saddleBox ψ q') : q = q' := by
  suffices H : ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      ∀ t, 0 < t → φ t (saddleBox ψ q) ≠ saddleBox ψ q' by
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · exact absurd (by rw [← e, hφ.neg_apply]) (H q' q h1' h2' h1 h2 (-t) (neg_pos.2 ht0))
    · rw [hφ.map_zero] at e
      exact (isFlowBox_saddlePoint hψ ht hY hφ hread).injOn
        ⟨h1.trans_lt one_lt_two, h2.trans one_lt_two⟩
        ⟨h1'.trans_lt one_lt_two, h2'.trans one_lt_two⟩ e
    · exact absurd e (H q q' h1 h2 h1' h2' t ht0)
  clear! q q' t
  intro q q' h1 h2 h1' h2' t ht0 e
  have hq' : q' ∈ boxDomain := ⟨h1'.trans_lt one_lt_two, h2'.trans one_lt_two⟩
  obtain ⟨hx, ex⟩ := saddleBox_mem ht (ψ := ψ) (q := q)
    ⟨h1.trans_lt one_lt_two, h2.trans one_lt_two⟩
  obtain ⟨-, ex'⟩ := saddleBox_mem ht (ψ := ψ) hq'
  obtain ⟨τ, hτ, hτ0, -, -, hin⟩ :=
    exists_side_crossing hψ ht hα hφ hread hh hcut h1' h2'
  obtain ⟨hr, hu, -⟩ := saddlePoint_side h1' h2'
  rw [← ex'] at hr hu
  have eback : φ (-t) (saddleBox ψ q') = saddleBox ψ q := by rw [← e, hφ.neg_apply]
  have htτ : t ≤ τ := by
    by_contra! hlt
    have h3 := hh.pos_of_lt hφ (x := saddleBox ψ q) (s := 0) (t := t - τ) (by
      rw [hφ.map_zero, hcut _ hx, ex, flat_two]
      obtain ⟨hr, hu, -⟩ := saddlePoint_side h1 h2
      rw [hr]
      exact mul_nonneg hα.le (by
        linarith [pow_nonneg hu.1 3, hu.1, sq_nonneg (BirthModel.saddlePoint q 3)])) (sub_pos.2 hlt)
    rw [show t - τ = -τ + t by ring, hφ.map_add, e, hτ0] at h3
    exact h3.false
  obtain ⟨hmono, -⟩ := back_invariants hψ hφ hread hin hr hu.2
  have h2pos : 0 < Real.log 2 / 2 := by positivity
  set σ := min t (Real.log 2 / 2)
  have hσ : 0 < σ := lt_min ht0 h2pos
  have hexp : Real.exp σ < 2 := by
    rw [← Real.exp_log two_pos]
    exact Real.exp_lt_exp.2 ((min_le_right _ _).trans_lt (by linarith))
  have hbox : boxFlow (-σ) q' ∈ boxDomain := by
    simp only [boxFlow_apply, boxDomain, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, Real.abs_exp,
      neg_neg, h1', mul_one]
    refine ⟨hexp, ?_⟩
    have : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [norm_nonneg q'.2, h2']
  have hfl : φ (-σ) (saddleBox ψ q') = saddleBox ψ (boxFlow (-σ) q') :=
    (isFlowBox_saddlePoint hψ ht hY hφ hread).flow_eq q' hq' (-σ) hbox
  have hle := hmono ⟨hσ.le, (min_le_left _ _).trans htτ⟩ ⟨ht0.le, htτ⟩ (min_le_left _ _)
  simp only [hfl, eback, ex, (saddleBox_mem ht hbox).2] at hle
  rw [(saddlePoint_side h1 h2).1, radSq_saddlePoint, boxFlow_apply, neg_neg, norm_smul,
    Real.norm_eq_abs, Real.abs_exp, h1', mul_one] at hle
  nlinarith [Real.add_one_le_exp σ]

end Cerf

namespace Cerf

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- In the chart of a birth of indices two and three the new zero of index two has a box whose
sides cross the level `flat = -100000` in a tube in the chart, and any node with this cut and
without tubes in the chart gets this further tube by moves. -/
theorem exists_tube_twoThree [T2Space M] {G G' : M → ℝ} {Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {h : M → ℝ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}
    (hb : IsBirth G G' 2 a c ψ)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ Y)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 2) (ψ x))
    (hh : IsFlowCut Y h)
    (hcut : ∀ x ∈ ψ.source, h x = a * (flat (morseSign 2) (ψ x) + 100000)) :
    ∃ (c₂ : ℂ × ℂ → M) (T : ℝ × ℂ → M), IsFlowBox φ c₂ ∧ c₂ 0 = ψ.symm (axisPoint 3 1) ∧
      c₂ '' boxDomain ⊆ ψ.source ∧
      (∀ s w, ∃ t, φ t (c₂ ((Circle.exp s : ℂ), squash w)) = T (s, w)) ∧
      (∀ p, T p ∈ ψ.source) ∧ IsTubeSystem {x | h x = 0} (fun _ : Fin 1 => T) ∧
      ∀ N : Node M, N.IsRegular → N.cut = h → (∀ i p, N.tube i p ∉ ψ.source) →
        ∃ A, N.IsMove A ∧ N.IsBirthTwoThree A ∧
          Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A
            (N.extend h fun _ : Fin 1 => T) := by
  have hψ := hb.mem_atlas
  have ht := hb.closedBall_subset
  have ha := hb.scale_pos
  have hbox : IsFlowBox φ (saddleBox ψ) := isFlowBox_saddlePoint hψ ht hY hφ hread
  set T := sideTube φ h (saddleBox ψ)
  have hmem := fun p : ℝ × ℂ => sideTube_mem hψ ht ha hφ hread hh hcut (s := p.1) (w := p.2)
  have hsys : IsTubeSystem {x | h x = 0} (fun _ : Fin 1 => T) :=
    isTubeSystem_sideTube hh hφ (fun _ => hbox) (fun _ q h1 h2 =>
      (exists_side_crossing hψ ht ha hφ hread hh hcut h1 h2).choose_spec.2.2.1)
      fun i j q q' h1 h2 h1' h2' t e =>
        ⟨Subsingleton.elim i j, side_once hψ ht ha hY hφ hread hh hcut h1 h2 h1' h2' e⟩
  refine ⟨saddleBox ψ, T, hbox, by rw [saddleBox, saddlePoint_zero], ?_, fun s w => ⟨_, rfl⟩,
    fun p => (hmem p).1, hsys, fun N hN hNh hoff => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (saddleBox_mem ht hq).1
  set R : ℝ × ℂ → ℝ := fun p => √(radSq (ψ (T p))) / 20
  have hT : T = levelTube ψ R (fun p => (squash p.2).im * (1 / (3200 * R p))) :=
    funext fun p => ((hmem p).2.2.2).symm
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := by
    have h' := hsys.contMDiff 0
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
  have hRs : ContDiff ℝ ∞ R := by
    refine contMDiff_iff_contDiff.1 fun p => ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (fun p => ψ (T p)) p :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds (hmem p).1)).comp p (hTs p)
    have h2 : ∀ i, ContDiffAt ℝ ∞ (fun p => ψ (T p) i) p := fun i =>
      (EuclideanSpace.proj i : BirthModel.Space 3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        (contMDiffAt_iff_contDiffAt.1 h1)
    have h3 : ContDiffAt ℝ ∞ (fun p => radSq (ψ (T p))) p := ((h2 1).pow 2).add ((h2 2).pow 2)
    exact contMDiffAt_iff_contDiffAt.2
      ((h3.sqrt (one_pos.trans_le (hmem p).2.1).ne').div_const 20)
  have hRb : ∀ p, 1 / 20 ≤ R p ∧ R p < 4 := fun p => by
    have h1 : 1 ≤ √(radSq (ψ (T p))) := Real.one_le_sqrt.2 (hmem p).2.1
    have h2 : √(radSq (ψ (T p))) ≤ 55 := Real.sqrt_le_iff.2
      ⟨by norm_num, by linarith [(hmem p).2.2.1]⟩
    simp only [R]
    constructor <;> linarith
  set f : ℝ × ℂ → ℝ := fun z => R (z.1, unsquash z.2)
  have hfR : ∀ p, f (discPoint p) = R p := fun p => by simp [f, discPoint]
  have hfs : ContDiffOn ℝ ∞ f discDomain := fun z hz =>
    (hRs.contDiffAt.comp z (contDiffAt_fst.prodMk
      ((contDiffAt_unsquash (mem_ball_zero_iff.1 hz.2)).comp z contDiffAt_snd))).contDiffWithinAt
  have hmono : ∀ z ∈ discDomain, fderiv ℝ f z (0, 1) ≠ 0 := fun z hz h0 => by
    obtain ⟨p, rfl⟩ : ∃ p, discPoint p = z :=
      ⟨(z.1, unsquash z.2), Prod.ext rfl (squash_unsquash (mem_ball_zero_iff.1 hz.2))⟩
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ squash p.2).toLinearMap)).1 (fderiv_squash_injective p.2) 1
    have hBs : ContDiff ℝ ∞ fun p => (squash p.2).im * (1 / (3200 * R p)) :=
      (Complex.imCLM.contDiff.comp (contDiff_squash.comp contDiff_snd)).mul
        (contDiff_const.div (contDiff_const.mul hRs) fun p =>
          mul_ne_zero (by norm_num) (by linarith [(hRb p).1]))
    have hab : ∀ p, 0 < R p ∧ R p < 4 ∧ |(squash p.2).im * (1 / (3200 * R p))| < 1 := fun p => by
      obtain ⟨h1, h2⟩ := hRb p
      have hk : 0 < 1 / (3200 * R p) ∧ 1 / (3200 * R p) ≤ 1 := by
        refine ⟨one_div_pos.2 (by linarith), ?_⟩
        rw [div_le_one (by linarith)]
        linarith
      refine ⟨by linarith, h2, ?_⟩
      rw [abs_mul, abs_of_pos hk.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hk.2).trans_lt
        ((Complex.abs_im_le_norm _).trans_lt (norm_squash_lt_one p.2))
    have hinj := fderiv_polarPair_injective_of_mfderiv hψ ht hRs hBs hab (p := p)
      (hT ▸ hsys.mfderiv_injective 0 p)
    have hA : HasFDerivAt R ((fderiv ℝ f (discPoint p)).comp (fderiv ℝ discPoint p)) p := by
      have h' := ((hfs.contDiffAt (isOpen_discDomain.mem_nhds (discPoint_mem p))).differentiableAt
        (by simp)).hasFDerivAt.comp p
        (contDiff_discPoint.differentiable (by simp) p).hasFDerivAt
      rwa [show f ∘ discPoint = R from funext hfR] at h'
    have hI : HasFDerivAt (fun p : ℝ × ℂ => (squash p.2).im)
        (Complex.imCLM.comp ((fderiv ℝ squash p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      Complex.imCLM.hasFDerivAt.comp p
        ((contDiff_squash.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have hK : HasFDerivAt (fun p => 1 / (3200 * R p)) _ p :=
      ((((hasDerivAt_id (R p)).const_mul 3200).fun_inv (x := R p)
        (by simp; linarith [(hRb p).1])).comp_hasFDerivAt p hA).congr_of_eventuallyEq
        (Eventually.of_forall fun p => one_div _)
    have hB : HasFDerivAt (fun p => (squash p.2).im * (1 / (3200 * R p))) _ p := hI.mul hK
    have e0 : fderiv ℝ (polarPair R fun p => (squash p.2).im * (1 / (3200 * R p))) p (0, w) =
        0 := by
      rw [fderiv_polarPair_apply hRs hBs, hA.fderiv, hB.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fderiv_discPoint_apply,
        ContinuousLinearMap.coe_snd', Complex.imCLM_apply, smul_eq_mul]
      rw [show fderiv ℝ squash p.2 w = 1 from hw, h0]
      simp
    have := hinj (e0.trans (map_zero _).symm)
    rw [Prod.mk_eq_zero] at this
    rw [this.2, map_zero] at hw
    exact zero_ne_one hw
  have hfper : ∀ s, ∀ v ∈ ball (0 : ℂ) 1, f (s + 2 * π, v) = f (s, v) := fun s v _ => by
    simp only [f, R, hsys.periodic 0 s (unsquash v)]
  have key := exists_birth_discTube hψ ht hcut hN hNh hoff hfs (fun z hz => hRb _) hfper hmono
  simp only [discPair, hfR] at key
  rwa [← hT] at key

end Cerf

end HandleCalculus

end
