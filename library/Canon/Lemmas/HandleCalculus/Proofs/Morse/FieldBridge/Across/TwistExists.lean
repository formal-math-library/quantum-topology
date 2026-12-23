/-
Twisted families at normalised crossings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Bands
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Shift
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Transition
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Twist

/-!
# A twisted family at every crossing

The transition in stretched coordinates, cut off to a small displacement, the two shifts along
graphs and the straightening of the tube of the end are stacked in the band below the end of a
crossing.  The stretch is chosen before the radius of the side, and the scale last.

## Main results

* `HandleCalculus.Cerf.IsCrossing.exists_cone`: the axis of the start in stretched coordinates;
* `HandleCalculus.Cerf.IsCrossing.exists_isTwist`: the twisted family.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The stretched coordinates as a linear map. -/
def crossingChartCLM (σ ν N δ : ℝ) : ℂ × ℝ →L[ℝ] ℝ × ℂ :=
  (δ • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      (σ * N) • ContinuousLinearMap.snd ℝ ℂ ℝ)).prod
    (δ • (Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (((ν * N : ℝ) : ℂ) * Complex.I)))

/-- The linear map is the chart of a crossing. -/
theorem crossingChartCLM_apply (σ ν N δ : ℝ) (q : ℂ × ℝ) :
    crossingChartCLM σ ν N δ q = crossingChart σ ν N δ q := by
  refine Prod.ext (by simp [crossingChartCLM, crossingChart]; ring) ?_
  simp [crossingChartCLM, crossingChart, Complex.real_smul]
  ring

/-- With nonzero scales the chart is injective. -/
theorem injective_crossingChartCLM {σ ν N δ : ℝ} (hν : ν ≠ 0) (hN : N ≠ 0) (hδ : δ ≠ 0) :
    Injective (crossingChartCLM σ ν N δ) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  rw [crossingChartCLM_apply, crossingChart, Prod.mk_eq_zero] at hq
  obtain ⟨h1, h2⟩ := hq
  simp only [mul_eq_zero, Complex.ofReal_eq_zero, hδ, false_or] at h1 h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp [hν, hN] at h3 h4
  exact Prod.ext (Complex.ext (by simpa [h4] using h1) h3) h4

/-- The size of the stretched coordinates. -/
theorem norm_crossingChart_le {σ ν N δ : ℝ} (hν : 0 < ν) (hN : 0 < N) (hδ : 0 < δ) (q : ℂ × ℝ) :
    ‖crossingChart σ ν N δ q‖ ≤ δ * (1 + (|σ| + ν) * N) * (‖q.1‖ + |q.2|) := by
  rw [Prod.norm_def, crossingChart, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have h1 := Complex.abs_re_le_norm q.1
  have h2 := Complex.abs_im_le_norm q.1
  have h3 : 0 ≤ (|σ| + ν) * N * ‖q.1‖ := by positivity
  have h4 : ‖(q.1.im : ℂ) + ν * N * q.2 * Complex.I‖ ≤ |q.1.im| + ν * N * |q.2| := by
    refine (norm_add_le _ _).trans_eq ?_
    simp [abs_of_pos hν, abs_of_pos hN]
  have h5 : |q.1.re + σ * N * q.2| ≤ |q.1.re| + |σ| * N * |q.2| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos hN]
  rw [mul_assoc δ]
  refine max_le ?_ ?_ <;> refine mul_le_mul_of_nonneg_left ?_ hδ.le <;>
    nlinarith [abs_nonneg q.2, abs_nonneg σ, mul_nonneg hN.le (abs_nonneg q.2),
      mul_nonneg (mul_nonneg hν.le hN.le) (abs_nonneg q.2),
      mul_nonneg (mul_nonneg (abs_nonneg σ) hN.le) (abs_nonneg q.2)]

/-- The box which carries the moves. -/
def moveBox (d L : ℝ) : Set (ℂ × ℝ) :=
  {q | |q.1.re| ≤ 2 / d ∧ |q.1.im| ≤ 2 * L ∧ |q.2| ≤ 2 * L}

/-- The box of the move is compact. -/
theorem isCompact_moveBox {d : ℝ} (hd : 0 < d) (L : ℝ) : IsCompact (moveBox d L) := by
  refine (isCompact_closedBall (0 : ℂ × ℝ) (2 / d + 2 * L)).of_isClosed_subset ?_ fun q hq => ?_
  · exact (isClosed_le (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isClosed_le (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  · obtain ⟨e1, e2, e3⟩ := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith), ?_⟩
    linarith [div_pos two_pos hd]

/-- Off the box the moves are the identity. -/
theorem notMem_moveBox {d L : ℝ} {q : ℂ × ℝ} (hq : q ∉ moveBox d L) :
    2 / d < |q.1.re| ∨ 2 * L < |q.1.im| ∨ 2 * L < |q.2| := by
  by_contra h
  simp only [not_or, not_lt] at h
  exact hq h

/-- At a small scale the box lies in the chart. -/
theorem moveBox_subset {σ ν N δ L r : ℝ} (hν : 0 < ν) (hN : 0 < N) (hδ : 0 < δ)
    (h1 : δ * (|σ| * N * (2 * L)) < 1) (h2 : δ * ((1 + ν * N) * (2 * L)) < r) :
    moveBox δ L ⊆
      {q | |(crossingChart σ ν N δ q).1| < 3 ∧ ‖(crossingChart σ ν N δ q).2‖ < r} := by
  rintro q ⟨e1, e2, e3⟩
  refine ⟨?_, ?_⟩
  · show |δ * (q.1.re + σ * N * q.2)| < 3
    have hx : δ * |q.1.re| ≤ 2 := by
      rw [mul_comm]; exact (le_div_iff₀ hδ).1 e1
    have hy : δ * |σ * N * q.2| ≤ δ * (|σ| * N * (2 * L)) := by
      rw [abs_mul, abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (by positivity)) hδ.le
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |q.1.re + σ * N * q.2| ≤ δ * |q.1.re| + δ * |σ * N * q.2| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hδ.le
      _ < 3 := by linarith
  · show ‖(δ : ℂ) * ((q.1.im : ℂ) + ν * N * q.2 * Complex.I)‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) h2
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos hν, abs_of_pos hN]
    linarith [mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ ν * N)]

/-- **The straightening of a map close to the identity**: the inverses of the stages towards its
cut-off. -/
theorem exists_untwist : ∃ (K : Set (ℂ × ℝ)) (ε : ℝ), 0 < ε ∧ IsCompact K ∧
    ∀ Gn : ℂ × ℝ → ℂ × ℝ, (∀ q ∈ K, ContDiffAt ℝ ∞ Gn q ∧ ‖Gn q - q‖ ≤ ε ∧
      ‖fderiv ℝ Gn q - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ ε) → Gn 0 = 0 →
    ∃ (H : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ) (G' : ℂ × ℝ → ℂ × ℝ),
      ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => (H q.1).symm q.2) ∧
      (∀ s u, u = H s u + Real.smoothTransition s • G' (H s u)) ∧
      (∀ s q, G' q = 0 → H s q = q) ∧ (∀ q ∉ K, G' q = 0) ∧
      (∀ q, ‖G' q‖ ≤ 1 / 4) ∧ (∀ q, ‖G' q‖ ≤ 1 / 4 * ‖q‖) ∧
      ∀ q, ‖q‖ ≤ 20 → G' q = Gn q - q := by
  obtain ⟨A, K, hA, hK, -, -, hcut⟩ := exists_cutoff_small (E := ℂ × ℝ)
    (isCompact_closedBall 0 20) (isOpen_ball (x := 0) (ε := 24))
    (closedBall_subset_ball (by norm_num))
  set ε := min (1 / (4 * A)) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  refine ⟨K, ε, hε, hK, fun Gn hGn hGn0 => ?_⟩
  have hAε : A * ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * A)) (1 / 4)) hA.le
    rwa [show A * (1 / (4 * A)) = 1 / 4 by field_simp] at this
  obtain ⟨G', hs, hout, heq, hb, hd⟩ := hcut (fun q => Gn q - q) ε
    (fun x hx => (hGn x hx).1.sub contDiffAt_id) (fun x hx => (hGn x hx).2.1) (fun x hx => by
      rw [fderiv_fun_sub ((hGn x hx).1.differentiableAt (by simp)) differentiableAt_fun_id,
        fderiv_fun_id]
      exact (hGn x hx).2.2) hε.le
  have hball : ∀ q : ℂ × ℝ, ‖q‖ ≤ 20 → G' q = Gn q - q := fun q hq =>
    (eventually_nhdsSet_iff_forall.1 heq q (mem_closedBall_zero_iff.2 hq)).self_of_nhds
  have hsI : ∀ s, |Real.smoothTransition s| ≤ 1 := fun s =>
    (abs_of_nonneg (Real.smoothTransition.nonneg s)).trans_le (Real.smoothTransition.le_one s)
  have hbij := fun s => bijective_add_smul hs (fun x => (hd x).trans (by linarith)) (hsI s)
  obtain ⟨Φ, hΦ, hΦ', hΦe⟩ := exists_isotopy_of_bijective
    (F := fun q : ℝ × ℂ × ℝ => q.2 + Real.smoothTransition q.1 • G' q.2)
    (contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hs.comp contDiff_snd))) (fun s => (hbij s).1) fun s => (hbij s).2
  refine ⟨fun s => (Φ s).symm, G', hΦ', hΦ, fun s u => ?_, fun s q hq => ?_, hout,
    fun q => (hb q).trans (min_le_right _ _), fun q => ?_, hball⟩
  · rw [← hΦe s ((Φ s).symm u)]
    exact ((Φ s).apply_symm_apply u).symm
  · have e : Φ s q = q := by rw [hΦe, hq, smul_zero, add_zero]
    show (Φ s).symm q = q
    conv_lhs => rw [← e]
    exact (Φ s).symm_apply_apply q
  · have h0 : G' 0 = 0 := by rw [hball 0 (by simp), hGn0, sub_zero]
    simpa [h0] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hs.differentiable (by simp) z) (fun z _ => (hd z).trans hAε) (mem_univ 0)
      (mem_univ q)

/-- A point over which the straightened map is on the axis comes from over the axis. -/
theorem fst_eq_zero_of_cone {H G' : ℂ × ℝ → ℂ × ℝ} {τ : ℝ} (hτ : |τ| ≤ 1) {u : ℂ × ℝ}
    (hu : u = H u + τ • G' (H u)) (hb : ∀ q, ‖G' q‖ ≤ 1 / 4) (hlip : ∀ q, ‖G' q‖ ≤ 1 / 4 * ‖q‖)
    (hcone : ‖(H u).1‖ ≤ |(H u).2| / 2)
    (hG : ‖H u‖ ≤ 20 → (G' (H u)).1 = -(H u).1) (h : u.2 = 0 ∨ τ = 1 ∧ |u.2| ≤ 2) :
    u.1 = 0 := by
  set w := H u
  have h5 : u.2 = w.2 + τ * (G' w).2 := by
    have := congrArg Prod.snd hu
    simpa using this
  have h6 : |τ * (G' w).2| ≤ ‖G' w‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ).trans (norm_snd_le (G' w))
  have hu2 : |u.2| ≤ 2 := by
    rcases h with h | h
    · simp [h]
    · exact h.2
  have hw2 : |w.2| ≤ 3 := by
    have := abs_sub u.2 (τ * (G' w).2)
    rw [show u.2 - τ * (G' w).2 = w.2 by linarith] at this
    linarith [hb w]
  have hG1 := hG (by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    constructor <;> linarith)
  have hu1 : u.1 = (1 - τ) • w.1 := by
    conv_lhs => rw [hu]
    rw [Prod.fst_add, Prod.smul_fst, hG1, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
  rcases h with h | ⟨rfl, -⟩
  · have hw0 : ‖w‖ ≤ 1 / 4 * ‖w‖ := by
      refine le_trans ?_ (hlip w)
      rw [Prod.norm_def w]
      refine max_le ?_ ?_
      · rw [show ‖w.1‖ = ‖(G' w).1‖ by rw [hG1, norm_neg]]
        exact norm_fst_le _
      · rw [Real.norm_eq_abs, show w.2 = -(τ * (G' w).2) by linarith, abs_neg]
        exact h6
    rw [hu1, norm_le_zero_iff.1 (by linarith [norm_nonneg w] : ‖w‖ ≤ 0), Prod.fst_zero,
      smul_zero]
  · rw [hu1, sub_self, zero_smul]

/-- The normalised transition read in the tube of the start is the meridian region. -/
theorem meridianMap_normalised {α : Type*} (T : ℝ × ℂ → α) {r κ N δ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hN : 0 < N) (hδ : 0 < δ) (p : ℝ × ℂ) (hp : ‖p.2‖ < r) :
    meridianMap T 0 1 ((δ * κ / r : ℝ) : ℂ) (δ * N)
        ((δ * κ / r)⁻¹ • unsquash (r⁻¹ • p.2), p.1 / (δ * N)) =
      T (p.2.arg, unsquash ((r⁻¹ * ‖p.2‖) • (Circle.exp p.1 : ℂ))) := by
  set f := (Real.sqrt (1 - ‖r⁻¹ • p.2‖ ^ 2))⁻¹
  have hlt : ‖r⁻¹ • p.2‖ < 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    exact hp
  have hfpos : 0 < f := inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (r⁻¹ • p.2)]))
  have hn : ‖(r⁻¹ * ‖p.2‖) • (Circle.exp p.1 : ℂ)‖ = ‖r⁻¹ • p.2‖ := by
    rw [norm_smul, norm_smul, norm_mul, norm_norm, Circle.norm_coe, mul_one]
  have e1 : (δ * κ / r)⁻¹ • unsquash (r⁻¹ • p.2) =
      (((δ * κ / r)⁻¹ * (f * r⁻¹) : ℝ) : ℂ) * p.2 := by
    rw [unsquash, smul_smul, smul_smul, ← Complex.real_smul, mul_assoc]
  have hpos : 0 < (δ * κ / r)⁻¹ * (f * r⁻¹) := by positivity
  simp only [meridianMap, e1, Complex.arg_real_mul _ hpos, zero_add, one_mul]
  refine congrArg (fun w => T (p.2.arg, w)) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    show δ * N * (p.1 / (δ * N)) = p.1 by field_simp, ← Circle.coe_exp, ← mul_assoc,
    ← Complex.ofReal_mul, unsquash, hn, smul_smul, Complex.real_smul]
  congr 2
  simp only [f]
  field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M}
  {u₀ : ℝ} {l k : Fin m} {v v' : ℝ} {G : ℝ × ℂ → ℝ × ℂ}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 4) ∞ M] in
/-- A chart of a side, read in stretched coordinates. -/
theorem exists_sideChart {φ : ℝ → M → M} {h : M → ℝ} {d : ℂ × ℂ → M} {r : ℝ}
    (hr : ∀ q : ℝ × ℂ, ‖q.2‖ < r → d ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed φ h)
    (hchart : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (sidePoint φ h d) {q | |q.1| < 3 ∧ ‖q.2‖ < r})
    (hinj : InjOn (sidePoint φ h d) {q | q.1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖q.2‖ < r})
    (himm : ∀ q : ℝ × ℂ, |q.1| < 3 → ‖q.2‖ < r →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (sidePoint φ h d) q))
    {σ ν N δ : ℝ} (hν : ν ≠ 0) (hN : N ≠ 0) (hδ : δ ≠ 0) :
    IsOpen {q | |(crossingChart σ ν N δ q).1| < 3 ∧ ‖(crossingChart σ ν N δ q).2‖ < r} ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (fun q => sidePoint φ h d (crossingChart σ ν N δ q))
        {q | |(crossingChart σ ν N δ q).1| < 3 ∧ ‖(crossingChart σ ν N δ q).2‖ < r} ∧
      InjOn (fun q => sidePoint φ h d (crossingChart σ ν N δ q))
        {q | |(crossingChart σ ν N δ q).1| < 3 ∧ ‖(crossingChart σ ν N δ q).2‖ < r} ∧
      (∀ q : ℂ × ℝ, |(crossingChart σ ν N δ q).1| < 3 → ‖(crossingChart σ ν N δ q).2‖ < r →
        Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
          (fun q => sidePoint φ h d (crossingChart σ ν N δ q)) q)) ∧
      ∀ q : ℂ × ℝ, ‖(crossingChart σ ν N δ q).2‖ < r →
        h (sidePoint φ h d (crossingChart σ ν N δ q)) = 0 := by
  set L := crossingChartCLM σ ν N δ
  have hL : crossingChart σ ν N δ = L := funext fun q => (crossingChartCLM_apply σ ν N δ q).symm
  have hLi : Injective L := injective_crossingChartCLM hν hN hδ
  simp only [hL]
  have hop : IsOpen {z : ℝ × ℂ | |z.1| < 3 ∧ ‖z.2‖ < r} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hπ : ∀ z : ℝ × ℂ, |z.1| < 3 → z.1 ∈ Ioc (-Real.pi) Real.pi := fun z hz => by
    constructor <;> linarith [abs_lt.1 hz, Real.pi_gt_three]
  refine ⟨hop.preimage L.continuous,
    hchart.comp L.contDiff.contMDiff.contMDiffOn fun q hq => hq,
    fun p hp q hq e => hLi (hinj ⟨hπ _ hp.1, hp.2⟩ ⟨hπ _ hq.1, hq.2⟩ e), fun q h1 h2 => ?_,
    fun q hq => apply_crossPoint (hr _ hq)⟩
  have e := mfderiv_comp q (g := sidePoint φ h d) (f := L)
    ((hchart.contMDiffAt (hop.mem_nhds ⟨h1, h2⟩)).mdifferentiableAt (by simp))
    (L.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  rw [show (fun q => sidePoint φ h d (crossingChart σ ν N δ q)) = sidePoint φ h d ∘ L from
      funext fun q => by rw [hL]; rfl,
    e, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact (himm _ h1 h2).comp hLi

namespace IsCrossing

variable (C : IsCrossing g a b W ψ c u₀ l k v v' G)
include C

omit [T2Space M] [CompactSpace M] in
/-- **The axis of the start** lies, near the crossing, in a narrow cone about the stretched
axis. -/
theorem exists_cone {D : ℝ × ℂ →L[ℝ] ℝ × ℂ} {σ ν κ : ℝ} (hD : HasFDerivAt G D 0) (hν : 0 < ν)
    (hκ : 0 < κ) (h1 : (D (1, 0)).2 = κ) (h2 : (D (0, 1)).2 = κ * Complex.I)
    (h3 : D (σ, ν * Complex.I) = (1, 0)) {N : ℝ} (hN : 0 < N) :
    ∃ ρ > 0, ∀ δ > 0, ∀ w : ℂ × ℝ, ‖crossingChart σ ν N δ w‖ < ρ →
      (G (crossingChart σ ν N δ w)).2 = 0 → ‖w.1‖ ≤ |w.2| / 2 := by
  set A := 1 + (|σ| + ν) * N
  have hA : 0 < A := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def (show 0 < κ / (3 * A) by positivity))
  refine ⟨ρ, hρ, fun δ hδ w hw hG => ?_⟩
  set Q := crossingChart σ ν N δ w
  have hQ := norm_crossingChart_le (σ := σ) hν hN hδ w
  have hlin : (D Q).2 = ((δ * κ : ℝ) : ℂ) * w.1 := by
    have e : Q = (δ * w.1.re) • ((1, 0) : ℝ × ℂ) + (δ * w.1.im) • ((0, 1) : ℝ × ℂ) +
        (δ * N * w.2) • ((σ, ν * Complex.I) : ℝ × ℂ) := by
      refine Prod.ext (by simp [Q, crossingChart]; ring) ?_
      simp [Q, crossingChart, Complex.real_smul]
      ring
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, h3]
    simp only [Prod.snd_add, Prod.smul_snd, h1, h2, smul_zero, add_zero, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im w.1]
    push_cast
    ring
  have hsm := hball (by rwa [dist_zero_right] : dist Q 0 < ρ)
  simp only [zero_add, C.map_zero, sub_zero] at hsm
  have h4 := (norm_snd_le (G Q - D Q)).trans hsm
  rw [Prod.snd_sub, hG, zero_sub, norm_neg, hlin, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h4
  have h5 : κ / (3 * A) * ‖Q‖ ≤ κ / (3 * A) * (δ * A * (‖w.1‖ + |w.2|)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have e : κ / (3 * A) * (δ * A * (‖w.1‖ + |w.2|)) = δ * κ * ((‖w.1‖ + |w.2|) / 3) := by
    field_simp
  have h6 := le_of_mul_le_mul_left ((h4.trans h5).trans_eq e) (mul_pos hδ hκ)
  linarith

/-- **The side of the end**: its points rise above the upper level off the circle, and come from
below the lower one or, next to the crossing, from the start, where the transition is small. -/
theorem exists_side {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hr : 0 < r) : ∃ ρ r₁ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
    0 < r₁ ∧ r₁ ≤ 1 ∧
    (∀ q : ℝ × ℂ, ‖q.2‖ < r₁ →
      c k ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - v) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (sidePoint (ψ u₀) (fun x => g x - v) (c k))
      {q | |q.1| < 3 ∧ ‖q.2‖ < r₁} ∧
    InjOn (sidePoint (ψ u₀) (fun x => g x - v) (c k))
      {q | q.1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖q.2‖ < r₁} ∧
    (∀ q : ℝ × ℂ, |q.1| < 3 → ‖q.2‖ < r₁ → Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4)
      (sidePoint (ψ u₀) (fun x => g x - v) (c k)) q)) ∧
    (∀ q : ℝ × ℂ, q.1 ∈ Icc (-Real.pi) Real.pi → ‖q.2‖ < r₁ → q.2 ≠ 0 →
      ∃ t, b < g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2)))) ∧
    (∀ q : ℝ × ℂ, q.1 ∈ Icc (-Real.pi) Real.pi → ‖q.2‖ < r₁ →
      c k ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed (ψ u₀) (fun x => g x - a) ∨
        ‖q‖ < ρ ∧ (G q).2 = 0 ∧ |q.1| < 3 ∧
          Tendsto (fun t => ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2))) atBot (𝓝 (c l 0))) ∧
    ∀ q : ℝ × ℂ, ‖q‖ < ρ → ‖(G q).2‖ < r ∧
      ∃ t, ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2)) = c l ((G q).2, (Circle.exp (G q).1 : ℂ)) := by
  have F := C.family
  have hφ := F.isFlow u₀
  obtain ⟨ρo, hρo, horb⟩ := Metric.eventually_nhds_iff.1 (C.orbit.and
    (C.smooth.self_of_nhds.continuousAt.snd.norm.eventually
      (eventually_lt_nhds (show ‖(G 0).2‖ < r by simp [C.map_zero, hr]))))
  set ρ := min (min ρ₀ ρo) 1
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hρo) one_pos
  obtain ⟨rs, hrs, hrs1, hcrv, hchart, hinj, himm⟩ := C.exists_radius_side
  obtain ⟨r₁, hlim, hr₁, hr₁s⟩ :=
    ((C.eventually_side_limits hρ).and (Ioo_mem_nhdsGT hrs)).exists
  have horb' : ∀ q : ℝ × ℂ, ‖q‖ < ρ → ‖(G q).2‖ < r ∧
      ∃ t, ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2)) =
        c l ((G q).2, (Circle.exp (G q).1 : ℂ)) := fun q hq =>
    (horb (show dist q 0 < ρo by
      rw [dist_zero_right]
      exact hq.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).symm
  refine ⟨ρ, r₁, hρ, (min_le_left _ _).trans (min_le_left _ _), hr₁, hr₁s.le.trans hrs1,
    fun q hq => hcrv q (hq.trans hr₁s), hchart.mono fun q hq => ⟨hq.1, hq.2.trans hr₁s⟩,
    fun p hp q hq e => hinj ⟨hp.1, hp.2.trans hr₁s⟩ ⟨hq.1, hq.2.trans hr₁s⟩ e,
    fun q h1 h2 => himm q h1 (h2.trans hr₁s), fun q hq1 hq2 => (hlim q (abs_le.2 hq1) hq2).1,
    fun q hq1 hq2 => ?_, horb'⟩
  rcases (hlim q (abs_le.2 hq1) hq2).2 with ⟨t, ht⟩ | ⟨hq, hG⟩
  · obtain ⟨t', ht'⟩ := hcrv q (hq2.trans hr₁s)
    have hcont : Continuous fun t => g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2))) - a :=
      (F.isMorse.1.continuous.comp (hφ.continuous.comp
        (continuous_id.prodMk continuous_const))).sub continuous_const
    obtain ⟨τ, -, hτ⟩ := intermediate_value_uIcc (a := t) (b := t') hcont.continuousOn
      (show (0 : ℝ) ∈ _ from Icc_subset_uIcc
        ⟨by linarith, by linarith [C.lt, sub_eq_zero.1 ht']⟩)
    exact .inl ⟨τ, hτ⟩
  · obtain ⟨t, ht⟩ := (horb' q hq).2
    refine .inr ⟨hq, hG, ((norm_fst_le q).trans_lt (hq.trans_le (min_le_right _ _))).trans
      (by norm_num), ?_⟩
    rw [← (tendsto_flow_iff hφ t).2, ht, hG]
    exact (F.isFlowBox u₀ l).tendsto_snd (by simp)

omit [T2Space M] [CompactSpace M] in
/-- Near the crossing the side falls into the tube of the start as the transition says. -/
theorem crossPoint_sidePoint {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcra : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < r →
      c l q ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - a)
    {Q : ℝ × ℂ} (hzr : ‖(G Q).2‖ < r) (hz : (G Q).2 ≠ 0)
    {t : ℝ} (ht : ψ u₀ t (c k ((Circle.exp Q.1 : ℂ), Q.2)) =
      c l ((G Q).2, (Circle.exp (G Q).1 : ℂ))) :
    sidePoint (ψ u₀) (fun x => g x - v) (c k) Q ∈
        IsFlowCut.crossed (ψ u₀) (fun x => g x - a) ∧
      crossPoint (ψ u₀) (fun x => g x - a) (sidePoint (ψ u₀) (fun x => g x - v) (c k) Q) =
        sideTube (ψ u₀) (fun x => g x - a) (fun p => c l (p.1, r • p.2))
          ((G Q).2.arg, unsquash ((r⁻¹ * ‖(G Q).2‖) • (Circle.exp (G Q).1 : ℂ))) := by
  have F := C.family
  have hφ := F.isFlow u₀
  have hha : IsFlowCut (W u₀) fun x => g x - a := F.isFlowCut u₀
  set z := (G Q).2
  set θ := (G Q).1
  obtain ⟨τ, hτ, eτ⟩ := exists_boxFlow_fst_unit (p := (z, (Circle.exp θ : ℂ))) hz (by
    simp only [Circle.norm_coe, mul_one]; linarith)
  simp only at eτ
  set W' := unsquash ((r⁻¹ * ‖z‖) • (Circle.exp θ : ℂ))
  have hn : ‖(r⁻¹ * ‖z‖) • (Circle.exp θ : ℂ)‖ < 1 := by
    rw [norm_smul, norm_mul, norm_norm, Circle.norm_coe, mul_one, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    exact hzr
  have hend : ψ u₀ (τ + t) (c k ((Circle.exp Q.1 : ℂ), Q.2)) =
      c l ((Circle.exp z.arg : ℂ), r • squash W') := by
    rw [hφ.map_add, ht, (F.isFlowBox u₀ l).flow_eq _ ⟨by linarith, by simp⟩ τ hτ, eτ,
      circleExp_arg_eq_smul hz, squash_unsquash hn, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hlt : ‖r • squash W'‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (norm_squash_lt_one _)
  have hcr := hcra ((Circle.exp z.arg : ℂ), r • squash W') (Circle.norm_coe _) hlt
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, ψ u₀ t₁ (c l ((Circle.exp z.arg : ℂ), r • squash W')) =
      sidePoint (ψ u₀) (fun x => g x - v) (c k) Q :=
    ⟨-IsFlowCut.crossTime (ψ u₀) (fun x => g x - v) (c k ((Circle.exp Q.1 : ℂ), Q.2)) +
      -(τ + t), by rw [← hend, hφ.map_add, hφ.neg_apply]; rfl⟩
  rw [← ht₁]
  exact ⟨(hha.crossTime_flow hφ hcr t₁).1, crossPoint_flow hha hφ hcr t₁⟩

/-- **A twisted family at a crossing.** -/
theorem exists_isTwist : ∃ D, IsTwist g a b (W u₀) (ψ u₀) c l k v v' D := by
  have F := C.family
  have hφ := F.isFlow u₀
  have hha : IsFlowCut (W u₀) fun x => g x - a := F.isFlowCut u₀
  obtain ⟨Df, σ, ν, κ, hDf, hν, hκ, h1, h2, h3, hnorm⟩ := C.exists_normalised
  -- the tube of the start
  obtain ⟨r, hr, hr1, hcra, honce⟩ := exists_good_scale hha hφ (c := fun _ : Fin 1 => c l)
    (fun _ => F.isFlowBox u₀ l) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    fun _ e he => by
      by_contra h
      obtain ⟨l', e', t, hl, -⟩ := F.exists_connection_of_notMem he h
      exact C.ne (C.only _ _ _ hl).2.1
  have hrsq : ∀ {w : ℂ}, ‖w‖ < 1 → ‖r • w‖ < r := fun hw => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  have hTl := isTubeSystem_sideTube hha hφ (c := fun _ : Fin 1 => fun p => c l (p.1, r • p.2))
    (fun _ => isFlowBox_scale (F.isFlowBox u₀ l) hr hr1)
    (fun i q h1 h2 => hcra i (q.1, r • q.2) h1 (hrsq h2)) fun i j q q' h1 h2 h1' h2' t ht => by
      obtain ⟨hij, e⟩ := honce i j (q.1, r • q.2) (q'.1, r • q'.2) h1 (hrsq h2) h1' (hrsq h2') t ht
      simp only [Prod.mk.injEq] at e
      exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hr.ne' e.2)⟩
  -- the shifts and the stretch
  obtain ⟨K', ε, hε, hK', huntwist⟩ := exists_untwist
  obtain ⟨R', hR', hK'R⟩ := hK'.isBounded.exists_pos_norm_le
  have hSd : ContDiff ℝ ∞ fun x : ℝ => 6 * Real.smoothTransition ((9 - x ^ 2) / 5) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const 5))
  have hSb : ContDiff ℝ ∞ fun x : ℝ => -3 * straightCut ((x / 14) ^ 2) :=
    contDiff_const.mul (contDiff_straightCut.comp ((contDiff_id.div_const 14).pow 2))
  have hSdB : ∀ x : ℝ, |6 * Real.smoothTransition ((9 - x ^ 2) / 5)| ≤ 6 := fun x => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_pos (by norm_num)]
    linarith [Real.smoothTransition.le_one ((9 - x ^ 2) / 5)]
  have hSbB : ∀ x : ℝ, |-3 * straightCut ((x / 14) ^ 2)| ≤ 3 := fun x => by
    rw [abs_mul, abs_of_nonneg (straightCut_mem _).1, show |(-3 : ℝ)| = 3 by norm_num]
    linarith [(straightCut_mem ((x / 14) ^ 2)).2]
  obtain ⟨L, hLd, hLb, hL20, hLR⟩ := ((exists_shift hSd (R := 3) hSdB fun x hx => by
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x]), mul_zero]).and
    ((exists_shift hSb (R := 28) hSbB fun x hx => by
      rw [straightCut_of_ge ?_, mul_zero]
      rw [div_pow, le_div_iff₀ (by norm_num)]
      nlinarith [sq_abs x]).and ((eventually_ge_atTop (20 : ℝ)).and
      (eventually_ge_atTop R')))).exists
  obtain ⟨T₂, hT₂s, hT₂s', hT₂0, hT₂fix, hT₂eq⟩ := hLd
  obtain ⟨T₁, hT₁s, hT₁s', hT₁0, hT₁fix, hT₁eq⟩ := hLb
  obtain ⟨N, hN, hNev⟩ := hnorm r ⟨hr, hr1⟩ K' hK' ε hε
  -- the radii
  obtain ⟨ρc, hρc, hcone⟩ := C.exists_cone hDf hν hκ h1 h2 h3 hN
  obtain ⟨ρ, r₁, hρ, hρle, hr₁, hr₁1, hcrv, hchart, hinj, himm, hexit, henter, horb⟩ :=
    C.exists_side hρc hr
  obtain ⟨d₀, hd₀, hstraight⟩ := exists_straighten (σ * N)
  -- the scale
  obtain ⟨δ, hδN, hδd, hδs, hδ⟩ : ∃ δ, _ ∧ δ ≤ d₀ ∧
      δ * ((1 + (|σ| + ν) * N) * (4 * L + 40) + N + R' + 28) < min (min r₁ ρ) 1 ∧ 0 < δ := by
    refine ((hNev N le_rfl).and (((eventually_le_nhds hd₀).filter_mono nhdsWithin_le_nhds).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and self_mem_nhdsWithin))).exists
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (by simp [hr₁, hρ]))
  simp only [lt_min_iff] at hδs
  obtain ⟨⟨hδr, hδρ⟩, hδ1⟩ := hδs
  set B := 1 + (|σ| + ν) * N with hB
  have hνN : 0 < ν * N := mul_pos hν hN
  have hσN : 0 ≤ |σ| * N := mul_nonneg (abs_nonneg σ) hN.le
  have hσB : |σ| * N ≤ B := by rw [hB, add_mul]; linarith
  have hνB : 1 + ν * N ≤ B := by rw [hB, add_mul]; linarith
  have hB0 : 0 < B := by linarith
  have h4L : δ * (B * (4 * L)) ≤ δ * (B * (4 * L + 40)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB0.le) hδ.le
  have h40 : δ * (B * 40) ≤ δ * (B * (4 * L + 40)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB0.le) hδ.le
  have hterm : 0 ≤ δ * (B * (4 * L + 40)) := by positivity
  have hδR0 : 0 ≤ δ * R' := mul_nonneg hδ.le hR'.le
  have hδN0 : 0 ≤ δ * N := mul_nonneg hδ.le hN.le
  simp only [mul_add δ] at hδr hδρ hδ1
  have hδN1 : δ * N ≤ 1 := by linarith
  have hδ28 : δ * 28 ≤ 1 := by linarith
  have hδR : δ * R' ≤ 1 := by linarith
  obtain ⟨P, hPs, hPs', hP0, hPfix, hPaxis, -, hPnear, hPfar⟩ := hstraight δ ⟨hδ, hδd⟩
  obtain ⟨H, G', hHs, hHs', hHe, hHfix, hG'out, hG'b, hG'lip, hG'eq⟩ := huntwist _ hδN
    (by simp [crossingChart, Prod.mk_zero_zero, C.map_zero, unsquash])
  obtain ⟨hU, hd, hdinj, hdim, hlev⟩ :=
    exists_sideChart (σ := σ) hcrv hchart hinj himm hν.ne' hN.ne' hδ.ne'
  -- the stack in the box
  have hK := isCompact_moveBox (d := δ) hδ L
  have hKU : moveBox δ L ⊆
      {q | |(crossingChart σ ν N δ q).1| < 3 ∧ ‖(crossingChart σ ν N δ q).2‖ < r₁} := by
    have h1 : δ * (|σ| * N * (2 * L)) ≤ δ * (B * (4 * L)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hσB (by linarith) (by linarith) hB0.le) hδ.le
    have h2 : δ * ((1 + ν * N) * (2 * L)) ≤ δ * (B * (4 * L)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hνB (by linarith) (by linarith) hB0.le) hδ.le
    exact moveBox_subset hν hN hδ (by linarith) (by linarith)
  have h2δ : 28 ≤ 2 / δ ∧ R' ≤ 2 / δ := by
    constructor <;> rw [le_div_iff₀ hδ] <;> linarith
  have hKout : ∀ q, q ∉ moveBox δ L → G' q = 0 ∧
      (28 ≤ |q.1.re| ∨ 2 * L ≤ |q.1.im| ∨ 2 * L ≤ |q.2|) ∧
      (3 ≤ |q.1.re| ∨ 2 * L ≤ |q.1.im| ∨ 2 * L ≤ |q.2|) ∧
      (2 / δ ≤ |q.1.re| ∨ 2 ≤ |q.1.im| ∨ 2 ≤ |q.2|) := fun q hq => by
    have hor := notMem_moveBox hq
    refine ⟨hG'out q fun h => ?_, ?_, ?_, ?_⟩
    · have hn := hK'R q h
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hn
      rcases hor with h0 | h0 | h0 <;>
        linarith [Complex.abs_re_le_norm q.1, Complex.abs_im_le_norm q.1]
    all_goals
      rcases hor with h0 | h0 | h0
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr (by linarith))
  obtain ⟨V, Ψ, hV, hΨ, hVp, hV0, hVout, -, hbelow, habove, htrans, htransout⟩ :=
    exists_bandStack F.isMorse.1 (F.pseudo u₀) hφ hU hK hKU C.lt' C.unit hd hdinj
      (fun q hq => hdim q hq.1 hq.2) (fun q hq => sub_eq_zero.1 (hlev q hq.2)) ![H, T₁, T₂, P]
      (by intro i; fin_cases i <;> [exact hHs; exact hT₁s; exact hT₂s; exact hPs])
      (by intro i; fin_cases i <;> [exact hHs'; exact hT₁s'; exact hT₂s'; exact hPs'])
      (by
        intro i q
        fin_cases i <;> [skip; exact hT₁0 q; exact hT₂0 q; exact hP0 q]
        have e := hHe 0 q
        rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul, add_zero] at e
        exact e.symm)
      (by
        intro i s q hq
        obtain ⟨e1, e2, e3, e4⟩ := hKout q hq
        fin_cases i <;> [exact hHfix s q e1; exact hT₁fix s q e2; exact hT₂fix s q e3;
          exact hPfix s q e4])
  set move := fun p : Fin 4 → ℝ =>
    (P (p 3)).trans ((T₂ (p 2)).trans ((T₁ (p 1)).trans (H (p 0))))
  have hfold : ∀ (p : Fin 4 → ℝ) q, (List.ofFn fun i => (![H, T₁, T₂, P] :
      Fin 4 → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ) i (p i)).foldr (fun P y => P y) q = move p q :=
    fun p q => by simp [List.ofFn_succ, move]
  refine ⟨⟨σ, ν, κ, N, δ, r, r₁, V, Ψ, H, P, move⟩, ?_⟩
  refine
    { isFlow := hφ
      family := F.of_band u₀ hV hΨ hVp (isClosed_Icc (a := v) (b := v')) (fun p hp h =>
        C.regular p hp ⟨h.1, h.2.trans_lt C.lt_centre⟩) C.boxes fun p x hx =>
          hVout p x fun h => hx (Ioo_subset_Icc_self h)
      zero := hV0
      cut := C.isFlowCut
      only := fun l' k' e h => ⟨(C.only l' k' e h).1, (C.only l' k' e h).2.1⟩
      lt := C.lt
      lt' := C.lt'
      lt_centre := C.lt_centre
      below := C.below
      boxes := C.boxes
      unit := C.unit
      scale_pos := hδ
      gain_pos := hκ
      normal_pos := hν
      stretch_pos := hN
      radius_mem := ⟨hr, hr1⟩
      side_mem := ⟨hr₁, hr₁1⟩
      angle_le := hδN1
      scale_le := ?_
      flow_below := hbelow
      flow_above := habove
      transfer := fun p q hq => ?_
      exists_support := ⟨moveBox δ L, hK, hKU, fun p q hq => ?_, htransout⟩
      contMDiffOn_point := hd
      crossed := hcrv
      injOn := hinj
      exit := hexit
      enter := fun q hq1 hq2 => (henter q hq1 hq2).imp_right fun h => h.2.2
      isTubeSystem_axisTube := hTl
      untwist_zero := fun q => ?_
      axis := fun s u hu hmem hn => ?_
      meridian_eq := fun u hu1 hu2 hu3 => ?_
      origin := ?_
      straighten_zero := hP0
      straighten_slab := fun s q h1 h2 => ?_
      straighten_axis := hPaxis
      straighten_near := hPnear
      straighten_far := hPfar
      move_eq := fun p hp q hy hz => ?_ }
  · have h1 : δ * (1 + ν * N) ≤ δ * (B * 40) :=
      mul_le_mul_of_nonneg_left (hνB.trans (by linarith)) hδ.le
    linarith
  · have h := htrans p q hq
    rw [hfold] at h
    exact h
  · obtain ⟨e1, e2, e3, e4⟩ := hKout q hq
    show H (p 0) (T₁ (p 1) (T₂ (p 2) (P (p 3) q))) = q
    rw [hPfix _ q e4, hT₂fix _ q e3, hT₁fix _ q e2, hHfix _ q e1]
  · have e := hHe 0 q
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul, add_zero] at e
    exact e.symm
  · obtain ⟨hQ, hG, -⟩ : ‖crossingChart σ ν N δ (H s u)‖ < ρ ∧
        (G (crossingChart σ ν N δ (H s u))).2 = 0 ∧ _ :=
      (henter _ ⟨by linarith [(abs_lt.1 hmem.1).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 hmem.1).2, Real.pi_gt_three]⟩ hmem.2).resolve_left fun h => hn
        (((F.isFlowCut u₀).crossTime_flow hφ h _).1)
    refine fst_eq_zero_of_cone (τ := Real.smoothTransition s) ((abs_of_nonneg
      (Real.smoothTransition.nonneg s)).trans_le (Real.smoothTransition.le_one s)) (hHe s u)
      hG'b hG'lip (hcone δ hδ _ (hQ.trans_le hρle) hG) (fun hn => ?_)
      (hu.imp_right fun h => ⟨by rw [h.1, Real.smoothTransition.one], h.2⟩)
    rw [hG'eq _ hn]
    simp [hG, unsquash]
  · set w := H 1 u
    have hu := hHe 1 u
    rw [Real.smoothTransition.one, one_smul] at hu
    have hwu : ‖w - u‖ ≤ 1 / 4 := by
      rw [hu, sub_add_cancel_left, norm_neg]
      exact hG'b w
    have hwn : ‖w.1‖ ≤ 18 ∧ |w.2| ≤ 3 := by
      have h1' : ‖u.1‖ ≤ 17 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_left (by norm_num)]
        nlinarith [sq_abs u.1.re, sq_abs u.1.im, abs_nonneg u.1.re, abs_nonneg u.1.im]
      have := norm_sub_norm_le w.1 u.1
      have := (norm_fst_le (w - u)).trans hwu
      have := abs_sub_abs_le_abs_sub w.2 u.2
      have := (norm_snd_le (w - u)).trans hwu
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at *
      constructor <;> linarith
    have hwU := hKU (show w ∈ moveBox δ L from
      ⟨by linarith [(Complex.abs_re_le_norm w.1).trans hwn.1],
        by linarith [(Complex.abs_im_le_norm w.1).trans hwn.1], by linarith⟩)
    refine ⟨hwU, fun hne => ?_⟩
    rw [hG'eq w (by rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]; constructor <;> linarith),
      add_sub_cancel] at hu
    have hQρ : ‖crossingChart σ ν N δ w‖ < ρ := by
      refine ((norm_crossingChart_le hν hN hδ w).trans ?_).trans_lt hδρ
      have h1 : δ * (B * (‖w.1‖ + |w.2|)) ≤ δ * (B * 40) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hB0.le) hδ.le
      rw [mul_assoc]
      linarith
    obtain ⟨hzr, t, ht⟩ := horb _ hQρ
    have hz : (G (crossingChart σ ν N δ w)).2 ≠ 0 := fun h => hne (by
      rw [hu]; simp [h, unsquash])
    obtain ⟨e1, e2⟩ := C.crossPoint_sidePoint hr hr1 (fun q => hcra 0 q) hzr hz ht
    refine ⟨e1, e2.trans ?_⟩
    rw [hu]
    exact (meridianMap_normalised _ hr hκ hN hδ (G (crossingChart σ ν N δ w)) hzr).symm
  · have e : H 1 0 = 0 := hHfix 1 0 (norm_le_zero_iff.1 (by simpa using hG'lip 0))
    obtain ⟨-, t₀, ht₀⟩ := horb 0 (by simpa using hρ)
    rw [C.map_zero] at ht₀
    have hlim : Tendsto (fun t => ψ u₀ t (c k ((Circle.exp (0 : ℝ × ℂ).1 : ℂ), (0 : ℝ × ℂ).2)))
        atBot (𝓝 (c l 0)) := by
      rw [← (tendsto_flow_iff hφ t₀).2, ht₀]
      exact (F.isFlowBox u₀ l).tendsto_snd (by simp)
    rintro ⟨t, ht⟩
    simp only [TwistData.point, TwistData.coord, sidePoint, crossPoint, e,
      show crossingChart σ ν N δ 0 = 0 by simp [crossingChart], ← hφ.map_add] at ht
    have := (monotone_height (F.pseudo u₀) hφ F.isMorse.1 _).le_of_tendsto
      ((F.isMorse.1.continuous.tendsto _).comp hlim) (t + -IsFlowCut.crossTime (ψ u₀)
        (fun x => g x - v) (c k ((Circle.exp (0 : ℝ × ℂ).1 : ℂ), (0 : ℝ × ℂ).2)))
    linarith [sub_eq_zero.1 ht, (F.middle l).1]
  · by_contra h
    simp only [not_and_or, not_lt] at h
    have e : P s (P s q) = P s q := hPfix s _ (.inr h)
    rw [(P s).injective e] at h
    rcases h with h | h <;> linarith
  · show H (p 0) (T₁ (p 1) (T₂ (p 2) (P (p 3) q))) = _
    set u := P (p 3) q
    have h6 : |p 2 * (6 * Real.smoothTransition ((9 - u.1.re ^ 2) / 5))| ≤ 6 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp 2)).trans (hSdB _)
    rw [hT₂eq _ u (hp 2) (by linarith) (by linarith), hT₁eq _ _ (hp 1)
      (by
        have := abs_add_le u.1.im (p 2 * (6 * Real.smoothTransition ((9 - u.1.re ^ 2) / 5)))
        linarith) (by linarith)]
    congr 1
    refine Prod.ext (Complex.ext rfl ?_) rfl
    simp only [twistShift, twistGraph]
    ring

end IsCrossing

end HandleCalculus.Cerf

end
