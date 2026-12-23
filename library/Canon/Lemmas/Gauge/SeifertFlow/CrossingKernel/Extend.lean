/-
Forms of the crossing kernels across the cores.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.BlockExtension
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Core

/-!
# The crossing kernels across the cores

Sections of the line kernels, turned along the fibre with an integral rate and put in one column
of the entries between two frames, are smooth over the cores of the solid tori, and so are the
forms of their fibre and horizontal parts.

* `Gauge.SeifertFlow.exists_torusSection`: sections across a core.
* `Gauge.SeifertFlow.exists_torusOneForm`: forms across a core.
* `Gauge.SeifertFlow.exists_valuedForm_zero_of_lineKernel`,
  `Gauge.SeifertFlow.exists_valuedForm_one_of_lineKernel`: the forms on the manifold.
-/

open Set Function Filter Topology Metric Manifold3.SeifertBlocks
open scoped ComplexConjugate Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The matrix with the column `v` in the slot `j` and zero elsewhere. -/
def slotMatrix (j : Fin 2) : (Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i l => if l = j then v i else 0
      map_add' := fun v w => by ext i l; by_cases h : l = j <;> simp [h]
      map_smul' := fun c v => by ext i l; by_cases h : l = j <;> simp [h] }

/-- The entries of a column. -/
theorem slotMatrix_apply (j : Fin 2) (v : Fin 2 → ℂ) (i l : Fin 2) :
    slotMatrix j v i l = if l = j then v i else 0 :=
  rfl

/-- The turn along the fibre with the rate `k`. -/
def fibreTurn (k : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp (-(k * φ : ℝ) * Complex.I)

/-- The turn is periodic. -/
theorem fibreTurn_add_two_pi (k : ℤ) (φ : ℝ) : fibreTurn k (φ + 2 * Real.pi) = fibreTurn k φ := by
  rw [fibreTurn, fibreTurn, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; ring⟩

/-- The turn is smooth. -/
theorem contDiff_fibreTurn (k : ℤ) : ContDiff ℝ ∞ (fibreTurn k) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg.mul contDiff_const).cexp

variable {α β a b : Fin 3 → ℤ} {n n' : Fin 3 → Fin 2 → ℤ}
  {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {k : ℤ} {j : Fin 2} {P P' Q Q' : Fin 2 → ℂ → ℂ}

/-- The value with given entries depends smoothly on the frames. -/
theorem contDiffAt_frameValue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K K' : V → Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hK : ContDiffAt ℝ ∞ K p)
    (hK' : ContDiffAt ℝ ∞ K' p) : ContDiffAt ℝ ∞ (fun q => frameValue (K q) (K' q)) p :=
  contDiffAt_const.clm_comp
    (((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip.contDiff.contDiffAt.comp p
      ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.contDiffAt.comp
        p hK')).clm_comp
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).contDiff.contDiffAt.comp p hK))

/-- **A column near a cusp.** In the frames of the tori the column of an entry turns with the
phase of its turned line. -/
theorem exists_frameValue_torusToChart (hβ : ∀ i, 0 < β i) (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G') (m : Fin 3) (k : ℤ) (j : Fin 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ K K' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiffOn ℝ ∞ K (univ ×ˢ ball 0 r) ∧ ContDiffOn ℝ ∞ K' (univ ×ˢ ball 0 r) ∧
      ∀ (t : ℝ) (L : ℂ) (y : Fin 2 → ℂ), Real.exp L.re < r →
        frameValue (G (torusToChart α β a b m (t, L))) (G' (torusToChart α β a b m (t, L)))
            (slotMatrix j fun i => fibreTurn k (torusToChart α β a b m (t, L)).1 * y i) =
          frameValue (K (t, Complex.exp L)) (K' (t, Complex.exp L))
            (slotMatrix j fun i => fibreTurn (k * a m) t *
              (coreFrame (n m i - n' m j + k * α m) (Complex.exp L) * y i)) := by
  obtain ⟨r, hr, hr2, K, K', hK, hK', h⟩ := exists_core_frames hG hG' hβ m
  refine ⟨r, hr, hr2, K, K', hK, hK', fun t L y hL => ?_⟩
  obtain ⟨hu, hu', he⟩ := h (t, Complex.exp L) L.re L.im (by rw [Complex.re_add_im])
    (by rwa [Complex.norm_exp])
  have hq : torusToChart α β a b m (t, L) = ((α m : ℝ) * L.im + (a m : ℝ) * t,
      cusp m (coreCoordinate (β m) (b m) (t, Complex.exp L))) := by
    conv_rhs => rw [← Complex.re_add_im L, coreCoordinate_exp, Complex.re_add_im]
    rfl
  have hz : (torusToChart α β a b m (t, L)).2 ∈ ({0, 1} : Set ℂ)ᶜ := by
    have hn : ‖torusCusp β b m t L.re L.im‖ < 1 :=
      norm_torusCusp_lt (fun i => hβ i) b m t L.im le_rfl (hL.trans_le (hr2.trans (by norm_num)))
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact cusp_ne (Complex.exp_ne_zero _) hn m
  refine eq_of_frameEntry_eq hu hu' fun i l => ?_
  rw [he k i l, ← hq, frameEntry_frameValue (hG.mem_unitaryGroup _ _ hz)
    (hG'.mem_unitaryGroup _ _ hz), frameEntry_frameValue hu hu', slotMatrix_apply,
    slotMatrix_apply]
  split_ifs with hl
  · subst hl
    have h1 : Complex.exp (((k : ℝ) * (torusToChart α β a b m (t, L)).1 : ℝ) * Complex.I) *
        fibreTurn k (torusToChart α β a b m (t, L)).1 = 1 := by
      rw [fibreTurn, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    simp only [fibreTurn] at h1 ⊢
    linear_combination (Complex.exp (-(((k * a m : ℤ) : ℝ) * t : ℝ) * Complex.I) *
      coreFrame (n m i - n' m l + k * α m) (Complex.exp L) * y i) * h1
  · simp

/-- The cusp coordinate in the parameters of the torus. -/
theorem coreCoordinate_torusPoint (m : Fin 3) :
    (fun q => cusp m (coreCoordinate (β m) (b m) q)) ∘ torusPoint =
      fun q => (torusToChart α β a b m q).2 := by
  funext q
  have := coreCoordinate_exp (β m) (b m) q.1 q.2.re q.2.im
  rw [Complex.re_add_im] at this
  simp only [comp_apply, torusPoint, this, torusToChart, torusCusp]

/-- The horizontal part of the passage from a torus to the chart. -/
theorem fderiv_torusToChart_snd (m : Fin 3) (q w : ℝ × ℂ) :
    (fderiv ℝ (torusToChart α β a b m) q w).2 =
      fderiv ℝ (fun p => cusp m (coreCoordinate (β m) (b m) p)) (torusPoint q)
        (fderiv ℝ torusPoint q w) := by
  have h0 : (torusPoint q).2 ≠ 0 := Complex.exp_ne_zero _
  have hc : coreCoordinate (β m) (b m) (torusPoint q) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by simpa using h0)) (Complex.exp_ne_zero _)
  have h : HasFDerivAt (fun p => cusp m (coreCoordinate (β m) (b m) p)) _ (torusPoint q) :=
    (hasDerivAt_cusp hc m).comp_hasFDerivAt _ (hasFDerivAt_coreCoordinate _ _ h0)
  have h' := (h.comp q (hasFDerivAt_torusPoint q))
  rw [coreCoordinate_torusPoint (α := α) (a := a) m] at h'
  rw [h.fderiv, (hasFDerivAt_torusPoint q).fderiv, (hasFDerivAt_torusToChart m q).fderiv]
  exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A w)
    (h'.unique ((hasFDerivAt_snd).comp q (hasFDerivAt_torusToChart m q)))).symm

/-- The fibre part of the passage from a torus to the chart. -/
theorem fderiv_torusToChart_fibre (hβ : ∀ i, 1 ≤ β i) (m : Fin 3) {q : ℝ × ℂ}
    (hq : Real.exp q.2.re ≤ 1 / 2) (w : ℝ × ℂ) :
    (fderiv ℝ (torusToChart α β a b m) q w).1 + connectionForm α β (torusToChart α β a b m q).2
        (fderiv ℝ (torusToChart α β a b m) q w).2 =
      ((a m : ℝ) * β m - α m * b m) / β m * (fderiv ℝ torusPoint q w).1 := by
  have hβ0 : (β m : ℝ) ≠ 0 := Int.cast_ne_zero.2 (lt_of_lt_of_le one_pos (hβ m)).ne'
  set z := (torusToChart α β a b m q).2 with hz
  have hu : Real.exp q.2.re < 1 := by linarith
  obtain ⟨h0, h1⟩ : z ≠ 0 ∧ z ≠ 1 := cusp_ne (ξ := torusCusp β b m q.1 q.2.re q.2.im)
    (Complex.exp_ne_zero _) (norm_torusCusp_lt hβ b m q.1 q.2.im le_rfl hu) m
  have hr : cuspRadius m z ≤ 1 / 2 := by
    rw [hz, torusToChart, cuspRadius_cusp, norm_torusCusp]
    refine le_trans (Real.exp_le_exp.2 ?_) hq
    have h1' : (1 : ℝ) ≤ β m := by exact_mod_cast hβ m
    nlinarith [Real.exp_lt_one_iff.1 hu]
  rw [(hasFDerivAt_torusPoint q).fderiv, (hasFDerivAt_torusToChart m q).fderiv]
  simp only [ContinuousLinearMap.prod_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ← hz, connectionForm_cusp h0 h1 hr]
  simp [torusRate]
  field_simp
  ring

/-- **Sections across a core.** -/
theorem exists_torusSection (hβ : ∀ i, 0 < β i) (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G')
    (hQ : ∀ i, Q i ∈ lineKernel ((fun l => n l i - n' l j + k * α l)) β fun _ => 0)
    (hQ' : ∀ i, Q' i ∈ lineKernel (-(fun l => n l i - n' l j + k * α l)) β fun _ => 0)
    (m : Fin 3) (t : ℝ) :
    ∃ T : ℝ × ℂ → MatrixValues, ContDiffAt ℝ ∞ T (t, 0) ∧
      ∀ᶠ p in 𝓝 (t, (0 : ℂ)), ∀ L : ℂ, Complex.exp L = p.2 →
        T p = frameValue (G (torusToChart α β a b m (p.1, L)))
          (G' (torusToChart α β a b m (p.1, L))) (slotMatrix j fun i =>
            fibreTurn k (torusToChart α β a b m (p.1, L)).1 *
              (Q i (torusToChart α β a b m (p.1, L)).2 +
                conj (Q' i (torusToChart α β a b m (p.1, L)).2))) := by
  obtain ⟨r, hr, -, K, K', hK, hK', h⟩ :=
    exists_frameValue_torusToChart (fun i => hβ i) hG hG' m k j
  choose T hT hTe using fun i => exists_contDiffAt_section hβ (hQ i) m (b m) t
  choose T' hT' hTe' using fun i => exists_contDiffAt_section hβ (hQ' i) m (b m) t
  have hU : (univ : Set ℝ) ×ˢ ball (0 : ℂ) r ∈ 𝓝 (t, (0 : ℂ)) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, mem_ball_self hr⟩
  refine ⟨fun p => frameValue (K p) (K' p)
    (slotMatrix j fun i => fibreTurn (k * a m) p.1 * (T i p + conj (T' i p))), ?_, ?_⟩
  · exact (contDiffAt_frameValue (hK.contDiffAt hU) (hK'.contDiffAt hU)).clm_apply
      ((slotMatrix j).contDiff.contDiffAt.comp _ (contDiffAt_pi.2 fun i =>
        ((contDiff_fibreTurn _).contDiffAt.comp _ contDiffAt_fst).mul
          ((hT i).add (Complex.conjCLE.contDiff.contDiffAt.comp _ (hT' i)))))
  · filter_upwards [hU, eventually_all.2 hTe, eventually_all.2 hTe'] with p hp he he' L hL
    have h0 : p.2 ≠ 0 := hL ▸ Complex.exp_ne_zero L
    have hz := congrFun (coreCoordinate_torusPoint (α := α) (a := a) (β := β) (b := b) m) (p.1, L)
    simp only [comp_apply, torusPoint, hL, Prod.mk.eta] at hz
    have hn : Real.exp L.re < r := by
      rw [← Complex.norm_exp, hL]
      exact mem_ball_zero_iff.1 hp.2
    rw [h p.1 L _ hn, hL, Prod.mk.eta]
    congr 2
    funext i
    rw [he i h0, he' i h0, map_mul, conj_coreFrame, Pi.neg_apply, neg_neg, ← hz]
    ring

/-- **Forms across a core.** -/
theorem exists_torusOneForm (hβ : ∀ i, 1 ≤ β i) (hG : IsPantsFrame α β a b n G)
    (hG' : IsPantsFrame α β a b n' G')
    (hP : ∀ i, P i ∈ lineKernel ((fun l => n l i - n' l j + k * α l)) β fun _ => 0)
    (hP' : ∀ i, P' i ∈ lineKernel (-(fun l => n l i - n' l j + k * α l)) β fun _ => 0)
    (hQ : ∀ i, Q i ∈ lineKernel ((fun l => n l i - n' l j + k * α l)) β
      fun l => (coneExponent β l : ℝ) / β l)
    (hQ' : ∀ i, Q' i ∈ lineKernel (-(fun l => n l i - n' l j + k * α l)) β
      fun l => (coneExponent β l : ℝ) / β l) (m : Fin 3) (t : ℝ) :
    ∃ T : ℝ × ℂ → ℝ × ℂ →L[ℝ] MatrixValues, ContDiffAt ℝ ∞ T (t, 0) ∧
      ∀ᶠ p in 𝓝 (t, (0 : ℂ)), ∀ L : ℂ, Complex.exp L = p.2 → ∀ w : ℝ × ℂ,
        let q := torusToChart α β a b m (p.1, L)
        let v := fderiv ℝ (torusToChart α β a b m) (p.1, L) w
        T p (fderiv ℝ torusPoint (p.1, L) w) = frameValue (G q) (G' q) (slotMatrix j fun i =>
          fibreTurn k q.1 *
            ((P i q.2 + conj (P' i q.2)) * (v.1 + connectionForm α β q.2 v.2 : ℝ) +
              Q i q.2 * v.2 + conj (Q' i q.2) * conj v.2)) := by
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  obtain ⟨r, hr, hr2, K, K', hK, hK', h⟩ :=
    exists_frameValue_torusToChart (fun i => hβ i) hG hG' m k j
  choose S hS hSe using fun i => exists_contDiffAt_section hβ' (hP i) m (b m) t
  choose S' hS' hSe' using fun i => exists_contDiffAt_section hβ' (hP' i) m (b m) t
  choose T hT hTe using fun i => exists_contDiffAt_form hβ' (hQ i) m (b m) t
  choose T' hT' hTe' using fun i => exists_contDiffAt_form hβ' (hQ' i) m (b m) t
  have hU : (univ : Set ℝ) ×ˢ ball (0 : ℂ) r ∈ 𝓝 (t, (0 : ℂ)) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, mem_ball_self hr⟩
  set d : ℝ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
    ((((a m : ℝ) * β m - α m * b m) / β m : ℝ) : ℂ)
  refine ⟨fun p => (frameValue (K p) (K' p)).comp ((slotMatrix j).comp
    (ContinuousLinearMap.pi fun i => fibreTurn (k * a m) p.1 •
      ((S i p + conj (S' i p)) • d + T i p +
        Complex.conjCLE.toContinuousLinearMap.comp (T' i p)))), ?_, ?_⟩
  · have hpi : ∀ f : Fin 2 → ℝ × ℂ →L[ℝ] ℂ, ContinuousLinearMap.pi f =
        ∑ i, (ContinuousLinearMap.single ℝ (fun _ => ℂ) i).comp (f i) := fun f => by
      refine ContinuousLinearMap.ext fun w => funext fun l => ?_
      fin_cases l <;> simp
    simp only [hpi]
    refine (contDiffAt_frameValue (hK.contDiffAt hU) (hK'.contDiffAt hU)).clm_comp
      (contDiffAt_const.clm_comp (ContDiffAt.sum fun i _ => contDiffAt_const.clm_comp ?_))
    exact (((contDiff_fibreTurn _).contDiffAt.comp _ contDiffAt_fst).smul
      ((((hS i).add (Complex.conjCLE.contDiff.contDiffAt.comp _ (hS' i))).smul
        contDiffAt_const).add (hT i) |>.add (contDiffAt_const.clm_comp (hT' i))) :)
  · filter_upwards [hU, eventually_all.2 hSe, eventually_all.2 hSe', eventually_all.2 hTe,
      eventually_all.2 hTe'] with p hp hes hes' he he' L hL w
    have h0 : p.2 ≠ 0 := hL ▸ Complex.exp_ne_zero L
    have hn : Real.exp L.re < r := by
      rw [← Complex.norm_exp, hL]
      exact mem_ball_zero_iff.1 hp.2
    have hz := congrFun (coreCoordinate_torusPoint (α := α) (a := a) (β := β) (b := b) m) (p.1, L)
    simp only [comp_apply, torusPoint, hL, Prod.mk.eta] at hz
    simp only [fderiv_torusToChart_fibre hβ m (q := (p.1, L)) (hn.le.trans hr2)]
    simp only [h p.1 L _ hn, fderiv_torusToChart_snd]
    rw [show torusPoint (p.1, L) = p by rw [torusPoint, hL], hL, Prod.mk.eta]
    simp only [ContinuousLinearMap.comp_apply]
    congr 2
    funext i
    simp only [ContinuousLinearMap.pi_apply, d, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      Complex.real_smul, hes i h0, hes' i h0, he i h0, he' i h0, map_mul, conj_coreFrame,
      Pi.neg_apply, neg_neg, hz]
    push_cast
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The potential of a line is smooth on the plane. -/
theorem contDiffAt_lineWeight (N β : Fin 3 → ℤ) {z : ℂ} (hz : z ∈ puncturedPlane) :
    ContDiffAt ℝ ∞ (lineWeight N β) z := by
  have hp : ContDiffOn ℝ ∞ cuspPotential (Ioi 0) := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨fun r hr =>
      (hasDerivAt_cuspPotential hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul contDiff_id))).contDiffOn.div contDiff_id.contDiffOn
        fun r hr => (mem_Ioi.1 hr).ne').congr fun r hr => (hasDerivAt_cuspPotential hr).deriv
  obtain ⟨h0, h1⟩ := mem_puncturedPlane.1 hz
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul
    ((hp.contDiffAt (Ioi_mem_nhds (cuspRadius_pos h0 h1 i))).comp z
      (contDiffAt_cuspRadius h0 h1 i))

/-- The sections of a line kernel are smooth on the plane. -/
theorem contDiffAt_of_mem_lineKernel {N m : Fin 3 → ℤ} (hβ : ∀ i, 0 < β i) {S : ℂ → ℂ}
    (hS : S ∈ lineKernel N β fun i => (m i : ℝ) / β i) {z : ℂ} (hz : z ∈ puncturedPlane) :
    ContDiffAt ℝ ∞ S z := by
  rw [← map_poleSpace_weightMul hβ N m] at hS
  obtain ⟨F, hF, rfl⟩ := hS
  obtain ⟨hd, -⟩ := (mem_poleSpace_iff_cusp (k := fun i => (N i + m i) / β i)).mp hF
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_lineWeight N β hz).exp).mul
    (((hd.contDiffOn isOpen_puncturedPlane).contDiffAt
      (isOpen_puncturedPlane.mem_nhds hz)).restrict_scalars ℝ)

/-- **Sections of the crossing kernel.** Sections of the line kernels in one column, turned along
the fibre, are a smooth function. -/
theorem exists_valuedForm_zero_of_lineKernel (B : Manifold3.SeifertBlocks o α β a b)
    (hβ : ∀ i, 0 < β i) (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
    (k : ℤ) (j : Fin 2)
    (hQ : ∀ i, Q i ∈ lineKernel (fun l => n l i - n' l j + k * α l) β fun _ => 0)
    (hQ' : ∀ i, Q' i ∈ lineKernel (-fun l => n l i - n' l j + k * α l) β fun _ => 0) :
    ∃ h : valuedForms (𝓡 3) M MatrixValues 0, ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ i l,
      frameEntry (G p) (G' p) i l (chartFunction B h.1 p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) * (Q i p.2 + conj (Q' i p.2))
        else 0 := by
  refine (exists_valuedForm_zero_of_blocks B hβ
    (fun p => frameValue (G p) (G' p)
      (slotMatrix j fun i => fibreTurn k p.1 * (Q i p.2 + conj (Q' i p.2))))
    (fun p hp => ?_) (fun φ z hz => ?_) fun m t => ?_).imp fun h hh p hp i l => ?_
  rotate_left 3
  · rw [hh p hp, frameEntry_frameValue (hG.mem_unitaryGroup p.1 p.2 hp)
      (hG'.mem_unitaryGroup p.1 p.2 hp), slotMatrix_apply, fibreTurn]
  · have hU : (univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod (toFinite _).isClosed.isOpen_compl).mem_nhds ⟨trivial, hp⟩
    have hS : ∀ (N : Fin 3 → ℤ) (S : ℂ → ℂ), S ∈ lineKernel N β (fun _ => 0) →
        ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => S q.2) p := fun N S hS =>
      (contDiffAt_of_mem_lineKernel (m := 0) hβ (by simpa using hS)
        (mem_puncturedPlane.2 (by simpa using hp))).comp p contDiffAt_snd
    exact (contDiffAt_frameValue (hG.contDiffOn.contDiffAt hU)
      (hG'.contDiffOn.contDiffAt hU)).clm_apply ((slotMatrix j).contDiff.contDiffAt.comp _
        (contDiffAt_pi.2 fun i => ((contDiff_fibreTurn k).contDiffAt.comp _ contDiffAt_fst).mul
          ((hS _ _ (hQ i)).add (Complex.conjCLE.contDiff.contDiffAt.comp _ (hS _ _ (hQ' i))))))
  · simp only [hG.periodic φ z hz, hG'.periodic φ z hz, fibreTurn_add_two_pi]
  · obtain ⟨T, hT, he⟩ := exists_torusSection hβ hG hG' hQ hQ' m t
    refine ⟨T, hT, he.mono fun q hq s hs => ?_⟩
    subst hs
    exact hq s.2 rfl

/-- **Forms of the crossing kernel.** Sections of the line kernels of the fibre and horizontal
parts in one column, turned along the fibre, are a smooth one-form. -/
theorem exists_valuedForm_one_of_lineKernel (B : Manifold3.SeifertBlocks o α β a b)
    (hβ : ∀ i, 0 < β i) (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
    (k : ℤ) (j : Fin 2)
    (hP : ∀ i, P i ∈ lineKernel (fun l => n l i - n' l j + k * α l) β fun _ => 0)
    (hP' : ∀ i, P' i ∈ lineKernel (-fun l => n l i - n' l j + k * α l) β fun _ => 0)
    (hQ : ∀ i, Q i ∈ lineKernel (fun l => n l i - n' l j + k * α l) β
      fun l => (coneExponent β l : ℝ) / β l)
    (hQ' : ∀ i, Q' i ∈ lineKernel (-fun l => n l i - n' l j + k * α l) β
      fun l => (coneExponent β l : ℝ) / β l) :
    ∃ η : valuedForms (𝓡 3) M MatrixValues 1, ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      ∀ (v : ℝ × ℂ) (i l : Fin 2), frameEntry (G p) (G' p) i l (chartValue B η.1 v p) =
        if l = j then Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
          ((P i p.2 + conj (P' i p.2)) * (v.1 + connectionForm α β p.2 v.2 : ℝ) +
            Q i p.2 * v.2 + conj (Q' i p.2) * conj v.2)
        else 0 := by
  refine (exists_valuedForm_one_of_blocks B hβ
    (fun p => (frameValue (G p) (G' p)).comp ((slotMatrix j).comp
      (∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℂ) i).comp (fibreTurn k p.1 •
        ((P i p.2 + conj (P' i p.2)) • (Complex.ofRealCLM.comp
            (ContinuousLinearMap.fst ℝ ℝ ℂ +
              (connectionForm α β p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) +
          Q i p.2 • ContinuousLinearMap.snd ℝ ℝ ℂ +
          conj (Q' i p.2) • Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ))))))
    (fun p hp => ?_) (fun φ z hz => ?_) fun m t => ?_).imp fun η hη p hp v i l => ?_
  rotate_left 3
  · rw [hη p hp v, ContinuousLinearMap.comp_apply, frameEntry_frameValue
      (hG.mem_unitaryGroup p.1 p.2 hp) (hG'.mem_unitaryGroup p.1 p.2 hp),
      ContinuousLinearMap.comp_apply, slotMatrix_apply]
    split_ifs
    · fin_cases i <;> simp [fibreTurn] <;> ring
    · rfl
  · have hU : (univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod (toFinite _).isClosed.isOpen_compl).mem_nhds ⟨trivial, hp⟩
    obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    have hS : ∀ (N m : Fin 3 → ℤ) (S : ℂ → ℂ), S ∈ lineKernel N β (fun l => (m l : ℝ) / β l) →
        ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => S q.2) p := fun N m S hS =>
      (contDiffAt_of_mem_lineKernel hβ hS (mem_puncturedPlane.2 ⟨h0, h1⟩)).comp p contDiffAt_snd
    have hS0 : ∀ (N : Fin 3 → ℤ) (S : ℂ → ℂ), S ∈ lineKernel N β (fun _ => 0) →
        ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => S q.2) p := fun N S hS' =>
      hS N 0 S (by simpa using hS')
    have hc := Complex.conjCLE.contDiff (n := ∞)
    exact (contDiffAt_frameValue (hG.contDiffOn.contDiffAt hU)
      (hG'.contDiffOn.contDiffAt hU)).clm_comp (contDiffAt_const.clm_comp (ContDiffAt.sum fun i _ =>
        contDiffAt_const.clm_comp (((contDiff_fibreTurn k).contDiffAt.comp _ contDiffAt_fst).smul
          (((((hS0 _ _ (hP i)).add (hc.contDiffAt.comp _ (hS0 _ _ (hP' i)))).smul
            (contDiffAt_const.clm_comp (contDiffAt_const.add
              (((contDiffAt_connectionForm h0 h1).comp p contDiffAt_snd).clm_comp
                contDiffAt_const)))).add ((hS _ _ _ (hQ i)).smul contDiffAt_const)).add
            ((hc.contDiffAt.comp _ (hS _ _ _ (hQ' i))).smul contDiffAt_const)))))
  · simp only [hG.periodic φ z hz, hG'.periodic φ z hz, fibreTurn_add_two_pi]
  · obtain ⟨T, hT, he⟩ := exists_torusOneForm (fun i => hβ i) hG hG' hP hP' hQ hQ' m t
    refine ⟨T, hT, he.mono fun q hq s hs w => ?_⟩
    subst hs
    refine (hq s.2 rfl w).trans ?_
    simp only [ContinuousLinearMap.comp_apply]
    congr 2
    funext i
    fin_cases i <;> simp [torusPoint] <;> ring

end Gauge.SeifertFlow

end
