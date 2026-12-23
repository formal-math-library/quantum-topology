/-
The charge of the first connection on the cylinder over a slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveTurn

/-!
# The charge of the first connection

The first connection on the cylinder is zero on the left and flat on the right.  Its charge is minus
the number of the zeros of a function which carries one end to the other in the direction of the
circle, counted with signs.  There are two zeros, and both have the sign minus one.  So the charge
is two.

## Main results

* `FurtherProofs.PropertyP.charge_curveStart`: the charge is two.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- A function is regular where the determinant of its derivatives does not vanish. -/
theorem isRegularAt_of_det_ne_zero [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    {v : M → ℍ[ℝ]} {x : M} (h : v x = 0 →
      quaternionBasis.det (fun l => frameDeriv e l v x) ≠ 0) : IsRegularAt I v x :=
  fun hx => by
    have h1 := (quaternionBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (h hx))).1
    let b := he.toBasisAt (mem_univ x)
    refine (injective_iff_map_eq_zero (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x)).2 fun w hw => ?_
    have h2 : ∑ l, b.repr w l • frameDeriv e l v x = 0 := by
      have h4 := congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x) (b.sum_repr w)
      rw [hw, map_sum] at h4
      refine (Finset.sum_congr rfl fun l _ => ?_).trans h4
      rw [map_smul, he.toBasisAt_coe]
      rfl
    have h3 := Fintype.linearIndependent_iff.1 h1 _ h2
    refine b.ext_elem fun l => ?_
    rw [h3, map_zero]
    rfl

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  [MulAction (Fin 2 → ℤˣ) M] {τ : M → ℝ} {P : ℂ × curveRoots.Cover → M} {a : Fin 2 → ℤˣ}
  (hP : IsStripCover a (coverFrame n u) e τ P)

/-- The derivatives of a function on the cylinder. -/
private theorem frameDeriv_descend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ × curveRoots.Cover → V} (hF : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ F)
    (hF0 : IsStripFun a F) (i : Fin 4) {z : ℂ × curveRoots.Cover} (hz : |z.1.im| < 3 / 4) :
    frameDeriv e i (hP.descend F) (P z) = frameDeriv (coverFrame n u) i F z := by
  rw [← frameDeriv_eq_of_mfderiv (hP.isLocalDiffeomorph.mdifferentiable (by simp) z)
    (hP.mfderiv_eq z i) ((hP.contMDiff_descend hF hF0 _).mdifferentiableAt (by simp))]
  unfold frameDeriv
  rw [(hP.eventually_descend hF0 hz).mfderiv_eq]
  rfl

variable (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) [T2Space M]
  [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M]

include hn hu in
/-- **The charge** of the first connection, for a covering with a strip. -/
theorem charge_curveStart_of_isStripCover (hτ : IsExhaustion e fun x => √(1 + τ x ^ 2))
    (ha : a 0 = -1) : charge he (curveStart hP) = 2 := by
  obtain ⟨R, hR, hz⟩ := exists_forall_norm_curveTurn
  have hA := isConnection_curveStart hn hP
  have hT : ∀ x, √(1 + R ^ 2) < √(1 + τ x ^ 2) → R < |τ x| := fun x hx => by
    have h1 := (Real.sqrt_lt_sqrt_iff (by positivity)).1 hx
    have h2 := sq_lt_sq.1 ((add_lt_add_iff_left 1).1 h1)
    rwa [abs_of_nonneg (by linarith)] at h2
  have hG := isStripFun_curveTurn ha
  set χ : ℝ → ℝ := Real.smoothTransition
  let F : ℂ × curveRoots.Cover → ℍ[ℝ] := fun z => 1 + curveTurn z
  let W : ℂ × curveRoots.Cover → ℍ[ℝ] := fun z => (1 - χ z.1.re) • 1 + χ z.1.re • curveTurn z
  have hF : IsStripFun a F := fun w p h1 h2 => congrArg (1 + ·) (hG w p h1 h2)
  have hW : IsStripFun a W := fun w p h1 h2 => by
    simp only [W]
    rw [hG w p h1 h2]
    simp
  have hχ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun z : ℂ × curveRoots.Cover => χ z.1.re :=
    (Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff).comp_contMDiff contMDiff_fst
  have hFs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ F :=
    contMDiff_const.add contMDiff_curveTurn
  have hWs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ W :=
    ((contMDiff_const.sub hχ).smul contMDiff_const).add (hχ.smul contMDiff_curveTurn)
  -- the determinants
  have hdet : ∀ z : ℂ × curveRoots.Cover, |z.1.im| < 3 / 4 → hP.descend F (P z) = 0 →
      quaternionBasis.det (fun l => frameDeriv e l (hP.descend F) (P z)) < 0 := fun z hz h0 => by
    have h1 : curveTurn z = -1 := by
      rw [hP.descend_apply hF hz] at h0
      exact eq_neg_of_add_eq_zero_right h0
    refine lt_of_eq_of_lt (congrArg _ (funext fun l => ?_)) (det_frameDeriv_curveTurn_neg hn hu h1)
    rw [frameDeriv_descend hP hFs hF l hz]
    refine (frameDeriv_fun_add (coverFrame n u) l mdifferentiableAt_const
      ((contMDiff_curveTurn z).mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_fun_const, zero_add]
  refine (charge_eq_neg_finsum_of_defect he hτ (fun i => (hA i).1) (fun i => (hA i).2.1) ?_
    (B := 0) (fun _ => contMDiff_const) (fun _ _ => rfl) ?_ (C := curveStart hP)
    (fun i => (hA i).1) (fun i => (hA i).2.1) (T := √(1 + R ^ 2)) ?_
      (hP.contMDiff_descend hWs hW) ?_ (hP.contMDiff_descend hFs hF) ?_ ?_ ?_ ?_).trans ?_
  · have := isLocallyFiniteMeasure_frameVolume he
    refine (continuous_energyDensity he fun i => (hA i).1).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hτ.isCompact_le (√(1 + R ^ 2))) fun x hx => ?_)
    have h1 := hT x (not_le.1 hx)
    simp [energyDensity, curvature_curveStart hn hu hP he _ _ (hR.trans_lt h1)]
  · exact fun x => by simp [chargeDensity, curvature_zero]
  · exact fun x hx i j => ⟨curvature_zero he i j x,
      curvature_curveStart hn hu hP he i j (hR.trans_lt (hT x hx))⟩
  · intro x hx
    obtain ⟨z, hz', rfl⟩ := hP.exists_eq_lt x
    have h1 := hT _ hx
    rw [hP.height] at h1
    have hn1 := hn.sum_mul_self (curveRoots.proj z.2)
    refine ⟨Fin.cons 0 fun k => n k (curveRoots.proj z.2), fun h0 => ?_, ?_, ?_⟩
    · have h2 : ∀ k, n k (curveRoots.proj z.2) = 0 := fun k => congrFun h0 k.succ
      simp [h2] at hn1
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, defect, Pi.zero_apply, mul_zero,
        sub_zero, frameDeriv_descend hP hWs hW _ hz', hP.descend_apply hW hz', smul_add,
        Finset.sum_add_distrib, curveStart, hP.descend_apply (isStripFun_stripStart a _) hz',
        ← smul_mul_assoc, ← Finset.sum_mul]
      rw [sum_smul_stripStart hn]
      have hcr : ContinuousAt (fun z : ℂ × curveRoots.Cover => z.1.re) z :=
        (Complex.continuous_re.comp continuous_fst).continuousAt
      rcases lt_abs.1 h1 with h2 | h2
      · have h3 : W =ᶠ[𝓝 z] curveTurn := by
          filter_upwards [continuousAt_const.eventually_lt hcr (show 1 < z.1.re by linarith)]
            with z' hz''
          have h4 : χ z'.1.re = 1 := Real.smoothTransition.one_of_one_le (le_of_lt hz'')
          simp [W, h4]
        have h4 : ∀ k : Fin 3, frameDeriv (coverFrame n u) k.succ W z =
            frameDeriv (coverFrame n u) k.succ curveTurn z := fun k => by
          unfold frameDeriv
          rw [h3.mfderiv_eq]
          rfl
        simp only [h4]
        rw [sum_smul_frameDeriv_curveTurn hn, h3.eq_of_nhds, windingRate_of_lt_re (by linarith)]
        simp
      · have h3 : W =ᶠ[𝓝 z] fun _ => 1 := by
          filter_upwards [hcr.eventually_lt continuousAt_const (show z.1.re < 0 by linarith)]
            with z' hz''
          have h4 : χ z'.1.re = 0 := Real.smoothTransition.zero_of_nonpos (le_of_lt hz'')
          simp [W, h4]
        have h4 : ∀ k : Fin 3, frameDeriv (coverFrame n u) k.succ W z = 0 := fun k => by
          refine Eq.trans ?_ (frameDeriv_fun_const (coverFrame n u) k.succ (1 : ℍ[ℝ]) z)
          unfold frameDeriv
          rw [h3.mfderiv_eq]
          rfl
        simp [h4, windingRate_of_re_lt (show z.1.re < -3 / 2 by linarith)]
    · have h2 : ContDiff ℝ ∞ fun w : ℂ => √(1 + w.re ^ 2) :=
        (contDiff_const.add (Complex.reCLM.contDiff.pow 2)).sqrt fun w => by positivity
      have h3 : ∀ i, frameDeriv e i (fun x => √(1 + τ x ^ 2)) (P z) =
          frameDeriv (coverFrame n u) i (fun z => √(1 + z.1.re ^ 2)) z := fun i => by
        rw [← frameDeriv_eq_of_mfderiv (hP.isLocalDiffeomorph.mdifferentiable (by simp) z)
          (hP.mfderiv_eq z i) (hτ.contMDiff.mdifferentiableAt (by simp))]
        simp only [hP.height]
      have h4 : frameDeriv planeFrame 1 (fun w : ℂ => √(1 + w.re ^ 2)) z.1 = 0 := by
        have h5 : DifferentiableAt ℝ (fun t : ℝ => √(1 + t ^ 2)) z.1.re :=
          ((differentiableAt_const 1).add (differentiableAt_id.pow 2)).sqrt
            (by positivity : (0 : ℝ) < 1 + z.1.re ^ 2).ne'
        have h6 := h5.hasFDerivAt.comp z.1 Complex.reCLM.hasFDerivAt
        refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h6.hasMFDerivAt.mfderiv).trans ?_
        simp
      have h5 := fun i => frameDeriv_stableFrame_comp_fst (p := planeFrame)
        (n := fun i p => n i (curveRoots.proj p)) (u := curveRoots.liftFrame u) (w := z)
        (h2.contMDiff.mdifferentiableAt (by simp)) i
      rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h3]
      refine (congrArg (_ * ·) (h5 k.succ)).trans ?_
      rw [h4]
      simp
  · intro x hx
    obtain ⟨z, hz', rfl⟩ := hP.exists_eq_lt x
    have h1 := hT _ hx
    rw [hP.height] at h1
    rw [hP.descend_apply hF hz', hP.descend_apply hW hz']
    rcases lt_abs.1 h1 with h2 | h2
    · have h3 : χ z.1.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simpa [F, W, h3] using (hz z).1 h2
    · have h3 : χ z.1.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simpa [F, W, h3] using (hz z).2 (by linarith)
  · exact fun x => isRegularAt_of_det_ne_zero he fun h0 => by
      obtain ⟨z, hz, rfl⟩ := hP.exists_eq_lt x
      exact (hdet z hz h0).ne
  · exact fun i => by simp
  · exact fun i => by simp
  · obtain ⟨t₀, p₀, h1⟩ := exists_forall_curveTurn_eq_neg_one_iff
    set g₀ : Fin 2 → ℤˣ := ![-1, 1]
    have h2 : ∀ p : curveRoots.Cover, |((t₀ : ℂ), p).1.im| < 3 / 4 := fun p => by
      rw [Complex.ofReal_im, abs_zero]
      norm_num
    have h3 : ∀ z : ℂ × curveRoots.Cover, |z.1.im| < 3 / 4 → (hP.descend F (P z) = 0 ↔
        z = ((t₀ : ℂ), p₀) ∨ z = ((t₀ : ℂ), g₀ • p₀)) := fun z hz' => by
      rw [hP.descend_apply hF hz', ← h1]
      show 1 + curveTurn z = 0 ↔ _
      rw [add_comm, eq_neg_iff_add_eq_zero]
    have h4 : {x | hP.descend F x = 0} = {P ((t₀ : ℂ), p₀), P ((t₀ : ℂ), g₀ • p₀)} := by
      ext x
      obtain ⟨z, hz', rfl⟩ := hP.exists_eq_lt x
      constructor
      · intro h
        exact ((h3 z hz').1 h).imp (congrArg P) (congrArg P)
      · rintro (h | h)
        · exact (congrArg _ h).trans ((h3 _ (h2 _)).2 (Or.inl rfl))
        · exact (congrArg _ h).trans ((h3 _ (h2 _)).2 (Or.inr rfl))
    have h5 : P ((t₀ : ℂ), p₀) ≠ P ((t₀ : ℂ), g₀ • p₀) := fun h => by
      have h6 := hP.eq_of_lt h (by simp)
      have h7 := RootData.eq_one_of_smul_eq (congrArg Prod.snd h6).symm
      have h8 : (-1 : ℤˣ) = 1 := congrFun h7 0
      exact absurd h8 (by decide)
    rw [h4, finsum_mem_pair h5, sign_neg (hdet _ (h2 _) ((h3 _ (h2 _)).2 (Or.inl rfl))),
      sign_neg (hdet _ (h2 _) ((h3 _ (h2 _)).2 (Or.inr rfl)))]
    norm_num

variable {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {l : Fin 3} {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)

include hn hu in
/-- **The charge of the first connection** on the cylinder over a slice is two. -/
theorem charge_curveStart (hl : l ≠ 1) : charge he (curveStart (isStripCover_curve h hr hj)) = 2 :=
  charge_curveStart_of_isStripCover _ hn hu he hj.isExhaustion (by
    fin_cases l <;> simp [endSign, endDegree] at hl ⊢)

end FurtherProofs.PropertyP
