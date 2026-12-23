/-
Curves near the maps of buildings with a middle disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchMotion
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchParts
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedDiscs

/-!
# Curves near branches

Near the maps of a branch there are holomorphic curves.  They are near its discs, at their places
and scales, and the equations of these discs are zero on them.

## Main results

* `KnotContact.Gluing.BranchMap.exists_relDist_le`: the curves are near the discs.
* `KnotContact.Gluing.BranchMap.exists_form_eq_zero`: the equations are zero on them.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsFamily IsLagrangianCone relDist relDist_scaleFibre
  norm_snd_sub_le)

attribute [local instance] decidableEqMiddleParameter

/-- Maps that are near `w` after a motion near the identity are near `w`. -/
theorem eventually_norm_sub_lt {w : ℂ → Phase} (hw : ContinuousOn w {z | 0 < z.im})
    (hw0 : ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ (u : ℂ → Phase) (φ : ℂ → ℂ), SurjOn φ upperHalf upperHalf →
      (∀ z z', ‖φ z - φ z' - (z - z')‖ ≤ η * ‖z - z'‖) ∧ ‖φ 0‖ ≤ η →
        (∀ z : ℂ, ‖z‖ ≤ η⁻¹ → η ≤ z.im → relDist (u (φ z)) (w z) ≤ η) →
          ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u z - w z‖ < ε := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (2 * ε⁻¹ + 1) ∩ {z | ε / 2 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hwK := hw.mono fun z (hz : z ∈ Metric.closedBall (0 : ℂ) (2 * ε⁻¹ + 1) ∩
    {z | ε / 2 ≤ z.im}) => (half_pos hε).trans_le hz.2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hwK
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hwK) (ε / 2) (half_pos hε)
  have hε' := inv_pos.2 hε
  have hsmall {a b : ℝ} (hb : 0 < b) : ∀ᶠ η : ℝ in 𝓝[>] 0, η * a ≤ b :=
    (Tendsto.eventually_le_const hb ((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul a))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall (a := 2) one_pos, hsmall (a := 2 + 2 * ε⁻¹ + |B|)
    (half_pos hε), hsmall (a := 2 + 2 * ε⁻¹) (half_pos hd),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (2 * ε⁻¹ + 1)]
    with η (hη : 0 < η) h1 h2 h3 hinv u φ hφ hφ' hu y hy hy'
  obtain ⟨z, hz, rfl⟩ := hφ (hε.le.trans hy')
  have h4 : ‖φ z - z‖ ≤ η * (1 + ‖z‖) := by
    have h4 := norm_add_le (φ z - φ 0 - (z - 0)) (φ 0)
    rw [show φ z - φ 0 - (z - 0) + φ 0 = φ z - z by ring] at h4
    have h5 := hφ'.1 z 0
    rw [sub_zero] at h4 h5
    linarith [hφ'.2]
  have h5 : ‖z‖ ≤ 2 * ε⁻¹ + 1 := by
    have h5 := norm_sub_le (φ z) (φ z - z)
    rw [sub_sub_cancel] at h5
    nlinarith [norm_nonneg z]
  have h6 : ‖φ z - z‖ ≤ η * (2 + 2 * ε⁻¹) :=
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
  have hB0 := mul_nonneg hη.le (abs_nonneg B)
  have h7 : ε / 2 ≤ z.im := by
    have h7 := (le_abs_self _).trans ((Complex.abs_im_le_norm (φ z - z)).trans h6)
    rw [Complex.sub_im] at h7
    nlinarith
  have h8 := hd' z ⟨by simpa using h5, h7⟩ (φ z) ⟨by simpa using hy.trans (by linarith),
    (half_le_self hε.le).trans hy'⟩ (by
      rw [dist_comm, dist_eq_norm]
      linarith)
  rw [dist_eq_norm] at h8
  have h9 := hu z (h5.trans hinv) (by nlinarith)
  have h10 := norm_snd_sub_le (hw0 z ((half_pos hε).trans_le h7)) (u (φ z))
  have h11 : ‖(w z).2‖ ≤ |B| :=
    (norm_snd_le _).trans ((hB z ⟨by simpa using h5, h7⟩).trans (le_abs_self B))
  have h12 : ‖(u (φ z)).1 - (w z).1‖ ≤ relDist (u (φ z)) (w z) :=
    le_add_of_nonneg_right (by positivity)
  have h13 : ‖u (φ z) - w z‖ ≤ ε / 2 := by
    refine max_le (h12.trans (h9.trans ?_)) (h10.trans
      ((mul_le_mul h9 h11 (norm_nonneg _) hη.le).trans ?_)) <;> nlinarith [mul_pos hη hε']
  linarith [norm_sub_le_norm_sub_add_norm_sub (u (φ z)) (w z) (w (φ z))]

/-- Curves near the map of a framed piece are near it in the cylindrical metric. -/
theorem exists_relDist_le_of_isNearCurve {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}
    (U Q : Type*) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Piece U Q) (ε : ℝ) (v : ℂ → Vec) (q : U → ℝ) (g : ℂ → Phase),
      P.target ∈ 𝒯 → IsBoundedMap L P.marks C P.map → ε ≤ ρ → P.IsNearCurve L N ε v q g →
        ∀ z ∈ upperHalf \ P.marks, relDist (g (P.motion.map q z)) (P.map z) ≤ K * ε := by
  obtain ⟨ρ, hρ, K, hK, hchart⟩ := hN.exists_chart h𝒯 hL C
  refine ⟨ρ, hρ, K, by linarith, fun P ε v q g hP hPC hε hg z hz => ?_⟩
  have h1 := hchart _ hP _ (hPC.fibre_ne_zero z hz) (hPC.norm_le z hz)
  have h2 := hg.norm_le z hz
  have h3 := (h1.2.1 (v z) 0 (h2.trans hε) (by simpa using hρ.le)).2
  rw [nearby_zero, sub_zero] at h3
  rw [hg.map_eq z hz]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- The equations of a piece that is put into another one read values at its scale. -/
theorem Piece.sum_form_eq_zero_iff {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*}
    {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)} {x lam : ι → ℝ} {δ : ℝ} {T : Target}
    {u : ℂ → Phase} {i : ι} (hl : 0 < lam i) {j : Q' i} {v : ℂ → Vec} :
    (((P₀.glue P x lam δ T u).form (.inr ⟨i, j⟩)).sum fun z ℓ => ℓ (v z)) = 0 ↔
      (((P i).form j).sum fun z ℓ => ℓ (v (x i + lam i * z))) = 0 := by
  have hl' : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h : (((P₀.glue P x lam δ T u).form (.inr ⟨i, j⟩)).sum fun z ℓ => ℓ (v z)) =
      (lam i ^ δ)⁻¹ * (((P i).form j).sum fun z ℓ => ℓ (v (lam i * z + x i))) := by
    refine (Finsupp.sum_smul_index' (by simp)).trans ?_
    rw [Finsupp.sum_mapDomain_index_inj fun a b hab => by simpa [hl'] using hab]
    exact (Finset.mul_sum _ _ _).symm
  simp only [add_comm (x i : ℂ)]
  rw [h, mul_eq_zero, or_iff_right (inv_pos.2 (Real.rpow_pos_of_pos hl δ)).ne']

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι]
  [DecidableEq ι] {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k₀ k₁ n₀ n₁ : ℕ}
  {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- A map near a branch as a piece. -/
abbrev BranchMap.piece (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T) (s : ℝ) :
    Piece (BranchParameter k₀ k₁ k') (Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) :=
  branchPiece D₀ D₁ E p₀ p δ (M.scale s) (M.scale' s) T (M.middle s) (M.map s)

omit [DecidableEq ι] in
/-- The equations of a map near a branch read the values of its discs at their places and scales. -/
theorem sum_form_branchPiece_iff {l : ℝ} {lam : ι → ℝ} {w u : ℂ → Phase} {v : ℂ → Vec} (hl : 0 < l)
    (hlam : ∀ i, 0 < lam i) : (∀ j, (((branchPiece D₀ D₁ E p₀ p δ l lam T w u).form j).sum
      fun z ℓ => ℓ (v z)) = 0) ↔ (∀ j, ((D₀.form j).sum fun z ℓ => ℓ (v z)) = 0) ∧
        (∀ j, ((D₁.form j).sum fun z ℓ => ℓ (v (D₀.point p₀ + l * z))) = 0) ∧ ∀ i j,
          (((E i).form j).sum fun z ℓ =>
            ℓ (v (D₀.point p₀ + l * (D₁.point (p i) + lam i * z)))) = 0 := by
  have h1 (j) := Piece.sum_form_eq_zero_iff (P₀ := D₀.closedPiece)
    (P := fun _ : Unit => middlePiece D₁ E p δ lam T w) (x := fun _ => D₀.point p₀) (δ := δ)
    (T := T) (u := u) (lam := fun _ => l) (i := ()) hl (j := j) (v := v)
  have h2 (i j) := Piece.sum_form_eq_zero_iff (P₀ := D₁.openPiece) (P := fun i => (E i).openPiece)
    (x := fun i => D₁.point (p i)) (δ := δ) (T := T) (u := w)
    (v := fun z => v (D₀.point p₀ + l * z)) (hlam i) (j := j)
  refine ⟨fun h => ⟨fun j => h (.inl j), fun j => (h1 (.inl j)).1 (h (.inr ⟨(), .inl j⟩)),
    fun i j => (h2 i j).1 ((h1 (.inr ⟨i, j⟩)).1 (h (.inr ⟨(), .inr ⟨i, j⟩⟩)))⟩, ?_⟩
  rintro ⟨h₀, h₁, h'⟩ (j | ⟨⟨⟩, j | ⟨i, j⟩⟩)
  · exact h₀ j
  · exact (h1 (.inl j)).2 (h₁ j)
  · exact (h1 (.inr ⟨i, j⟩)).2 ((h2 i j).2 (h' i j))

omit [Fintype ι] [DecidableEq ι] in
/-- In the end the target is that of the middle disc at a given point of it. -/
theorem IsBranch.eventually_acs_eq (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) {z : ℂ}
    (hz : 0 < z.im) : ∀ᶠ s in atTop,
      (T.scale (Real.exp (-(σ * s)))).acs (D₁.map z) = D₁.target.acs (D₁.map z) := by
  obtain ⟨b, -, hb, hT⟩ := h.isBelow
  have h1 : ∀ᶠ s in atTop, b * ‖(D₁.map z).2‖ ≤ Real.exp (σ * s) := by
    obtain rfl | ⟨rfl, -⟩ := hb
    · exact .of_forall fun s => by rw [zero_mul]; positivity
    · simpa using Real.tendsto_exp_atTop.eventually_ge_atTop _
  exact h1.mono fun s hs => (hT _ _ (h.isEndDisc_middle.contDiffOn.2 z hz) hs).1

variable (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
  (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hV : IsSetting 𝒯 L R V)
  (hN : IsRetraction L N)
include h hV hN

/-- **Curves near the maps of a branch are near its discs**, after their motions. -/
theorem BranchMap.exists_relDist_le {η : ℝ} (hη : 0 < η) (C : ℝ) : ∃ ε > 0, ∀ᶠ s in atTop,
    ∀ v θ₀ θ₁ θ' g x t x' t', (M.piece s).IsNearCurve L N ε v
      (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ') g →
    IsBranchMotion D₀ D₁ E p₀ p M.radius M.size (M.scale s) (M.scale' s) ((M.piece s).motion.map
      (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ')) θ₀ θ₁ θ' x t x' t' →
    (∀ z : ℂ, ‖z‖ ≤ C → η ≤ z.im →
      relDist (g (D₀.closedPiece.motion.map θ₀ z)) (D₀.map z) ≤ η) ∧
    (∀ z : ℂ, ‖z‖ ≤ C → η ≤ z.im → relDist (scaleFibre (Real.exp (σ * s))
      (g (x + t * D₁.openPiece.motion.map θ₁ z))) (D₁.map z) ≤ η) ∧
    ∀ i, ∀ z : ℂ, ‖z‖ ≤ C → η ≤ z.im →
      relDist (g (x' i + t' i * (E i).openPiece.motion.map (θ' i) z)) ((E i).map z) ≤ η := by
  obtain ⟨_, B, _, hF⟩ := M.exists_isFramed
  obtain ⟨ρ, hρ, K, hK, hnear⟩ := exists_relDist_le_of_isNearCurve (BranchParameter k₀ k₁ k')
    (Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone hN B
  obtain ⟨η₁, hη₁, hη₁', hη₁''⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧ 3 * η₁ ≤ η :=
    ⟨min 1 (η / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 3)]⟩
  refine ⟨min ρ (η₁ / (K + 1)), by positivity, ?_⟩
  have hKη : K * min ρ (η₁ / (K + 1)) ≤ η₁ := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hfar {z : ℂ} (hz : η ≤ z.im) (a : ℝ) : η ≤ ‖z - a‖ :=
    hz.trans (by simpa using Complex.im_le_norm (z - a))
  obtain ⟨A, hA, hAM, hAC, hAp⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop
    (2 * M.size)).and ((eventually_ge_atTop C).and (eventually_all.2 fun i =>
      eventually_ge_atTop (|D₁.point (p i)| + 1))))).exists
  obtain ⟨η₂, hη₂, hη₂', hη₂r, hη₂1⟩ : ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ < η ∧ η₂ ≤ M.radius ∧ η₂ ≤ 1 :=
    ⟨min (η / 2) (min M.radius 1), lt_min (half_pos hη) (lt_min M.radius_pos.1 one_pos),
      (min_le_left _ _).trans_lt (half_lt_self hη), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmul {l a : ℝ} (hl : 0 < l) (hl' : A * √l ≤ η₂) (ha : a ≤ A) :
      a * √l ≤ η₂ ∧ a * l ≤ η₂ := by
    have h1 := Real.sqrt_nonneg l
    have h3 := (mul_le_mul_of_nonneg_right ha h1).trans hl'
    refine ⟨h3, ?_⟩
    rw [← Real.mul_self_sqrt hl.le, ← mul_assoc]
    exact (mul_le_mul h3 ((le_mul_of_one_le_left h1 hA).trans (hl'.trans hη₂1)) h1
      hη₂.le).trans_eq (mul_one _)
  have hΛ := one_pos.trans M.one_lt_margin
  have hexp {l : ℝ} (hl : 0 < l) (hl' : A * √l ≤ η₂) {z : ℂ} (hz : η ≤ z.im) (a : ℝ) :
      Real.exp (-M.margin) * √l < ‖z - a‖ :=
    (mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.2 (neg_nonpos.2 hΛ.le)).trans hA)
      (Real.sqrt_nonneg l)).trans_lt (hl'.trans_lt (hη₂'.trans_le (hfar hz a)))
  have hpos {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ D.marks :=
    ⟨hz.le, fun h1 => (MarkedDisc.isMarking.2 z h1).not_gt hz⟩
  filter_upwards [hF, M.eventually_relDist_le h hV hη₁, M.eventually_scale_le hη₂ A]
    with s hs h1 h2 v θ₀ θ₁ θ' g x t x' t' hg hm
  have key {y : Phase} {w : ℂ} (hw : 0 < w.im) (hy : y.2 ≠ 0) (h2 : relDist (M.map s w) y ≤ η₁) :
      relDist (g ((M.piece s).motion.map (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ') w))
        y ≤ η := by
    have hw' : w ∈ upperHalf \ (M.piece s).marks :=
      ⟨hw.le, fun h3 => (hs.isAdmissible.isMarking.2 w h3).not_gt hw⟩
    have h3 := hnear _ _ _ _ _ hs.mem hs.isBoundedMap (min_le_left _ _) hg w hw'
    exact (Compactness.relDist_le_add (hs.isBoundedMap.fibre_ne_zero w hw') hy (h3.trans hKη) h2
      hη₁').trans (by linarith)
  obtain ⟨hl, hl'⟩ := M.scale_pos s
  have hσ := Real.exp_pos (σ * s)
  have h1Λ := Real.one_lt_exp_iff.2 hΛ
  refine ⟨fun z hz hz' => ?_, fun z hz hz' => ?_, fun i z hz hz' => ?_⟩ <;>
    have hz0 := hη.trans_le hz'
  · rw [← hm.map_first z ((hmul hl h2.1 hAM).2.trans (hη₂'.le.trans (hfar hz' _)))]
    exact key hz0 (h.isEndDisc.contDiffOn.2 z hz0) (h1.1 z hz0.le (hexp hl h2.1 hz' _))
  · obtain ⟨h3, h4⟩ := hmul hl h2.1 (hz.trans hAC)
    rw [mul_comm] at h3 h4
    rw [← hm.map_middle z hz0.le (h4.trans hη₂r) fun i => (hmul (hl' i) (h2.2 i)
      (by linarith)).2.trans (hη₂'.le.trans (hfar hz' _))]
    have h5 := key (y := scaleFibre (Real.exp (-(σ * s))) (D₁.map z))
      (w := D₀.point p₀ + M.scale s * z) (by simpa using mul_pos hl hz0)
      (smul_ne_zero (Real.exp_pos _).ne' (h.isEndDisc_middle.contDiffOn.2 z hz0))
      (h1.2.1 z (hpos hz0) ((h3.trans hη₂1).trans_lt h1Λ) fun i => hexp (hl' i) (h2.2 i) hz' _)
    rwa [← relDist_scaleFibre hσ, Real.exp_neg, scaleFibre_scaleFibre_inv hσ.ne'] at h5
  · obtain ⟨h3, h4⟩ := hmul (hl' i) (h2.2 i) (hz.trans hAC)
    rw [mul_comm] at h3 h4
    rw [← hm.map_last i z hz0.le (h4.trans hη₂r)]
    · exact key (by simpa using mul_pos hl (mul_pos (hl' i) hz0))
        ((h.isEndDisc_last i).contDiffOn.2 z hz0)
        (h1.2.2 i z (hpos hz0) ((h3.trans hη₂1).trans_lt h1Λ))
    · refine le_trans ?_ ((hmul hl h2.1 (hAp i)).2.trans hη₂r)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hl.le
      · rw [Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, Complex.norm_of_nonneg (hl' i).le]
        exact h4.trans hη₂1

/-- The values of curves near the maps of a branch where the equations of its discs read them, in
the charts along these discs. -/
theorem BranchMap.exists_nearby_eq : ∃ r > 0, ∀ᶠ s in atTop, ∀ ε ≤ r,
    ∀ (v : ℂ → Vec) θ₀ θ₁ θ' (g : ℂ → Phase) x t x' t',
    (∀ z ∈ upperHalf \ (M.piece s).marks, ‖v z‖ ≤ ε ∧
      g ((M.piece s).motion.map (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ') z) =
        nearby N T.acs (M.map s z) (v z)) →
    IsBranchMotion D₀ D₁ E p₀ p M.radius M.size (M.scale s) (M.scale' s) ((M.piece s).motion.map
      (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ')) θ₀ θ₁ θ' x t x' t' →
    (∀ j, ∀ z ∈ (D₀.form j).support,
      ‖v z‖ ≤ ε ∧ nearby N D₀.target.acs (D₀.map z) (v z) = g z) ∧
    (∀ j, ∀ z ∈ (D₁.form j).support, ‖v (D₀.point p₀ + M.scale s * z)‖ ≤ ε ∧
      nearby N D₁.target.acs (D₁.map z) (v (D₀.point p₀ + M.scale s * z)) =
        scaleFibre (Real.exp (σ * s)) (g (x + t * z))) ∧
    ∀ i j, ∀ z ∈ ((E i).form j).support,
      ‖v (D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * z))‖ ≤ ε ∧
      nearby N (E i).target.acs ((E i).map z)
        (v (D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * z))) =
          g (x' i + t' i * z) := by
  obtain ⟨_, B, _, hF⟩ := M.exists_isFramed
  obtain ⟨r, hr, K, hK, hchart⟩ := hN.exists_chart hV.isFamily hV.isLagrangianCone B
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  have hacs : ∀ᶠ s in atTop, ∀ j, ∀ z ∈ (D₁.form j).support,
      (T.scale (Real.exp (-(σ * s)))).acs (D₁.map z) = D₁.target.acs (D₁.map z) :=
    eventually_all.2 fun j => (D₁.form j).support.eventually_all.2 fun z hz =>
      h.eventually_acs_eq (hD₁.1.form_mem j z hz).1
  refine ⟨r, hr, ?_⟩
  filter_upwards [hF, M.eventually_eq M.size, hacs, M.eventually_isSmall]
    with s hF hM hacs hs ε hε v θ₀ θ₁ θ' g x t x' t' hg hm
  obtain ⟨hl, hl'⟩ := M.scale_pos s
  have hr := M.radius_pos.1
  have e1 : 2 * M.size * M.scale s ≤ M.radius := by linarith [hs.1.2]
  have e2 i : M.size * M.scale' s i ≤ M.radius := by linarith [(hs.2 i).2.2]
  have hpos {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ (M.piece s).marks :=
    ⟨hz.le, fun h1 => (hF.isAdmissible.isMarking.2 z h1).not_gt hz⟩
  have hmul {y : ℂ} (hy : ‖y‖ ≤ 2 * M.size) : M.scale s * ‖y‖ ≤ M.radius := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hy hl.le).trans e1
  refine ⟨fun j z hz => ?_, fun j z hz => ?_, fun i j z hz => ?_⟩
  · obtain ⟨hz0, hzD, hzp⟩ := hD₀.1.form_mem j z hz
    have hfar := M.isNest.le_form () j z hz
    obtain ⟨hv, h1⟩ := hg z (hpos hz0)
    refine ⟨hv, ?_⟩
    rw [hm.map_first z (e1.trans hfar), MarkedDisc.closedPiece_map_of_mem hD₀.1 _ hzD.le
      fun i => (hzp i).le, hM.1 z hfar] at h1
    rw [h1]
    exact nearby_congr (h.isSame.1.1 (h.isEndDisc.contDiffOn.2 z hz0)).symm _
  · obtain ⟨hz0, -, hzp⟩ := hD₁.1.form_mem j z hz
    have hz' := M.isNest.form_le () j z hz
    have hfar i := M.isNest_middle.le_form i j z hz
    have hz1 : 0 < (D₀.point p₀ + M.scale s * z : ℂ).im := by simpa using mul_pos hl hz0
    obtain ⟨hv, h1⟩ := hg _ (hpos hz1)
    refine ⟨hv, ?_⟩
    have h2 : ‖(M.map s (D₀.point p₀ + M.scale s * z)).1‖ ≤ B :=
      hF.isBoundedMap.norm_le _ (hpos hz1)
    have hy := h.isEndDisc_middle.contDiffOn.2 z hz0
    have hc := Real.exp_pos (-(σ * s))
    rw [hm.map_middle z hz0.le (hmul (by linarith [norm_nonneg z])) fun i =>
      (e2 i).trans (hfar i), MarkedDisc.openPiece_map_of_le hD₁.1 _ fun i => (hzp i).le] at h1
    rw [hM.2.1 z hz' hfar] at h1 h2
    rw [h1, nearby_scaleFibre hN hc hy ((hchart _ (hV.isFamily.scale_mem _ h.mem.1 _ hc) _ hy
      h2).1 _ (hv.trans hε)).1, Real.exp_neg, scaleFibre_scaleFibre_inv (Real.exp_pos _).ne',
      ← Real.exp_neg]
    exact nearby_congr (hacs j z hz).symm _
  · obtain ⟨hz0, -, hzp⟩ := (hE i).1.form_mem j z hz
    have hz' := M.isNest_middle.form_le i j z hz
    have hz1 : 0 < (D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * z) : ℂ).im := by
      simpa using mul_pos hl (mul_pos (hl' i) hz0)
    obtain ⟨hv, h1⟩ := hg _ (hpos hz1)
    refine ⟨hv, ?_⟩
    have h2 : M.scale' s i * ‖z‖ ≤ M.size :=
      (mul_le_of_le_one_left (norm_nonneg z) (hs.2 i).2.1).trans hz'
    have h3 : M.scale' s i * ‖z‖ ≤ M.radius := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hz' (hl' i).le).trans (e2 i)
    have h4 : ‖(D₁.point (p i) + M.scale' s i * z : ℂ)‖ ≤ 2 * M.size := by
      rw [two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real]
        exact M.isNest_middle.abs_le i
      · rwa [norm_mul, Complex.norm_of_nonneg (hl' i).le]
    rw [hm.map_last i z hz0.le h3 (hmul h4),
      MarkedDisc.openPiece_map_of_le (hE i).1 _ fun i => (hzp i).le, hM.2.2 i z hz'] at h1
    rw [h1]
    exact nearby_congr ((h.isSame.2 i).1 ((h.isEndDisc_last i).contDiffOn.2 z hz0)).symm _

/-- **The equations of the discs of a branch are zero** on the curves near its maps, in the charts
along these discs. -/
theorem BranchMap.exists_form_eq_zero : ∃ r > 0, ∀ᶠ s in atTop, ∀ ε ≤ r,
    ∀ v θ₀ θ₁ θ' g x t x' t', (M.piece s).IsNearCurve L N ε v
      (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ') g →
    IsBranchMotion D₀ D₁ E p₀ p M.radius M.size (M.scale s) (M.scale' s) ((M.piece s).motion.map
      (branchParameters δ (M.scale s) (M.scale' s) θ₀ θ₁ θ')) θ₀ θ₁ θ' x t x' t' →
    (∃ w : ℂ → Vec, (∀ j, ∀ z ∈ (D₀.form j).support,
      ‖w z‖ ≤ ε ∧ nearby N D₀.target.acs (D₀.map z) (w z) = g z) ∧
        ∀ j, ((D₀.form j).sum fun z ℓ => ℓ (w z)) = 0) ∧
    (∃ w : ℂ → Vec, (∀ j, ∀ z ∈ (D₁.form j).support, ‖w z‖ ≤ ε ∧
      nearby N D₁.target.acs (D₁.map z) (w z) = scaleFibre (Real.exp (σ * s)) (g (x + t * z))) ∧
        ∀ j, ((D₁.form j).sum fun z ℓ => ℓ (w z)) = 0) ∧
    ∀ i, ∃ w : ℂ → Vec, (∀ j, ∀ z ∈ ((E i).form j).support,
      ‖w z‖ ≤ ε ∧ nearby N (E i).target.acs ((E i).map z) (w z) = g (x' i + t' i * z)) ∧
        ∀ j, (((E i).form j).sum fun z ℓ => ℓ (w z)) = 0 := by
  obtain ⟨r, hr, h1⟩ := M.exists_nearby_eq h hV hN
  refine ⟨r, hr, h1.mono fun s h1 ε hε v θ₀ θ₁ θ' g x t x' t' hg hm => ?_⟩
  obtain ⟨h₀, h₁, h'⟩ := h1 ε hε v θ₀ θ₁ θ' g x t x' t'
    (fun z hz => ⟨hg.norm_le z hz, hg.map_eq z hz⟩) hm
  obtain ⟨hf₀, hf₁, hf'⟩ := (sum_form_branchPiece_iff (M.scale_pos s).1 (M.scale_pos s).2).1
    hg.form_eq_zero
  exact ⟨⟨_, h₀, hf₀⟩, ⟨_, h₁, hf₁⟩, fun i => ⟨_, h' i, hf' i⟩⟩

end KnotContact.Gluing

end
