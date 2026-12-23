import Canon.Lemmas.HigherFusion.Ribbon.Examples.FrameLoops

/-!
# Linear sheets with frames up to homotopy

A small linear map of the plane with a path of frames from its block to the unit is the datum of
a flat linear sheet.  Two such data are linked by homotopies exactly as far as the sign of the
determinant allows: the map moves to a standard one taking its path along, near time zero the
path is made a standard one, and the loop between two such paths is a number of turns, which is
undone by turning the map.

## Main definitions and results

* `HigherFusion.LinearFrame`: the data.
* `HigherFusion.LinearFrame.Linked`: homotopy in finitely many steps.
* `HigherFusion.LinearFrame.linked_of_det`: data with one sign are linked.
-/

open Set Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace HigherFusion

/-- A path of frames from the block of a map of the plane to the unit. -/
def IsFramePath (L : Matrix (Fin 2) (Fin 2) ℝ)
    (γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Continuous γ ∧ γ 0 = blockMatrix L 0 ∧ γ 1 = 1 ∧ ∀ s, 0 < s → 0 < (γ s).det

/-- A small map of the plane with a path of frames. -/
structure LinearFrame where
  /-- The map of the plane. -/
  map : Matrix (Fin 2) (Fin 2) ℝ
  /-- The path of frames. -/
  path : unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  small : IsSmall map
  isFramePath : IsFramePath map path

namespace LinearFrame

/-- One homotopy of linear data. -/
def Step (a b : LinearFrame) : Prop :=
  ∃ (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (Γ : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ),
    (∀ i j, ContDiff ℝ ∞ fun t => L t i j) ∧ Continuous (Function.uncurry Γ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSmall (L t) ∧ IsFramePath (L t) (Γ t)) ∧
      L 0 = a.map ∧ Γ 0 = a.path ∧ L 1 = b.map ∧ Γ 1 = b.path

/-- Homotopy of linear data in finitely many steps. -/
def Linked : LinearFrame → LinearFrame → Prop :=
  Relation.EqvGen Step

/-- Linked frames compose. -/
theorem Linked.trans {a b c : LinearFrame} (h : a.Linked b) (h' : b.Linked c) : a.Linked c :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Linking is symmetric. -/
theorem Linked.symm {a b : LinearFrame} (h : a.Linked b) : b.Linked a :=
  Relation.EqvGen.symm _ _ h

/-- The path is carried along every path of small maps. -/
theorem exists_step_map (a : LinearFrame) {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ i j, ContDiff ℝ ∞ fun t => P t i j) (h0 : P 0 = a.map)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, IsSmall (P t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a.map.det * (P t).det) :
    ∃ b : LinearFrame, b.map = P 1 ∧ a.Step b := by
  let Γ : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun t s =>
    a.path s * blockMatrix (a.map⁻¹ * P (t * (1 - s))) 1
  have hu : IsUnit a.map.det := isUnit_iff_ne_zero.2 a.small.det_ne_zero
  have hPc : Continuous P := continuous_matrix fun i j => (hP i j).continuous
  have hΓ : Continuous (Function.uncurry Γ) :=
    (a.isFramePath.1.comp continuous_snd).mul (continuous_blockMatrix
      (continuous_const.mul (hPc.comp (by fun_prop : Continuous fun p : ℝ × unitInterval =>
        p.1 * (1 - (p.2 : ℝ))))) continuous_const)
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, IsFramePath (P t) (Γ t) := fun t ht => by
    refine ⟨hΓ.comp (Continuous.prodMk_right t), ?_, ?_, fun s hs' => ?_⟩
    · simp only [Γ, a.isFramePath.2.1, blockMatrix_mul, zero_mul]
      simp [Matrix.mul_nonsing_inv_cancel_left _ _ hu]
    · simp only [Γ, a.isFramePath.2.2.1, one_mul, Set.Icc.coe_one, sub_self, mul_zero, h0,
        Matrix.nonsing_inv_mul _ hu, blockMatrix_one]
    · simp only [Γ, Matrix.det_mul, det_blockMatrix, Matrix.det_nonsing_inv, mul_one,
        Ring.inverse_eq_inv']
      refine mul_pos (a.isFramePath.2.2.2 s hs') ?_
      have h1 := hd (t * (1 - (s : ℝ)))
        ⟨mul_nonneg ht.1 (sub_nonneg.2 s.2.2), (mul_le_of_le_one_right ht.1
          (sub_le_self _ s.2.1)).trans ht.2⟩
      rcases mul_pos_iff.1 h1 with ⟨h, h'⟩ | ⟨h, h'⟩
      · positivity
      · exact mul_pos_of_neg_of_neg (inv_lt_zero.2 h) h'
  refine ⟨⟨P 1, Γ 1, hs 1 (right_mem_Icc.2 zero_le_one), hpath 1 (right_mem_Icc.2 zero_le_one)⟩,
    rfl, P, Γ, hP, hΓ, fun t ht => ⟨hs t ht, hpath t ht⟩, h0, funext fun s => ?_, rfl, rfl⟩
  simp [Γ, h0, Matrix.nonsing_inv_mul _ hu, blockMatrix_one]

/-- The standard map of a sign. -/
def standardMap (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2 * ε]

/-- Every datum is linked to one with a standard map. -/
theorem exists_linked_standard (a : LinearFrame) {ε : ℝ} (hε : |ε| = 1)
    (hsign : 0 < ε * a.map.det) :
    ∃ b : LinearFrame, b.map = standardMap ε ∧ a.Linked b := by
  have hεsq : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, ε]
  have hD : D.det = ε := by simp [D, Matrix.det_fin_two]
  have hDD : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two, hεsq]
  obtain ⟨Q, hQs, hQ0, hQ1, hQd⟩ := exists_planePath (L := a.map * D)
    (by rw [Matrix.det_mul, hD]; linarith [mul_comm ε a.map.det])
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => Q t * D
  have hPs : ∀ i j, ContDiff ℝ ∞ fun t => P t i j := fun i j => by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hQs i 0).mul contDiff_const).add ((hQs i 1).mul contDiff_const)
  have hP0 : P 0 = a.map := by simp [P, hQ0, Matrix.mul_assoc, hDD]
  have hP1 : P 1 = D := by simp [P, hQ1]
  have hPd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a.map.det * (P t).det := fun t ht => by
    simp only [P, Matrix.det_mul, hD]
    nlinarith [mul_pos (hQd t ht) hsign]
  obtain ⟨M₀, hM₀⟩ := exists_forall_isSmall (P := P) (fun i j => (hPs i j).continuous)
    fun t ht h => by simpa [h] using hPd t ht
  let M : ℝ := max 2 M₀
  have hM : (2 : ℝ) ≤ M := le_max_left _ _
  have hMd : ∀ (c : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ), (c • L).det = c ^ 2 * L.det :=
    fun c L => by simp
  obtain ⟨b₁, hb₁, h₁⟩ := a.exists_step_map (P := fun t => (1 + t * (M - 1)) • a.map)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop) (by simp)
    (fun t ht => a.small.smul (by nlinarith [ht.1]))
    (fun t ht => by
      rw [hMd, mul_left_comm]
      exact mul_pos (by nlinarith [ht.1, mul_nonneg ht.1 (by linarith : (0 : ℝ) ≤ M - 1)])
        (mul_self_pos.2 a.small.det_ne_zero))
  have hb₁' : b₁.map = M • a.map := by simp [hb₁]
  obtain ⟨b₂, hb₂, h₂⟩ := b₁.exists_step_map (P := fun t => M • P t)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; exact contDiff_const.mul (hPs i j))
    (by simp [hb₁', hP0]) (fun t ht => hM₀ M (le_max_right _ _) t ht)
    (fun t ht => by
      rw [hb₁', hMd, hMd]
      have := mul_pos (mul_pos (pow_pos (show (0 : ℝ) < M by linarith) 2)
        (pow_pos (show (0 : ℝ) < M by linarith) 2)) (hPd t ht)
      nlinarith)
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  obtain ⟨b₃, hb₃, h₃⟩ := b₂.exists_step_map (P := fun t => (M * (1 - t) + 2 * t) • D)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop) (by simp [hb₂, hP1])
    (fun t ht => by
      have h2 : IsSmall ((2 : ℝ) • D) := by
        convert isSmall_diagonal hε using 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [D]
      have := h2.smul (c := (M * (1 - t) + 2 * t) / 2) (by nlinarith [ht.1, ht.2])
      rwa [smul_smul, div_mul_cancel₀ _ (two_ne_zero' ℝ)] at this)
    (fun t ht => by
      rw [hb₂, hP1, hMd, hMd, hD]
      have hc : (0 : ℝ) < M * (1 - t) + 2 * t := by nlinarith [ht.1, ht.2]
      have := mul_pos (pow_pos (show (0 : ℝ) < M by linarith) 2) (pow_pos hc 2)
      nlinarith)
  refine ⟨b₃, ?_, Relation.EqvGen.trans _ b₁ _ (.rel _ _ h₁)
    (Relation.EqvGen.trans _ b₂ _ (.rel _ _ h₂) (.rel _ _ h₃))⟩
  rw [hb₃]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardMap, D]

/-- The frame with blocks `M`, `u`, `w` whose reduced last entry is `r`. -/
def schurFrame (M : Matrix (Fin 2) (Fin 2) ℝ) (u w : Fin 2 → ℝ) (r : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![M 0 0, M 0 1, u 0; M 1 0, M 1 1, u 1; w 0, w 1, r + w ⬝ᵥ (M⁻¹ *ᵥ u)]

/-- The determinant of a frame is that of the block times the reduced last entry. -/
theorem det_schurFrame {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) (u w : Fin 2 → ℝ)
    (r : ℝ) : (schurFrame M u w r).det = M.det * r := by
  have h0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := Matrix.det_fin_two M ▸ hM
  simp [schurFrame, Matrix.det_fin_three, Matrix.inv_def, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  field_simp
  ring

/-- The reduced last entry of a frame. -/
def reducedEntry (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  G 2 2 - (fun i : Fin 2 => G 2 i.castSucc) ⬝ᵥ
    ((G.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ fun i : Fin 2 => G i.castSucc 2)

/-- A frame is the one of its blocks and reduced entry. -/
theorem schurFrame_eq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    schurFrame (G.submatrix Fin.castSucc Fin.castSucc) (fun i : Fin 2 => G i.castSucc 2)
      (fun i : Fin 2 => G 2 i.castSucc) (reducedEntry G) = G := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [schurFrame, reducedEntry]

/-- Near time zero the path of a datum is moved to the standard one of its map and a sign. -/
theorem exists_normal_form (a : LinearFrame) {ε : ℝ} (hsign : 0 < ε * a.map.det) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∃ b : LinearFrame, b.map = a.map ∧ a.Linked b ∧
      ∀ s : unitInterval, (s : ℝ) ≤ η → b.path s = blockMatrix a.map (ε * s) := by
  obtain ⟨hc, h0, h1, hd⟩ := a.isFramePath
  let M : unitInterval → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    (a.path s).submatrix Fin.castSucc Fin.castSucc
  let Mc : unitInterval × unitInterval → ℝ := fun p =>
    a.map.det * ((1 - (p.1 : ℝ)) • M p.2 + (p.1 : ℝ) • a.map).det
  have hM0 : M 0 = a.map := by simp only [M, h0, submatrix_blockMatrix]
  have hMc : Continuous M := hc.matrix_submatrix _ _
  have hMcc : Continuous Mc := by
    simp only [Mc]
    fun_prop
  have hnear : ∀ᶠ s in 𝓝 (0 : unitInterval), ∀ c : unitInterval, 0 < Mc (c, s) := by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : unitInterval))
      (P := fun s c => 0 < Mc (c, s)) fun c _ => (hMcc.comp continuous_swap).continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < Mc (c, 0) by
          simp only [Mc, hM0, ← add_smul, sub_add_cancel, one_smul]
          exact mul_self_pos.2 a.small.det_ne_zero))
    filter_upwards [this] with s hs c using hs c trivial
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hgood : ∀ s : unitInterval, (s : ℝ) < δ → ∀ c : unitInterval, 0 < Mc (c, s) := fun s hs =>
    hball (show |(s : ℝ) - 0| < δ by rwa [sub_zero, abs_of_nonneg s.2.1])
  refine ⟨min (δ / 3) (1 / 2), by positivity, fun η hη hη₀ => ?_⟩
  have hη₁ : η ≤ δ / 3 := hη₀.trans (min_le_left _ _)
  have hη₂ : η ≤ 1 / 2 := hη₀.trans (min_le_right _ _)
  let c : ℝ → unitInterval → unitInterval := fun t s =>
    projIcc 0 1 zero_le_one (t * max 0 (min 1 (2 - (s : ℝ) / η)))
  have hcc : Continuous (Function.uncurry c) := continuous_projIcc.comp
    (show Continuous fun p : ℝ × unitInterval => p.1 * max 0 (min 1 (2 - (p.2 : ℝ) / η))
      by fun_prop)
  have hc0 : ∀ t (s : unitInterval), 2 * η ≤ s → c t s = 0 := fun t s hs => by
    simp only [c]
    rw [max_eq_left, mul_zero]
    · exact projIcc_of_le_left _ le_rfl
    · refine (min_le_right _ _).trans (sub_nonpos.2 ?_)
      rw [le_div_iff₀ hη]
      exact hs
  let body : ℝ × unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun p =>
    schurFrame ((1 - (c p.1 p.2 : ℝ)) • M p.2 + (c p.1 p.2 : ℝ) • a.map)
      ((1 - (c p.1 p.2 : ℝ)) • fun i : Fin 2 => a.path p.2 i.castSucc 2)
      ((1 - (c p.1 p.2 : ℝ)) • fun i : Fin 2 => a.path p.2 2 i.castSucc)
      ((1 - (c p.1 p.2 : ℝ)) * reducedEntry (a.path p.2) + (c p.1 p.2 : ℝ) * (ε * p.2))
  have hbody0 : ∀ p, c p.1 p.2 = 0 → body p = a.path p.2 := fun p hp => by
    simp only [body, hp, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, one_mul,
      zero_mul]
    exact schurFrame_eq _
  let Γ : ℝ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun t s =>
    if (s : ℝ) ≤ 2 * η then body (t, s) else a.path s
  have hin : ∀ s : unitInterval, (s : ℝ) ≤ 2 * η → (s : ℝ) < δ := fun s hs => by linarith
  have hMne : ∀ p : ℝ × unitInterval, (p.2 : ℝ) ≤ 2 * η →
      ((1 - (c p.1 p.2 : ℝ)) • M p.2 + (c p.1 p.2 : ℝ) • a.map).det ≠ 0 := fun p hp =>
    right_ne_zero_of_mul (hgood p.2 (hin p.2 hp) (c p.1 p.2)).ne'
  have hMne' : ∀ s : unitInterval, (s : ℝ) ≤ 2 * η → (M s).det ≠ 0 := fun s hs => by
    have := right_ne_zero_of_mul (hgood s (hin s hs) 0).ne'
    simpa using this
  have hΓc : Continuous (Function.uncurry Γ) := by
    refine continuous_if_le (f' := body) (g' := fun p => a.path p.2) (by fun_prop)
      continuous_const ?_ (hc.comp continuous_snd).continuousOn
      fun p hp => hbody0 p (hc0 _ _ hp.ge)
    intro p hp
    have hcp : Continuous fun p : ℝ × unitInterval => (c p.1 p.2 : ℝ) :=
      continuous_subtype_val.comp hcc
    have hMp : ContinuousAt (fun p : ℝ × unitInterval =>
        ((1 - (c p.1 p.2 : ℝ)) • M p.2 + (c p.1 p.2 : ℝ) • a.map)⁻¹) p :=
      ContinuousAt.comp (g := fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹)
        (continuousAt_matrix_inv _ ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸
          continuousAt_inv₀ (hMne p hp))) (Continuous.continuousAt (by fun_prop))
    have hMs : ContinuousAt (fun p : ℝ × unitInterval => (M p.2)⁻¹) p :=
      ContinuousAt.comp (g := fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹)
        (continuousAt_matrix_inv _ ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸
          continuousAt_inv₀ (hMne' p.2 hp))) (Continuous.continuousAt (by fun_prop))
    have hpe : ∀ i j, ContinuousAt (fun q : ℝ × unitInterval => a.path q.2 i j) p := fun i j =>
      ((hc.matrix_elem i j).comp continuous_snd).continuousAt
    have hMpe := fun i j => (continuousAt_pi.1 (continuousAt_pi.1 hMp i)) j
    have hMse := fun i j => (continuousAt_pi.1 (continuousAt_pi.1 hMs i)) j
    have hcp' := hcp.continuousAt (x := p)
    have hs2 : ContinuousAt (fun q : ℝ × unitInterval => (q.2 : ℝ)) p :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    refine ContinuousAt.continuousWithinAt
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [body, schurFrame, reducedEntry, M, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;>
      fun_prop
  have hdet : ∀ t, ∀ s : unitInterval, 0 < s → 0 < (Γ t s).det := fun t s hs => by
    simp only [Γ]
    split_ifs with h
    · simp only [body]
      rw [det_schurFrame (hMne (t, s) h)]
      have hpos : 0 < (s : ℝ) := hs
      have h1' : 0 < a.map.det * ((1 - (c t s : ℝ)) • M s + (c t s : ℝ) • a.map).det :=
        hgood s (hin s h) (c t s)
      have hr : 0 < a.map.det * ((1 - (c t s : ℝ)) * reducedEntry (a.path s) +
          (c t s : ℝ) * (ε * s)) := by
        have e1 : 0 < a.map.det * reducedEntry (a.path s) := by
          have h2 := hd s hs
          rw [← schurFrame_eq (a.path s), det_schurFrame (hMne' s h)] at h2
          have h3 : 0 < a.map.det * (M s).det := by simpa [Mc] using hgood s (hin s h) 0
          have h4 : 0 < (M s).det ^ 2 := pow_two_pos_of_ne_zero (hMne' s h)
          by_contra hneg
          nlinarith [mul_pos h2 h3, mul_nonneg h4.le (neg_nonneg.2 (not_lt.1 hneg))]
        have e2 : 0 < a.map.det * (ε * s) := by nlinarith [mul_pos hsign hpos]
        rcases eq_or_lt_of_le (c t s).2.1 with hz | hz
        · rw [← hz]
          linarith
        · nlinarith [mul_pos hz e2, mul_nonneg (sub_nonneg.2 (c t s).2.2) e1.le]
      have h5 : 0 < a.map.det * a.map.det := mul_self_pos.2 a.small.det_ne_zero
      by_contra hneg
      nlinarith [mul_pos h1' hr, mul_nonneg h5.le (neg_nonneg.2 (not_lt.1 hneg))]
    · exact hd s hs
  have hΓ0 : ∀ t, Γ t 0 = blockMatrix a.map 0 := fun t => by
    simp only [Γ, Set.Icc.coe_zero, if_pos (by linarith : (0 : ℝ) ≤ 2 * η), body, hM0, ← add_smul,
      sub_add_cancel, one_smul, h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [schurFrame, reducedEntry, blockMatrix, dotProduct]
  have hΓ1 : ∀ t, Γ t 1 = 1 := fun t => by
    simp only [Γ]
    split_ifs with h
    · rw [hbody0 _ (hc0 t 1 (by rw [Set.Icc.coe_one]; linarith)), h1]
    · exact h1
  have hpath : ∀ t, IsFramePath a.map (Γ t) := fun t =>
    ⟨hΓc.comp (Continuous.prodMk_right t), hΓ0 t, hΓ1 t, hdet t⟩
  have hstart : Γ 0 = a.path := funext fun s => by
    simp only [Γ]
    split_ifs
    · exact hbody0 _ (by simp only [c, zero_mul]; exact projIcc_of_le_left _ le_rfl)
    · rfl
  refine ⟨⟨a.map, Γ 1, a.small, hpath 1⟩, rfl, .rel _ _ ⟨fun _ => a.map, Γ,
    fun _ _ => contDiff_const, hΓc, fun t _ => ⟨a.small, hpath t⟩, rfl, hstart, rfl, rfl⟩,
    fun s hs => ?_⟩
  have hc1 : (c 1 s : ℝ) = 1 := by
    simp only [c, one_mul]
    rw [min_eq_left, max_eq_right zero_le_one, projIcc_of_right_le _ le_rfl]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hη]
    linarith
  simp only [Γ, if_pos (by linarith : (s : ℝ) ≤ 2 * η), body, hc1, sub_self, zero_smul, zero_mul,
    zero_add, one_smul, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [schurFrame, blockMatrix, dotProduct]

/-- A turn in space acts on blocks by the turn of the plane. -/
theorem turn_mul_blockMatrix (θ : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    turn θ * blockMatrix L c =
      blockMatrix (complexMatrix (Complex.exp (θ * Complex.I)) * L) c := by
  rw [turn, blockMatrix_mul, one_mul]

/-- Turned standard maps are small. -/
theorem isSmall_complexMatrix_mul {ε : ℝ} (hε : |ε| = 1) (θ : ℝ) :
    IsSmall (complexMatrix (Complex.exp (θ * Complex.I)) * standardMap ε) := fun x hx => by
  have h0 := hx 0
  have h1 := hx 1
  rw [← Matrix.mulVec_mulVec] at h0 h1
  set y := standardMap ε *ᵥ x with hy
  simp [complexMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h0 h1
  have hr := add_le_add ((sq_le_one_iff_abs_le_one _).2 h0) ((sq_le_one_iff_abs_le_one _).2 h1)
  have hy2 : y 0 ^ 2 + y 1 ^ 2 ≤ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hyv : y 0 = 2 * x 0 ∧ y 1 = 2 * ε * x 1 := by
    simp [hy, standardMap, dotProduct, Fin.sum_univ_two]
  have hεsq : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  intro i
  rw [hyv.1, hyv.2] at hy2
  fin_cases i
  · refine abs_lt.1 ?_
    show |x 0| < 1
    nlinarith [sq_nonneg (x 1), sq_abs (x 0), abs_nonneg (x 0)]
  · refine abs_lt.1 ?_
    show |x 1| < 1
    nlinarith [sq_nonneg (x 0), sq_abs (x 1), abs_nonneg (x 1), sq_nonneg (ε * x 1)]

/-- Data with one standard map are linked. -/
theorem linked_of_map_eq (a b : LinearFrame) {ε : ℝ} (hε : |ε| = 1)
    (ha : a.map = standardMap ε) (hb : b.map = standardMap ε) : a.Linked b := by
  have hdet : (standardMap ε).det = 4 * ε := by
    simp [standardMap, Matrix.det_fin_two]; ring
  have hεsq : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  obtain ⟨ηa, hηa, hfa⟩ := a.exists_normal_form (ε := ε) (by rw [ha, hdet]; nlinarith)
  obtain ⟨ηb, hηb, hfb⟩ := b.exists_normal_form (ε := ε) (by rw [hb, hdet]; nlinarith)
  set η := min ηa ηb
  obtain ⟨a', ha', hla, haη⟩ := hfa η (lt_min hηa hηb) (min_le_left _ _)
  obtain ⟨b', hb', hlb, hbη⟩ := hfb η (lt_min hηa hηb) (min_le_right _ _)
  refine hla.trans (Linked.trans ?_ hlb.symm)
  obtain ⟨hac, ha0, ha1, had⟩ := a'.isFramePath
  obtain ⟨hbc, hb0, hb1, hbd⟩ := b'.isFramePath
  have hη : 0 < η := lt_min hηa hηb
  let γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun s =>
    if (s : ℝ) ≤ η then 1 else a'.path s * (b'.path s)⁻¹
  have hγmul : ∀ s, γ s * b'.path s = a'.path s := fun s => by
    simp only [γ]
    split_ifs with h
    · rw [one_mul, haη s h, hbη s h, ha, hb]
    · exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2
        (hbd s (show (0 : ℝ) < s by linarith [not_le.1 h])).ne')
  have hγc : Continuous γ := by
    refine continuous_if_le continuous_subtype_val continuous_const continuousOn_const ?_
      fun s hs => ?_
    · intro s hs
      exact (hac.continuousAt.mul ((continuousAt_matrix_inv _ ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸
        continuousAt_inv₀ (hbd s (show (0 : ℝ) < s by linarith
          [show η ≤ (s : ℝ) from hs])).ne')).comp
          hbc.continuousAt)).continuousWithinAt
    · rw [haη s hs.le, hbη s hs.le, ha, hb, Matrix.mul_nonsing_inv]
      rw [det_blockMatrix, hdet, hs]
      exact isUnit_iff_ne_zero.2 (by
        have : ε ≠ 0 := fun h => by simp [h] at hε
        positivity)
  have hγd : ∀ s, 0 < (γ s).det := fun s => by
    simp only [γ]
    split_ifs with h
    · simp
    · have hs : (0 : unitInterval) < s := show (0 : ℝ) < s by linarith [not_le.1 h]
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_pos (had s hs) (inv_pos.2 (hbd s hs))
  have hγ0 : γ 0 = 1 := if_pos hη.le
  have hγ1 : γ 1 = 1 := by
    simp only [γ]
    split_ifs with h
    · rfl
    · rw [ha1, hb1, inv_one, one_mul]
  obtain ⟨n, hn⟩ := exists_loopLinked_turn hγc hγ0 hγ1 hγd
  -- loops times the path of `b'`
  have key : ∀ g g' : unitInterval → Matrix (Fin 3) (Fin 3) ℝ, LoopLinked g g' →
      ((∀ p : LinearFrame, p.map = b'.map → p.path = (fun s => g s * b'.path s) →
        ∃ q : LinearFrame, q.map = b'.map ∧ q.path = (fun s => g' s * b'.path s) ∧ p.Linked q) ∧
      ∀ p : LinearFrame, p.map = b'.map → p.path = (fun s => g' s * b'.path s) →
        ∃ q : LinearFrame, q.map = b'.map ∧ q.path = (fun s => g s * b'.path s) ∧ p.Linked q) := by
    intro g g' h
    induction h with
    | rel g g' h =>
      obtain ⟨H, hH, hH0, hH1, hHe⟩ := h
      have hpath : ∀ t ∈ Icc (0 : ℝ) 1, IsFramePath b'.map fun s => H t s * b'.path s := fun t ht =>
        ⟨(hH.comp (Continuous.prodMk_right t)).mul hbc, by simp only [(hHe t ht).1, one_mul, hb0],
          by simp only [(hHe t ht).2.1, hb1, mul_one], fun s hs => by
            rw [Matrix.det_mul]
            exact mul_pos ((hHe t ht).2.2 s) (hbd s hs)⟩
      refine ⟨fun p hp hpg => ⟨⟨b'.map, fun s => g' s * b'.path s, b'.small,
          hH1 ▸ hpath 1 (right_mem_Icc.2 zero_le_one)⟩, rfl, rfl, .rel _ _ ?_⟩,
        fun p hp hpg => ⟨⟨b'.map, fun s => g s * b'.path s, b'.small,
          hH0 ▸ hpath 0 (left_mem_Icc.2 zero_le_one)⟩, rfl, rfl, Relation.EqvGen.symm _ _
            (.rel _ _ ?_)⟩⟩
      · exact ⟨fun _ => b'.map, fun t s => H t s * b'.path s, fun _ _ => contDiff_const,
          hH.mul (hbc.comp continuous_snd), fun t ht => ⟨b'.small, hpath t ht⟩, hp.symm,
          by simp only [hH0, hpg], rfl, by simp only [hH1]⟩
      · exact ⟨fun _ => b'.map, fun t s => H t s * b'.path s, fun _ _ => contDiff_const,
          hH.mul (hbc.comp continuous_snd), fun t ht => ⟨b'.small, hpath t ht⟩, rfl,
          by simp only [hH0], hp.symm, by simp only [hH1, hpg]⟩
    | refl g =>
      exact ⟨fun p hp hpg => ⟨p, hp, hpg, .refl _⟩, fun p hp hpg => ⟨p, hp, hpg, .refl _⟩⟩
    | symm g g' _ ih => exact ⟨ih.2, ih.1⟩
    | trans g g' g'' _ _ ih ih' =>
      exact ⟨fun p hp hpg => by
          obtain ⟨q, hq, hqg, hl⟩ := ih.1 p hp hpg
          obtain ⟨r, hr, hrg, hl'⟩ := ih'.1 q hq hqg
          exact ⟨r, hr, hrg, hl.trans hl'⟩,
        fun p hp hpg => by
          obtain ⟨q, hq, hqg, hl⟩ := ih'.2 p hp hpg
          obtain ⟨r, hr, hrg, hl'⟩ := ih.2 q hq hqg
          exact ⟨r, hr, hrg, hl.trans hl'⟩⟩
  obtain ⟨q, hq, hqp, hlq⟩ := (key _ _ hn).1 a' (by rw [ha', hb', ha, hb])
    (funext fun s => (hγmul s).symm)
  refine hlq.trans (.rel _ _ ?_)
  refine ⟨fun t => complexMatrix (Complex.exp ((2 * Real.pi * n * t : ℝ) * Complex.I)) *
      standardMap ε,
    fun t s => turn (2 * Real.pi * n * (t * (1 - s) + s)) * b'.path s,
    fun i j => ?_, (by fun_prop : Continuous fun p : ℝ × unitInterval =>
      turn (2 * Real.pi * n * (p.1 * (1 - p.2) + p.2))).mul (hbc.comp continuous_snd),
    fun t _ => ⟨isSmall_complexMatrix_mul hε _,
      (by fun_prop : Continuous fun s : unitInterval =>
        turn (2 * Real.pi * n * (t * (1 - s) + s))).mul hbc, ?_, ?_, fun s hs => ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · have he : ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp ((2 * Real.pi * n * t : ℝ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ =>
        2 * Real.pi * n * t)).mul contDiff_const).cexp
    have hre : ContDiff ℝ ∞ fun t : ℝ =>
        (Complex.exp (2 * ↑Real.pi * ↑n * ↑t * Complex.I)).re := by
      convert Complex.reCLM.contDiff.comp he using 2
      simp
    have him : ContDiff ℝ ∞ fun t : ℝ =>
        (Complex.exp (2 * ↑Real.pi * ↑n * ↑t * Complex.I)).im := by
      convert Complex.imCLM.contDiff.comp he using 2
      simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, complexMatrix]
    fin_cases i <;> simp
    · exact (hre.mul contDiff_const).add (him.mul contDiff_const).neg
    · exact (him.mul contDiff_const).add (hre.mul contDiff_const)
  · simp only [Set.Icc.coe_zero, hb0, hb', hb, turn_mul_blockMatrix, sub_zero, mul_one, add_zero]
  · simp [hb1, turn_two_pi_mul_int]
  · rw [Matrix.det_mul, det_turn, one_mul]
    exact hbd s hs
  · simp [hq, hb', hb, complexMatrix_one]
  · simp [hqp]
  · have e : Complex.exp (((2 * Real.pi * n * 1 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((2 * Real.pi * n * 1 : ℝ) : ℂ) * Complex.I) =
        n * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    dsimp only
    rw [e, complexMatrix_one, one_mul, hb', hb]
  · simp [turn_two_pi_mul_int]

/-- Data whose maps have determinants of one sign are linked. -/
theorem linked_of_det (a b : LinearFrame) (h : 0 < a.map.det * b.map.det) : a.Linked b := by
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * a.map.det := by
    rcases lt_or_gt_of_ne a.small.det_ne_zero with h' | h'
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hεb : 0 < ε * b.map.det := by
    by_contra hneg
    nlinarith [mul_nonneg hεa.le (neg_nonneg.2 (not_lt.1 hneg)), mul_self_nonneg ε,
      abs_mul_abs_self ε, mul_pos h (show (0 : ℝ) < ε * ε by nlinarith [abs_mul_abs_self ε])]
  obtain ⟨a', ha', hla⟩ := a.exists_linked_standard hε hεa
  obtain ⟨b', hb', hlb⟩ := b.exists_linked_standard hε hεb
  exact hla.trans ((linked_of_map_eq a' b' hε ha' hb').trans hlb.symm)

end LinearFrame

end HigherFusion
