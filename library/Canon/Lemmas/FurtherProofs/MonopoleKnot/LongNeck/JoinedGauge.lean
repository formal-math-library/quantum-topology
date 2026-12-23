/-
Gauge transformations of the halves of a long neck are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.EndClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndRetraction
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedGauge

/-!
# Joined gauge transformations

Gauge transformations on the halves of longer and longer necks, whose ratio on the neck does not
depend on the time and converges, are changed by transformations which are constant in time far out
and converge, so that they become one transformation of the whole manifold.

## Main result

* `FurtherProofs.MonopoleKnot.exists_joined_gauge`: the joined transformations.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold SmoothConvergence MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The number of norm one on the ray through `z`. -/
private def unitPart (z : ℂ) : ℂ := ‖z‖⁻¹ • z

/-- Its norm. -/
private theorem norm_unitPart {z : ℂ} (hz : z ≠ 0) : ‖unitPart z‖ = 1 := by
  rw [unitPart, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- Numbers of norm one are kept. -/
private theorem unitPart_of_norm {z : ℂ} (hz : ‖z‖ = 1) : unitPart z = z := by
  rw [unitPart, hz, inv_one, one_smul]

/-- It depends smoothly on `z`, off zero. -/
private theorem contDiffOn_unitPart : ContDiffOn ℝ ∞ (fun v => unitPart (1 + v)) {v | 1 + v ≠ 0} :=
  fun v hv => by
    have h1 : ContDiffAt ℝ ∞ (fun v : ℂ => 1 + v) v := contDiffAt_const.add contDiffAt_id
    exact (((h1.norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul h1).contDiffWithinAt

/-- Products of smooth complex functions. -/
private theorem contMDiff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => f x * g x :=
  (contDiff_fst.mul contDiff_snd).comp_contMDiff (hf.prodMk_space hg)

section Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- Functions near one on the slices of the ends, which converge, are extended by a cut-off. -/
private theorem tendstoNearM_unitPart (h : IsEndSystem τ Φ) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ1 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ x, τ x < 1 → χ x = 0)
    {w : ℕ → ∀ k, (Φ k).Slice → ℂ} {w₀ : ∀ k, (Φ k).Slice → ℂ} {v : ℕ → M → ℂ} {v₀ : M → ℂ}
    (hv : ∀ i k, ∀ p ∈ (Φ k).map.source, v i ((Φ k).map p) = w i k p.2)
    (hv₀ : ∀ k, ∀ p ∈ (Φ k).map.source, v₀ ((Φ k).map p) = w₀ k p.2)
    (hw : ∀ k y, TendstoNearM J atTop (fun i => w i k) (w₀ k) y) (hw₀ : ∀ k y, ‖w₀ k y‖ < 1)
    (x : M) : 1 + χ x • v₀ x ≠ 0 ∧ TendstoNearM I atTop (fun i x => unitPart (1 + χ x • v i x))
      (fun x => unitPart (1 + χ x • v₀ x)) x := by
  have h1 : 1 + χ x • v₀ x ≠ 0 ∧
      TendstoNearM I atTop (fun i x => χ x • v i x) (fun x => χ x • v₀ x) x := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · refine ⟨by simp [hχ0 x hx], ?_⟩
      refine (tendstoNearM_const (g := fun _ : M => (0 : ℂ)) isOpen_univ (mem_univ x)
        contMDiffOn_const).congr ((isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx)
          (.of_forall fun i y hy => ?_) fun y hy => ?_
      · simp [hχ0 y hy]
      · simp [hχ0 y hy]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      constructor
      · intro h0
        have h2 : ‖χ ((Φ k).map p) • w₀ k p.2‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (hχ1 _).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _).2).trans_lt (hw₀ k p.2)
        rw [hv₀ k p hp] at h0
        rw [← neg_eq_of_add_eq_zero_right h0] at h2
        simp at h2
      · have hk := (Φ k).map.map_source hp
        have h2 : TendstoNearM J atTop (fun i => w i k) (w₀ k) ((Φ k).map.symm ((Φ k).map p)).2 :=
          hw k _
        have h3 := TendstoNearM.comp_right (φ := fun y => ((Φ k).map.symm y).2)
          (Φ k).map.open_target hk
          (contMDiff_snd.comp_contMDiffOn (Φ k).isIdentification.contMDiffOn_symm) h2
        refine ((tendstoNearM_const isOpen_univ (mem_univ _) hχ.contMDiffOn).comp₂ h3
          (Φ := fun a b => a • b) (contDiff_fst.smul contDiff_snd)).congr
            ((Φ k).map.open_target.mem_nhds hk) (.of_forall fun i y hy => ?_) fun y hy => ?_
        · have h4 := hv i k _ ((Φ k).map.map_target hy)
          rw [(Φ k).map.right_inv hy] at h4
          exact congrArg (χ y • ·) h4
        · have h4 := hv₀ k _ ((Φ k).map.map_target hy)
          rw [(Φ k).map.right_inv hy] at h4
          exact congrArg (χ y • ·) h4
  refine ⟨h1.1, h1.2.comp ?_ contDiffOn_unitPart h1.1⟩
  exact isOpen_ne_fun (continuous_const.add continuous_id) continuous_const

end Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] [I''.Boundaryless]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} [Fintype K]
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {M : ℕ → Type*}
  [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)} {r : ℕ → ℝ}
  {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}

/-- **Gauge transformations of the halves are joined.**  Transformations of the halves whose ratio
on the neck does not depend on the time and converges are one transformation of the manifold with
the neck, after they are changed by transformations which are constant in time far out. -/
theorem exists_joined_gauge (hX : ∀ n, IsNeckOf (X n) (S n) W' W'') (hr : Tendsto r atTop atTop)
    {g : ℕ → L → ℂ} {g' : ℕ → R → ℂ}
    (hg : ∀ n, ContMDiff I' 𝓘(ℝ, ℂ) ∞ (g n) ∧ ∀ x, ‖g n x‖ = 1)
    (hg' : ∀ n, ContMDiff I'' 𝓘(ℝ, ℂ) ∞ (g' n) ∧ ∀ x, ‖g' n x‖ = 1)
    {h : ∀ k, ℕ → (N k).Slice → ℂ} {h₀ : ∀ k, (N k).Slice → ℂ}
    (hh : ∀ k n, h k n ∈ gaugeGroup (N k).Slice) (hh₀ : ∀ k, h₀ k ∈ gaugeGroup (N k).Slice)
    (hlim : ∀ k j, IsSupClose (N k).frame univ j atTop (h k) fun _ => h₀ k)
    (hgh : ∀ n k t y, |t - (r n + 3)| ≤ 3 / 4 * r n →
      g' n (W''.map (.inl k) (ε k * (t - (2 * r n + 6)), y)) =
        h k n y * g n (W'.map (.inl k) (ε k * t, y))) :
    ∃ (n₀ : ℕ) (t₀ : ℝ) (p : L → ℂ) (q : ℕ → R → ℂ) (q₀ : R → ℂ) (G : ∀ n, M n → ℂ),
      (ContMDiff I' 𝓘(ℝ, ℂ) ∞ p ∧ ∀ x, ‖p x‖ = 1) ∧
      (∀ n, ContMDiff I'' 𝓘(ℝ, ℂ) ∞ (q n) ∧ ∀ x, ‖q n x‖ = 1) ∧
      (ContMDiff I'' 𝓘(ℝ, ℂ) ∞ q₀ ∧ ∀ x, ‖q₀ x‖ = 1) ∧
      (MetricBundle.trivial T'' ℂ).ConvergesSmoothly univ q q₀ ∧
      (∀ k t y, t₀ ≤ t → p (W'.map k (Sum.elim ε ε₁ k * t, y)) =
        p (W'.map k (Sum.elim ε ε₁ k * t₀, y))) ∧
      (∀ n k t y, t₀ ≤ t → q n (W''.map k (Sum.elim ε' ε₂ k * t, y)) =
        q n (W''.map k (Sum.elim ε' ε₂ k * t₀, y))) ∧
      ∀ n ≥ n₀, (ContMDiff I 𝓘(ℝ, ℂ) ∞ (G n) ∧ ∀ y, ‖G n y‖ = 1) ∧
        (∀ x, s x ≤ 3 / 2 * r n → G n ((X n).left x) = p x * g n x) ∧
        ∀ x, s' x ≤ 3 / 2 * r n → G n ((X n).right x) = q n x * g' n x := by
  -- from `n₀` on the transformations of the slices are close to each other
  have h1 : ∀ᶠ n in atTop, ∀ k y, ‖h k n y - h₀ k y‖ < 1 / 2 := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [(hlim k 0).eventually_lt_const (u := ENNReal.ofReal (1 / 2)) (by simp)]
      with n hn y
    have h2 := (enorm_le_supSize (f := h k n - h₀ k) (e := (N k).frame) (k := 0)
      (mem_univ y)).trans_lt hn
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at h2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hr.eventually_ge_atTop (2 * (r n₀ + 1)))
  set c := r n₀ + 3 with hc
  have hc0 : 3 < c := by linarith [(X n₀).pos]
  have hE' : IsEndSystem W'.time fun k => (W'.toEnd k).toMetricEnd := W'.isEndSystem
  have hE'' : IsEndSystem W''.time fun k => (W''.toEnd k).toMetricEnd := W''.isEndSystem
  obtain ⟨ρ, hρ, -, -, hρc⟩ := hE'.exists_stop (R := c) (by linarith)
  obtain ⟨ρ', hρ', -, -, hρc'⟩ := hE''.exists_stop (R := c) (by linarith)
  -- the quotients on the slices, extended to the right half
  set w : (∀ k, (N k).Slice → ℂ) → ∀ k, ((W''.toEnd k).toMetricEnd).Slice → ℂ := fun a k =>
    match k with
    | .inl k => fun y : (N k).Slice => conj (a k y) * h k n₀ y - 1
    | .inr _ => fun _ => 0
  choose v hv using fun a => hE''.exists_map_eq_apply fun k p => w a k p.2
  set χ : R → ℝ := fun x => Real.smoothTransition (s' x)
  have hs' := (hX 0).isEndTime_right
  have hχ : ContMDiff I'' 𝓘(ℝ) ∞ χ := Real.smoothTransition.contDiff.comp_contMDiff hs'.contMDiff
  have hχ1 (x : R) : χ x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 (x : R) (hx : W''.time x < 1) : χ x = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h2 => ?_)
    obtain ⟨k, t, y, h3, rfl, -, h4⟩ := hs'.exists_map_eq
      (Φ := fun k => (W''.toEnd k).toMetricEnd) hE'' h2
    linarith
  set e : (∀ k, (N k).Slice → ℂ) → R → ℂ := fun a x => unitPart (1 + χ x • v a x)
  -- transformations close to that for `n₀` are extended continuously
  have key {a : ℕ → ∀ k, (N k).Slice → ℂ} {a₀ : ∀ k, (N k).Slice → ℂ}
      (ha : ∀ k y, TendstoNearM (𝓡 3) atTop (fun n => a n k) (a₀ k) y)
      (ha₀ : ∀ k y, ‖a₀ k y‖ = 1 ∧ ‖a₀ k y - h k n₀ y‖ < 1) (x : R) :
      ‖e a₀ x‖ = 1 ∧ TendstoNearM I'' atTop (fun n => e (a n)) (e a₀) x := by
    have h2 (k) (y) : TendstoNearM (𝓡 3) atTop (fun n => w (a n) k) (w a₀ k) y := by
      rcases k with k | k
      · have h3 : TendstoNearM (𝓡 3) atTop (fun _ : ℕ => h k n₀) (h k n₀) y :=
          tendstoNearM_const isOpen_univ (mem_univ y) (hh k n₀).1.contMDiffOn
        exact (ha k y).comp₂ h3 (Φ := fun b b' : ℂ => conj b * b' - 1)
          (((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd).sub contDiff_const)
      · exact tendstoNearM_const isOpen_univ (mem_univ y) contMDiffOn_const
    have h3 (k) (y) : ‖w a₀ k y‖ < 1 := by
      rcases k with k | k
      · have h4 : w a₀ (.inl k) y = conj (a₀ k y) * (h k n₀ y - a₀ k y) := by
          have h5 : conj (a₀ k y) * a₀ k y = 1 := by
            rw [Complex.conj_mul', (ha₀ k y).1]
            simp
          rw [mul_sub, h5]
        rw [h4, norm_mul, RCLike.norm_conj, (ha₀ k y).1, one_mul, norm_sub_rev]
        exact (ha₀ k y).2
      · simp [w]
    have h4 := tendstoNearM_unitPart hE'' hχ hχ1 hχ0 (fun i => hv (a i)) (hv a₀) h2 h3 x
    exact ⟨norm_unitPart h4.1, h4.2⟩
  have hes {a : ∀ k, (N k).Slice → ℂ} (ha : ∀ k, a k ∈ gaugeGroup (N k).Slice)
      (ha' : ∀ k y, ‖a k y - h k n₀ y‖ < 1) :
      ContMDiff I'' 𝓘(ℝ, ℂ) ∞ (e a) ∧ ∀ x, ‖e a x‖ = 1 := by
    have h2 := key (a := fun _ => a) (a₀ := a) (fun k y => tendstoNearM_const isOpen_univ
      (mem_univ y) (ha k).1.contMDiffOn) fun k y => ⟨(ha k).2 y, ha' k y⟩
    refine ⟨fun x => ?_, fun x => (h2 x).1⟩
    obtain ⟨O, hO, hx, -, h3⟩ := (h2 x).2.exists_contMDiffOn
    exact h3.contMDiffAt (hO.mem_nhds hx)
  -- the values far out
  have hsq (k) : ε' k * ε' k = 1 := W''.sign_mul_self (.inl k)
  have hmem {k : K} {t : ℝ} (ht : 0 < t) (y : (N k).Slice) :
      (ε' k * t, y) ∈ (W''.toEnd (.inl k)).toMetricEnd.map.source := by
    refine ((W''.toEnd (.inl k)).toMetricEnd.mem_source_map _).2 ?_
    change 0 < ε' k * (ε' k * t)
    rwa [← mul_assoc, hsq, one_mul]
  have hsm {k : K} {t : ℝ} (ht : 3 ≤ t) (y : (N k).Slice) :
      s' (W''.map (.inl k) (ε' k * t, y)) = t - 3 := by
    refine (hs'.apply_map k _ (hmem (by linarith) y)).trans ?_
    have h2 : (W''.toEnd (.inl k)).toMetricEnd.sign * (ε' k * t) = t := by
      change ε' k * (ε' k * t) = t
      rw [← mul_assoc, hsq, one_mul]
    rw [h2, PropertyP.lateTime_of_ge (by linarith)]
    ring
  have hev {a : ∀ k, (N k).Slice → ℂ} (ha : ∀ k y, ‖a k y‖ = 1) {k : K} {t : ℝ} (ht : 4 ≤ t)
      (y : (N k).Slice) :
      e a (W''.map (.inl k) (ε' k * t, y)) = conj (a k y) * h k n₀ y := by
    have h2 : χ (W''.map (.inl k) (ε' k * t, y)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [hsm (by linarith)]; linarith)
    have h3 : v a (W''.map (.inl k) (ε' k * t, y)) = conj (a k y) * h k n₀ y - 1 :=
      hv a (.inl k) _ (hmem (by linarith) y)
    simp only [e, h2, h3, one_smul, add_sub_cancel]
    exact unitPart_of_norm (by rw [norm_mul, RCLike.norm_conj, ha, (hh k n₀).2, one_mul])
  have hout (a : ∀ k, (N k).Slice → ℂ) {k : κ'} {t : ℝ} (ht : 0 < t) (y : (N₂ k).Slice) :
      e a (W''.map (.inr k) (ε₂ k * t, y)) = 1 := by
    have h3 : v a (W''.map (.inr k) (ε₂ k * t, y)) = 0 := by
      refine hv a (.inr k) _ (((W''.toEnd (.inr k)).toMetricEnd.mem_source_map _).2 ?_)
      change 0 < ε₂ k * (ε₂ k * t)
      rwa [← mul_assoc, show ε₂ k * ε₂ k = 1 from W''.sign_mul_self (.inr k), one_mul]
    simp only [e, h3, smul_zero, add_zero]
    exact unitPart_of_norm norm_one
  -- the transformations
  set p : L → ℂ := fun x => conj (g n₀ (ρ x))
  set q₁ : R → ℂ := fun x => conj (g' n₀ (ρ' x))
  set b : ℕ → ∀ k, (N k).Slice → ℂ := fun n k => h k (max n n₀)
  set q : ℕ → R → ℂ := fun n x => q₁ x * e (b n) x
  have hp : ContMDiff I' 𝓘(ℝ, ℂ) ∞ p ∧ ∀ x, ‖p x‖ = 1 :=
    ⟨Complex.conjCLE.contDiff.comp_contMDiff ((hg n₀).1.comp hρ), fun x => by
      rw [RCLike.norm_conj, (hg n₀).2]⟩
  have hq₁ : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ q₁ := Complex.conjCLE.contDiff.comp_contMDiff
    ((hg' n₀).1.comp hρ')
  have hqe {a : R → ℂ} (ha : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ a ∧ ∀ x, ‖a x‖ = 1) :
      ContMDiff I'' 𝓘(ℝ, ℂ) ∞ (fun x => q₁ x * a x) ∧ ∀ x, ‖q₁ x * a x‖ = 1 :=
    ⟨contMDiff_mul hq₁ ha.1, fun x => by
      rw [norm_mul, RCLike.norm_conj, (hg' n₀).2, ha.2, one_mul]⟩
  have hb (n k y) : ‖b n k y - h k n₀ y‖ < 1 := by
    have h2 := hn₀ _ (le_max_right n n₀) k y
    have h3 := hn₀ _ le_rfl k y
    rw [norm_sub_rev] at h3
    have h4 := norm_sub_le_norm_sub_add_norm_sub (b n k y) (h₀ k y) (h k n₀ y)
    linarith
  have hh₀' (k y) : ‖h₀ k y - h k n₀ y‖ < 1 := by
    have h3 := hn₀ _ le_rfl k y
    rw [norm_sub_rev] at h3
    linarith
  have hq (n) := hqe (hes (a := b n) (fun k => hh k _) (hb n))
  have hq₀ := hqe (hes hh₀ hh₀')
  have hconv (x : R) : TendstoNearM I'' atTop q (fun x => q₁ x * e h₀ x) x := by
    have h2 (k) (y) : TendstoNearM (𝓡 3) atTop (fun n => b n k) (h₀ k) y :=
      tendstoNearM_of_isSupClose (N k).isLocalFrameOn (fun n => (hh k _).1) (hh₀ k).1 univ_mem
        fun j => (hlim k j).comp (tendsto_atTop_mono (fun n => le_max_left n n₀) tendsto_id)
    exact (tendstoNearM_const isOpen_univ (mem_univ x) hq₁.contMDiffOn).comp₂
      (key h2 (fun k y => ⟨(hh₀ k).2 y, hh₀' k y⟩) x).2 (Φ := fun b b' => b * b')
        (contDiff_fst.mul contDiff_snd)
  -- they agree in the middle of the neck
  have hag (n : ℕ) (hn : max n₀ n₁ ≤ n) (x : L) (hx : r n / 2 ≤ s x) (hx' : s x ≤ 3 / 2 * r n) :
      p x * g n x = q n ((X n).right.symm ((X n).left x)) *
        g' n ((X n).right.symm ((X n).left x)) := by
    have hn₁' := hn₁ n ((le_max_right _ _).trans hn)
    have hmax : max n n₀ = n := max_eq_left ((le_max_left _ _).trans hn)
    obtain ⟨k, t, y, rfl, hx2⟩ : ∃ (k : K) (t : ℝ) (y : (N k).Slice),
        W'.map (.inl k) (ε k * t, y) = x ∧ s x = t - 3 := by
      obtain ⟨k, t, y, -, h2, h3, -⟩ := (hX n).isEndTime_left.exists_map_eq
        (Φ := fun k => (W'.toEnd k).toMetricEnd) hE' (x := x) (by linarith [(X n).pos])
      refine ⟨k, ε k * t, y, ?_, h3⟩
      rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
      exact h2
    have hε' (a : ℝ) : ε k * -a = ε' k * a := by
      rw [(hX n).sign_eq k]
      ring
    have h2 : ε k * (t - (2 * r n + 6)) = ε' k * (2 * r n + 6 - t) := by
      rw [← hε', neg_sub]
    have h3 := (hX n).apply_neck k t y ⟨by linarith [(X n).pos], by linarith [(X n).pos]⟩
    have h4 := hgh n k t y (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [h2] at h3 h4
    have h5 : (X n).right.symm ((X n).left (W'.map (.inl k) (ε k * t, y))) =
        W''.map (.inl k) (ε' k * (2 * r n + 6 - t), y) := by
      rw [h3]
      exact (X n).swap.left_symm_left (by rw [hsm (by linarith)]; linarith [(X n).pos])
    have h6 : p (W'.map (.inl k) (ε k * t, y)) =
        conj (g n₀ (W'.map (.inl k) (ε k * c, y))) :=
      congrArg (fun x => conj (g n₀ x)) (hρc (.inl k) t y (by linarith))
    have h7 : q₁ (W''.map (.inl k) (ε' k * (2 * r n + 6 - t), y)) =
        conj (g' n₀ (W''.map (.inl k) (ε' k * c, y))) :=
      congrArg (fun x => conj (g' n₀ x)) (hρc' (.inl k) _ y (by linarith))
    have h8 := hgh n₀ k c y (by rw [hc, sub_self, abs_zero]; linarith [(X n₀).pos])
    rw [show c - (2 * r n₀ + 6) = -c by rw [hc]; ring, hε'] at h8
    have h9 : e (b n) (W''.map (.inl k) (ε' k * (2 * r n + 6 - t), y)) =
        conj (h k n y) * h k n₀ y := by
      rw [hev (fun k => (hh k _).2) (by linarith)]
      simp only [hmax]
    have h10 (m : ℕ) : conj (h k m y) * h k m y = 1 := by
      rw [Complex.conj_mul', (hh k m).2]
      simp
    rw [h5, h4, h6]
    change _ = q₁ _ * e (b n) _ * _
    rw [h7, h9, h8, map_mul]
    set a := conj (g n₀ (W'.map (.inl k) (ε k * c, y))) * g n (W'.map (.inl k) (ε k * t, y))
    linear_combination -a * conj (h k n y) * h k n y * h10 n₀ - a * h10 n
  have hG (n : ℕ) : ∃ G : M n → ℂ, max n₀ n₁ ≤ n →
      (ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ ∀ y, ‖G y‖ = 1) ∧
        (∀ x, s x ≤ 3 / 2 * r n → G ((X n).left x) = p x * g n x) ∧
          ∀ x, s' x ≤ 3 / 2 * r n → G ((X n).right x) = q n x * g' n x := by
    by_cases hn : max n₀ n₁ ≤ n
    · obtain ⟨G, hG⟩ := (X n).exists_gauge
        ⟨contMDiff_mul hp.1 (hg n).1, fun x => by rw [norm_mul, hp.2, (hg n).2, one_mul]⟩
        ⟨contMDiff_mul (hq n).1 (hg' n).1, fun x => by rw [norm_mul, (hq n).2, (hg' n).2, one_mul]⟩
        (hag n hn)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 1, fun h => absurd h hn⟩
  choose G hG using hG
  refine ⟨max n₀ n₁, c + 1, p, q, fun x => q₁ x * e h₀ x, G, hp, hq, hq₀,
    (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ =>
      (MetricBundle.isSmooth_trivial.2 (hq n).1).isSmoothAt x) fun x _ =>
        (MetricBundle.isSmooth_trivial.2 hq₀.1).isSmoothAt x).2 fun x _ => hconv x,
    fun k t y ht => congrArg (fun x => conj (g n₀ x))
      ((hρc k t y ht).trans (hρc k _ y le_rfl).symm), fun n k t y ht => ?_, hG⟩
  have h2 : q₁ (W''.map k (Sum.elim ε' ε₂ k * t, y)) =
      q₁ (W''.map k (Sum.elim ε' ε₂ k * (c + 1), y)) := congrArg (fun x => conj (g' n₀ x))
    ((hρc' k t y ht).trans (hρc' k _ y le_rfl).symm)
  refine congrArg₂ (· * ·) h2 ?_
  rcases k with k | k
  · exact (hev (fun k => (hh k _).2) (by linarith) y).trans
      (hev (fun k => (hh k _).2) (by linarith) y).symm
  · exact (hout _ (by linarith) y).trans (hout _ (by linarith) y).symm

end FurtherProofs.MonopoleKnot
