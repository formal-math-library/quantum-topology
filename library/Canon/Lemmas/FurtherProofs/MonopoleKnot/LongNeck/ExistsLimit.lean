/-
Monopoles on longer and longer necks have limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckLimits

/-!
# Limits on long necks exist

Monopoles with bounded energy on four-manifolds with longer and longer necks have a subsequence
which converges on both halves, after gauge transformations.  In the necks and on the ends it tends
to broken trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.exists_isStretchedLimit`: the limits exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Finitely many properties of subsequences, which hold for further subsequences as well, hold for
one subsequence. -/
private theorem exists_strictMono_forall {K : Type*} [Finite K] {p : K → (ℕ → ℕ) → Prop}
    (hp : ∀ k (ψ φ : ℕ → ℕ), StrictMono φ → p k ψ → p k (ψ ∘ φ))
    (h : ∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∃ φ, StrictMono φ ∧ p k (ψ ∘ φ)) :
    ∃ ψ, StrictMono ψ ∧ ∀ k, p k ψ := by
  obtain ⟨ψ, hψ, h1⟩ := Set.Finite.induction_on (motive := fun s _ => ∃ ψ, StrictMono ψ ∧
    ∀ k ∈ s, p k ψ) univ finite_univ ⟨id, strictMono_id, by simp⟩
    fun {k s} _ _ ⟨ψ, hψ, h1⟩ => by
      obtain ⟨φ, hφ, h2⟩ := h k ψ hψ
      refine ⟨ψ ∘ φ, hψ.comp hφ, fun i hi => ?_⟩
      rcases hi with rfl | hi
      exacts [h2, hp i ψ φ hφ (h1 i hi)]
  exact ⟨ψ, hψ, fun k => h1 k trivial⟩

section End

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {K κ : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {ε : K → ℝ}
  {ε₁ : κ → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {r : ℕ → ℝ} {t₁ B : ℝ}
  {v : ℕ → L → PairSpace} {g : ℕ → L → ℂ} {a : L → PairSpace}

/-- **Broken limits on the outer ends.** -/
private theorem SpincBundle.Ends.IsHalfLimit.exists_isBrokenLimit
    (h : W'.IsHalfLimit r t₁ B v g a) (ht₁ : 0 < t₁) (k : κ) (hN : (N₁ k).IsRegular) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (z : ℕ → ℝ → MonopoleFloer.Field (N₁ k).Slice)
      (τ : Fin (m + 1) → ℕ → ℝ) (w : Fin (m + 1) → ℝ → MonopoleFloer.Field (N₁ k).Slice)
      (x : Fin (m + 2) → MonopoleFloer.Field (N₁ k).Slice), StrictMono φ ∧
      (W'.toEnd (.inr k)).IsBrokenLimit (t₁ + 4) (fun _ => ⊤)
        (fun n => gauge T' (g (φ n)) (v (φ n))) z τ w x := by
  have hs (n : ℕ) := isSmooth_gauge (h.isSmooth_pair n) (h.contMDiff n) (h.norm_eq_one n)
  have hpos {t : ℝ} (ht : 0 < t) :
      (W'.toEnd (.inr k)).sign * t ∈ (W'.toEnd (.inr k)).times := by
    rwa [(W'.toEnd (.inr k)).mem_times, ← mul_assoc, (W'.toEnd (.inr k)).sign_mul_self, one_mul]
  have hB : 0 ≤ B := by
    simpa only [intervalIntegral.integral_same] using h.integral_le 0 (.inr k) t₁ le_rfl (by simp)
  -- the energy of the transforms
  have hE (n : ℕ) (s : ℝ) : ∫ t in t₁..s, fieldInner (W'.toEnd (.inr k)).datum.frame
      ((W'.toEnd (.inr k)).gradient (gauge T' (g n) (v n)) ((W'.toEnd (.inr k)).sign * t))
        ((W'.toEnd (.inr k)).gradient (gauge T' (g n) (v n)) ((W'.toEnd (.inr k)).sign * t)) ≤
          B := by
    rcases le_total t₁ s with hs | hs
    · refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le
        (h.integral_le n (.inr k) s hs (by simp))
      rw [uIcc_of_le hs] at ht
      exact (W'.toEnd (.inr k)).toNeck.fieldInner_gradient_slice_gauge (h.contMDiff n)
        (h.norm_eq_one n) (h.isSmooth_pair n) (hpos (ht₁.trans_le ht.1))
    · rw [intervalIntegral.integral_symm]
      exact (neg_nonpos.2 (intervalIntegral.integral_nonneg hs fun t _ =>
        fieldInner_self_nonneg _ _)).trans hB
  obtain ⟨φ, m, z, τ, w, x, hφ, h1⟩ := (W'.toEnd (.inr k)).exists_isBrokenLimit hN.isMorse ht₁
    (b := fun _ => ⊤) tendsto_const_nhds hs h.isSmooth h.convergesSmoothly
    (fun n => h.time_eq_zero n (.inr k)) (fun n s h1 _ y => by
      rw [(W'.toEnd (.inr k)).toNeck.equation_add_term_gauge (h.contMDiff n) (h.norm_eq_one n)
        (h.isSmooth_pair n), h.equation_eq_zero n (.inr k) s y h1 (by simp), map_zero])
    fun n s _ => hE n s
  exact ⟨φ, m, z, τ, w, x, hφ, h1⟩

end End

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- The same point of the neck in the times of both halves. -/
private theorem IsNeckOf.neg_time (hX : IsNeckOf X S W' W'') (k : K) (t : ℝ) :
    ε k * (t - (2 * r + 6)) = ε' k * (2 * r + 6 - t) := by
  rw [hX.sign_eq k]
  ring

/-- Pairs on the halves of one manifold agree in the middle of the neck. -/
private theorem IsNeckOf.apply_eq (hX : IsNeckOf X S W' W'') {u : M → PairSpace}
    {v : L → PairSpace} {v' : R → PairSpace} (hv : ∀ x, s x < 29 / 16 * r → v x = u (X.left x))
    (hv' : ∀ x, s' x < 29 / 16 * r → v' x = u (X.right x)) (k : K) (t : ℝ) (y : (N k).Slice)
    (h : |t - (r + 3)| ≤ 3 / 4 * r) : v' (W''.map (.inl k) (ε k * (t - (2 * r + 6)), y)) =
      v (W'.map (.inl k) (ε k * t, y)) := by
  have hr := X.pos
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [hv _ (by rw [SpincBundle.Ends.time_map_neck hX.isEndTime_left k (by linarith)]; linarith),
    hX.apply_neck k t y ⟨by linarith, by linarith⟩, hX.neg_time]
  exact hv' _ (by rw [SpincBundle.Ends.time_map_neck hX.isEndTime_right k (by linarith)]; linarith)

end Neck

section Sequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} [Finite K] [Finite κ]
  [Finite κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ}
  {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}

/-- **Broken limits** of monopoles which converge on both halves after one gauge transformation of
the manifold. -/
private theorem exists_isStretchedLimit_of_gauge (hX : ∀ n, IsNeckOf (X n) (S n) W' W'')
    (hr : Tendsto r atTop atTop) (hN : ∀ k, (N k).IsRegular) (hN₁ : ∀ k, (N₁ k).IsRegular)
    (hN₂ : ∀ k, (N₂ k).IsRegular) {t₁ B : ℝ} (ht₁ : 0 < t₁) (hr₁ : ∀ n, 4 * t₁ + 7 ≤ r n)
    {u : ∀ n, M n → PairSpace} {v : ℕ → L → PairSpace} {v' : ℕ → R → PairSpace}
    (hv : ∀ n x, s x < 29 / 16 * r n → v n x = u n ((X n).left x))
    (hv' : ∀ n x, s' x < 29 / 16 * r n → v' n x = u n ((X n).right x)) {f : ℕ → L → ℂ}
    {f' : ℕ → R → ℂ} {a : L → PairSpace} {b : R → PairSpace}
    (ha : ∀ t ≥ t₁, W'.IsHalfLimit r t B v f a) (hb : ∀ t ≥ t₁, W''.IsHalfLimit r t B v' f' b)
    {G : ∀ n, M n → ℂ} (hG : ∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G n))
    (hGf : ∀ n x, s x ≤ 3 / 2 * r n → G n ((X n).left x) = f n x)
    (hGf' : ∀ n x, s' x ≤ 3 / 2 * r n → G n ((X n).right x) = f' n x) :
    ∃ (φ : ℕ → ℕ) (j : K → ℕ) (j₁ : κ → ℕ) (j₂ : κ' → ℕ), StrictMono φ ∧
      IsStretchedLimit (fun n => X (φ n)) W' W'' (t₁ + 4)
        (fun n => gauge (T (φ n)) (G (φ n)) (u (φ n))) a b j j₁ j₂ := by
  choose h z hz hlim using fun k => exists_hasNeckLimit k (hN k) ((hX 0).sign_eq k) hr
    (t₁ := t₁ + 1) (by linarith) (fun n => by linarith [hr₁ n]) (ha _ (by linarith))
    (hb _ (by linarith)) fun n t y => (hX n).apply_eq (hv n) (hv' n) k t y
  -- the gauge transformations agree in the necks
  have hh (k : K) (n : ℕ) : h k n = fun _ => 1 := funext fun y => by
    have hrn := (X n).pos
    have h1 := (hz k n).2.1 (r n + 3) y (by rw [sub_self, abs_zero]; linarith)
    have h2 : s (W'.map (.inl k) (ε k * (r n + 3), y)) = r n + 3 - 3 :=
      SpincBundle.Ends.time_map_neck (hX n).isEndTime_left k (by linarith) y
    have h3 : s' (W''.map (.inl k) (ε' k * (r n + 3), y)) = r n + 3 - 3 :=
      SpincBundle.Ends.time_map_neck (hX n).isEndTime_right k (by linarith) y
    have h4 := (hX n).apply_neck k (r n + 3) y ⟨by linarith, by linarith⟩
    rw [(hX n).neg_time, show 2 * r n + 6 - (r n + 3) = r n + 3 by ring] at h1 h4
    rw [← hGf' n _ (by linarith), ← hGf n _ (by linarith), h4, eq_comm] at h1
    refine (mul_eq_right₀ (norm_ne_zero_iff.1 (ne_of_eq_of_ne ?_ one_ne_zero))).1 h1
    rw [hGf' n _ (by linarith), (hb t₁ le_rfl).norm_eq_one]
  obtain ⟨φ₁, hφ₁, h1⟩ := exists_strictMono_forall (p := fun k χ => HasNeckLimit (N k) (t₁ + 1 + 3)
    (fun n => 2 * r (χ n) + 6) (z k ∘ χ) (h k ∘ χ)) (fun k ψ φ hφ h => h.comp hφ) hlim
  obtain ⟨φ₂, hφ₂, h2⟩ := exists_strictMono_forall (p := fun k χ => ∃ m z τ w x,
    (W'.toEnd (.inr k)).IsBrokenLimit (t₁ + 4) (fun _ => ⊤) (fun n => gauge T' (f (φ₁ (χ n)))
      (v (φ₁ (χ n)))) z (m := m) τ w x)
    (fun k ψ φ hφ ⟨m, z, τ, w, x, h⟩ => ⟨m, _, _, w, x, h.comp tendsto_const_nhds hφ (by linarith)
      fun _ _ _ => rfl⟩) fun k ψ hψ => by
        obtain ⟨φ, m, z, τ, w, x, hφ, h⟩ := ((ha t₁ le_rfl).comp (hφ₁.comp hψ)).exists_isBrokenLimit
          ht₁ k (hN₁ k)
        exact ⟨φ, hφ, m, z, τ, w, x, h⟩
  obtain ⟨φ₃, hφ₃, h3⟩ := exists_strictMono_forall (p := fun k χ => ∃ m z τ w x,
    (W''.toEnd (.inr k)).IsBrokenLimit (t₁ + 4) (fun _ => ⊤) (fun n => gauge T''
      (f' (φ₁ (φ₂ (χ n)))) (v' (φ₁ (φ₂ (χ n))))) z (m := m) τ w x)
    (fun k ψ φ hφ ⟨m, z, τ, w, x, h⟩ => ⟨m, _, _, w, x, h.comp tendsto_const_nhds hφ (by linarith)
      fun _ _ _ => rfl⟩) fun k ψ hψ => by
        obtain ⟨φ, m, z, τ, w, x, hφ, h⟩ := ((hb t₁ le_rfl).comp
          (hφ₁.comp (hφ₂.comp hψ))).exists_isBrokenLimit ht₁ k (hN₂ k)
        exact ⟨φ, hφ, m, z, τ, w, x, h⟩
  have hφ := hφ₁.comp (hφ₂.comp hφ₃)
  -- the transforms on the halves
  have hl (n : ℕ) {x : L} (hx : s x < 3 / 2 * r n) :
      gauge (T n) (G n) (u n) ((X n).left x) = gauge T' (f n) (v n) x :=
    gauge_apply_left (X n) (hG n) (hGf n) hx (hv n x (by linarith [(X n).pos]))
  have hl' (n : ℕ) {x : R} (hx : s' x < 3 / 2 * r n) :
      gauge (T n) (G n) (u n) ((X n).right x) = gauge T'' (f' n) (v' n) x :=
    gauge_apply_left (X n).swap (hG n) (hGf' n) hx (hv' n x (by linarith [(X n).pos]))
  have hleft : S'.pairs.ConvergesSmoothly univ
      (fun n => gauge (T n) (G n) (u n) ∘ (X n).left) a :=
    SpincBundle.convergesSmoothly_congr (X 0).isNeckTime_left.contMDiff.continuous hr
      (ha t₁ le_rfl).convergesSmoothly fun n x => hl n
  have hright : S''.pairs.ConvergesSmoothly univ
      (fun n => gauge (T n) (G n) (u n) ∘ (X n).right) b :=
    SpincBundle.convergesSmoothly_congr (X 0).isNeckTime_right.contMDiff.continuous hr
      (hb t₁ le_rfl).convergesSmoothly fun n x => hl' n
  choose j τ w x c hτ hw hx hfirst hlast hmoves _ _ using fun k => (h1 k).comp (hφ₂.comp hφ₃)
  choose j₁ z₁ τ₁ w₁ x₁ hz₁ using h2
  choose j₂ z₂ τ₂ w₂ x₂ hz₂ using h3
  have hneg (n : ℕ) : -1 < 3 / 2 * r n := by linarith [(X n).pos]
  have ht4 : t₁ + 1 + 3 = t₁ + 4 := by ring
  simp only [ht4] at hτ hfirst hlast
  have hzs (k : K) (n : ℕ) : IsSmoothFamily (z k n) := by
    have h1 := isSmoothFamily_comp (hz k n).2.2.1.1 (f := fun t : ℝ => ε k * t)
      (contDiff_const.mul contDiff_id)
    simpa only [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul] using h1
  refine ⟨_, j, j₁, j₂, hφ, by linarith, (ha t₁ le_rfl).isSmooth, (hb t₁ le_rfl).isSmooth,
    fun m Q h1 hQ ε hε => hφ.tendsto_atTop.eventually (hleft m Q h1 hQ ε hε),
    fun m Q h1 hQ ε hε => hφ.tendsto_atTop.eventually (hright m Q h1 hQ ε hε),
    fun k => ⟨fun n => z k (φ₁ (φ₂ (φ₃ n))), τ k, w k, x k, hτ k, fun n => hzs k _,
      fun n => (hz k _).2.2.1.mono fun t ht => ⟨by linarith [ht.1], ht.2.trans (by
        simp only [Function.comp_apply]
        linarith)⟩, fun n t ht htr => ?_, fun n t ht htr => ?_, hw k, hx k, hfirst k, hlast k,
          hmoves k⟩,
    fun k => ⟨_, _, _, _, (hz₁ k).comp tendsto_const_nhds hφ₃ (by linarith) fun n y hy => hl _ ?_⟩,
    fun k => ⟨_, _, _, _, (hz₂ k).comp tendsto_const_nhds strictMono_id (by linarith)
      fun n y hy => hl' _ ?_⟩⟩
  · simp only [Function.comp_apply] at htr
    set n' := φ₁ (φ₂ (φ₃ n))
    have hr' := (X n').pos
    have h1 := (W'.toEnd (.inl k)).time_slice_eq (u := gauge (T n') (G n') (u n') ∘ (X n').left)
      (t := ε k * t) fun y => (hl n' (by
        refine (SpincBundle.Ends.time_map_neck (hX n').isEndTime_left k (by linarith) y).trans_lt ?_
        linarith)).trans ((W'.toEnd (.inl k)).toPath_time_slice _ _).symm
    exact ⟨h1.1.trans ((ha t₁ le_rfl).time_eq_zero n' (.inl k) t (by linarith)),
      h1.2.trans ((hz k n').2.2.2.1 t (by linarith) htr)⟩
  · simp only [Function.comp_apply] at htr
    set n' := φ₁ (φ₂ (φ₃ n))
    have hr' := (X n').pos
    have h1 := (W''.toEnd (.inl k)).time_slice_eq (u := gauge (T n') (G n') (u n') ∘ (X n').right)
      (t := ε' k * t) fun y => (hl' n' (by
        refine (SpincBundle.Ends.time_map_neck (hX n').isEndTime_right k (by linarith)
          y).trans_lt ?_
        linarith)).trans ((W''.toEnd (.inl k)).toPath_time_slice _ _).symm
    refine ⟨h1.1.trans ((hb t₁ le_rfl).time_eq_zero n' (.inl k) t (by linarith)),
      h1.2.trans (((hz k n').2.2.2.2 t (by linarith) htr).trans ?_)⟩
    rw [hh, gaugeField_one]
    rfl
  · exact (SpincBundle.Ends.time_map_outer (hX 0).isEndTime_left k hy).trans_lt (hneg _)
  · exact (SpincBundle.Ends.time_map_outer (hX 0).isEndTime_right k hy).trans_lt (hneg _)

/-- **Broken limits** of monopoles which converge on both halves after gauge transformations of the
halves. -/
private theorem exists_isStretchedLimit_of_isHalfLimit (hX : ∀ n, IsNeckOf (X n) (S n) W' W'')
    (hr : Tendsto r atTop atTop) (hN : ∀ k, (N k).IsRegular) (hN₁ : ∀ k, (N₁ k).IsRegular)
    (hN₂ : ∀ k, (N₂ k).IsRegular) {t₁ B : ℝ} (ht₁ : 0 < t₁) (hr₁ : ∀ n, 4 * t₁ + 3 ≤ r n)
    {u : ∀ n, M n → PairSpace} {v : ℕ → L → PairSpace} {v' : ℕ → R → PairSpace}
    (hv : ∀ n x, s x < 29 / 16 * r n → v n x = u n ((X n).left x))
    (hv' : ∀ n x, s' x < 29 / 16 * r n → v' n x = u n ((X n).right x)) {g : ℕ → L → ℂ}
    {g' : ℕ → R → ℂ} {a : L → PairSpace} {b : R → PairSpace} (ha : W'.IsHalfLimit r t₁ B v g a)
    (hb : W''.IsHalfLimit r t₁ B v' g' b) :
    ∃ (φ : ℕ → ℕ) (w : ∀ n, M (φ n) → PairSpace) (t₀ : ℝ) (a : L → PairSpace) (b : R → PairSpace)
      (j : K → ℕ) (j₁ : κ → ℕ) (j₂ : κ' → ℕ), StrictMono φ ∧
      (∀ n, IsGaugeEquivalent (T (φ n)) (u (φ n)) (w n)) ∧
      IsStretchedLimit (fun n => X (φ n)) W' W'' t₀ w a b j j₁ j₂ := by
  have := Fintype.ofFinite K
  choose h z hz hlim using fun k => exists_hasNeckLimit k (hN k) ((hX 0).sign_eq k) hr ht₁ hr₁ ha hb
    fun n t y => (hX n).apply_eq (hv n) (hv' n) k t y
  obtain ⟨φ₁, hφ₁, h1⟩ := exists_strictMono_forall (p := fun k χ => HasNeckLimit (N k) (t₁ + 3)
    (fun n => 2 * r (χ n) + 6) (z k ∘ χ) (h k ∘ χ)) (fun k ψ φ hφ h => h.comp hφ) hlim
  choose _ _ _ _ h₀ _ _ _ _ _ _ hh₀ hhlim using h1
  obtain ⟨n₀, t₀, p, q, q₀, G, hp, hq, hq₀, hqlim, hpt, hqt, hG⟩ := exists_joined_gauge
    (X := fun n => X (φ₁ n)) (fun n => hX (φ₁ n)) (hr.comp hφ₁.tendsto_atTop)
    (g := fun n => g (φ₁ n)) (g' := fun n => g' (φ₁ n)) (h := fun k n => h k (φ₁ n)) (h₀ := h₀)
    (fun n => ⟨ha.contMDiff _, ha.norm_eq_one _⟩) (fun n => ⟨hb.contMDiff _, hb.norm_eq_one _⟩)
    (fun k n => (hz k (φ₁ n)).1) hh₀ hhlim fun n k => (hz k (φ₁ n)).2.1
  set t₂ := max t₁ t₀ + 1
  have h12 : t₁ < t₂ := (le_max_left _ _).trans_lt (lt_add_one _)
  have h02 : t₀ < t₂ := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hr.comp hφ₁.tendsto_atTop).eventually_ge_atTop
    (4 * t₂ + 7))
  have hφ₂ : StrictMono fun n => n + max n₀ n₁ := fun i j hij => Nat.add_lt_add_right hij _
  have hconst : (MetricBundle.trivial T' ℂ).ConvergesSmoothly univ (fun _ => p) p :=
    (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ =>
      (MetricBundle.isSmooth_trivial.2 hp.1).isSmoothAt x) fun x _ =>
        (MetricBundle.isSmooth_trivial.2 hp.1).isSmoothAt x).2 fun x _ =>
          SmoothConvergence.tendstoNearM_const isOpen_univ (mem_univ x) hp.1.contMDiffOn
  obtain ⟨φ₃, j, j₁, j₂, hφ₃, h3⟩ := exists_isStretchedLimit_of_gauge
    (X := fun n => X (φ₁ (n + max n₀ n₁))) (fun n => hX _)
    (hr.comp (hφ₁.comp hφ₂).tendsto_atTop) hN hN₁ hN₂ (t₁ := t₂) (B := B) (ht₁.trans h12)
    (fun n => hn₁ _ ((le_max_right _ _).trans le_add_self)) (fun n => hv _) (fun n => hv' _)
    (fun t ht => (ha.comp (hφ₁.comp hφ₂)).gaugeTransform ht₁ (q := fun _ => p) (fun _ => hp) hp
      hconst (h12.le.trans ht) (h02.trans_le ht) fun _ => hpt)
    (fun t ht => (hb.comp (hφ₁.comp hφ₂)).gaugeTransform ht₁ (q := fun n => q (n + max n₀ n₁))
      (fun n => hq _) hq₀
        (fun m Q h1 hQ ε hε => hφ₂.tendsto_atTop.eventually (hqlim m Q h1 hQ ε hε))
        (h12.le.trans ht) (h02.trans_le ht) fun n => hqt _)
    (G := fun n => G (n + max n₀ n₁)) (fun n => (hG _ ((le_max_left _ _).trans le_add_self)).1.1)
    (fun n => (hG _ ((le_max_left _ _).trans le_add_self)).2.1)
    fun n => (hG _ ((le_max_left _ _).trans le_add_self)).2.2
  exact ⟨fun n => φ₁ (φ₃ n + max n₀ n₁), _, _, _, _, j, j₁, j₂, hφ₁.comp (hφ₂.comp hφ₃),
    fun n => ⟨_, (hG _ ((le_max_left _ _).trans le_add_self)).1.1,
      (hG _ ((le_max_left _ _).trans le_add_self)).1.2, rfl⟩, h3⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace L] [BorelSpace L] [T2Space L] [SigmaCompactSpace L] [MeasurableSpace E'']
  [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R] [SigmaCompactSpace R]
  [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'}

/-- **Limits on longer and longer necks.**  Monopoles with bounded energy on both halves have a
subsequence which converges after gauge transformations. -/
theorem IsStretching.exists_isStretchedLimit (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    {m : ℕ → Λ × Λ'} {m₀ : Λ × Λ'}
    (hm : Tendsto m atTop (𝓝 m₀)) {u : ∀ n, M n → PairSpace} (hu : ∀ n, (S n).pairs.IsSmooth (u n))
    (heq : ∀ n y, (S n).theory.equation ((P n).metric (m n)) (u n) y +
      (P n).term (m n) (u n) y = 0)
    (hE : ∃ᶠ t₀ in atTop, ∃ B, ∀ᶠ n in atTop,
      W'.HasEnergyAtMost t₀ (r n + 3) B (u n ∘ (X n).left) ∧
        W''.HasEnergyAtMost t₀ (r n + 3) B (u n ∘ (X n).right)) :
    ∃ (φ : ℕ → ℕ) (w : ∀ n, M (φ n) → PairSpace) (t₀ : ℝ) (a : L → PairSpace) (b : R → PairSpace)
      (j : K → ℕ) (j₁ : κ → ℕ) (j₂ : κ' → ℕ), StrictMono φ ∧
      (∀ n, IsGaugeEquivalent (T (φ n)) (u (φ n)) (w n)) ∧
      IsStretchedLimit (fun n => X (φ n)) W' W'' t₀ w a b j j₁ j₂ := by
  obtain ⟨R₀, hR₀⟩ := hX.exists_isHalf
  obtain ⟨R₁, -, hR₁⟩ :=
    hX.hasRegularEnds_left.hasEnds.isAdapted.exists_equation_eq W'.isEndSystem
  obtain ⟨R₂, -, hR₂⟩ :=
    hX.hasRegularEnds_right.hasEnds.isAdapted.exists_equation_eq W''.isEndSystem
  obtain ⟨t₁, ⟨B, hB⟩, ht₁⟩ := (hE.and_eventually (eventually_gt_atTop (max (max R₁ R₂) 3))).exists
  have h1 : R₁ < t₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht₁
  have h2 : R₂ < t₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht₁
  have h3 : 3 ≤ t₁ := (le_max_right _ _).trans ht₁.le
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hB.and (hX.tendsto.eventually_ge_atTop (max R₀ (4 * t₁ + 3))))
  have hr₀ (n : ℕ) : R₀ ≤ r (n + n₀) := (le_max_left _ _).trans (hn₀ _ le_add_self).2
  have hr₁ (n : ℕ) : 4 * t₁ + 3 ≤ r (n + n₀) := (le_max_right _ _).trans (hn₀ _ le_add_self).2
  have hν : StrictMono fun n => n + n₀ := fun i j hij => Nat.add_lt_add_right hij _
  -- the pairs on the halves
  choose v hv hvu hve using fun n => (hR₀ (n + n₀)).1.exists_eq (X (n + n₀)).isNeckHalf_left
    (X (n + n₀)).isNeckTime_left (X (n + n₀)).isNeckTime (X (n + n₀)).pos (q := 29 / 16)
      (by norm_num) (by linarith [hr₀ n, hr₁ n]) (hX.isNeckOf (n + n₀)).isIdentification_plus_left
        (hu (n + n₀)) (heq (n + n₀))
  choose v' hv' hvu' hve' using fun n => (hR₀ (n + n₀)).2.1.exists_eq (X (n + n₀)).isNeckHalf_right
    (X (n + n₀)).isNeckTime_right (X (n + n₀)).isNeckTime.neg (X (n + n₀)).pos (q := 29 / 16)
      (by norm_num) (by linarith [hr₀ n, hr₁ n]) (hX.isNeckOf (n + n₀)).isIdentification_plus_right
        (hu (n + n₀)) (heq (n + n₀))
  -- their energy
  have h4 {t₀ B : ℝ} (ht₀ : 0 < t₀) {n : ℕ} (hn : t₀ ≤ r (n + n₀))
      (h : W'.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (u (n + n₀) ∘ (X (n + n₀)).left) ∧
        W''.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (u (n + n₀) ∘ (X (n + n₀)).right)) :
      W'.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (v n) ∧
        W''.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (v' n) :=
    ⟨h.1.congr (hX.isNeckOf 0).isEndTime_left (X _).pos ht₀ hn fun x hx =>
      (hvu n x (by linarith [hr₁ n])).symm, h.2.congr (hX.isNeckOf 0).isEndTime_right (X _).pos ht₀
        hn fun x hx => (hvu' n x (by linarith [hr₁ n])).symm⟩
  have h5 : ∃ᶠ t₀ in atTop, ∃ B, ∀ᶠ n in atTop, W'.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (v n) ∧
      W''.HasEnergyAtMost t₀ (r (n + n₀) + 3) B (v' n) :=
    (hE.and_eventually (eventually_gt_atTop 0)).mono fun t₀ ⟨⟨B, hB⟩, ht₀⟩ => ⟨B,
      (hν.tendsto_atTop.eventually (hB.and (hX.tendsto.eventually_ge_atTop t₀))).mono fun n hn =>
        h4 ht₀ hn.2 hn.1⟩
  have h6 (n : ℕ) := h4 (by linarith) (by linarith [hr₁ n]) (hn₀ (n + n₀) le_add_self).1
  -- the limits on the halves
  obtain ⟨φ, g, a, hφ, ha⟩ := SpincBundle.Ends.exists_isHalfLimit
    hX.hasRegularEnds_left.isPerturbation_or_disjoint (hX.isNeckOf 0).isEndTime_left
    (hX.tendsto.comp hν.tendsto_atTop)
    ((continuous_fst.tendsto m₀).comp (hm.comp hν.tendsto_atTop)) hv hve
    (h5.mono fun _ ⟨B, h⟩ => ⟨B, h.mono fun _ h => h.1⟩) hR₁ h1 h3 hr₁ fun n => (h6 n).1
  obtain ⟨χ, g', b, hχ, hb⟩ := SpincBundle.Ends.exists_isHalfLimit
    hX.hasRegularEnds_right.isPerturbation_or_disjoint (hX.isNeckOf 0).isEndTime_right
    (hX.tendsto.comp (hν.comp hφ).tendsto_atTop)
    ((continuous_snd.tendsto m₀).comp (hm.comp (hν.comp hφ).tendsto_atTop)) (fun n => hv' (φ n))
    (fun n => hve' (φ n)) (h5.mono fun _ ⟨B, h⟩ => ⟨B, hφ.tendsto_atTop.eventually
      (h.mono fun _ h => h.2)⟩) hR₂ h2 h3 (fun n => hr₁ (φ n)) fun n => (h6 (φ n)).2
  obtain ⟨ψ, w, t₀, a, b, j, j₁, j₂, hψ, h⟩ := exists_isStretchedLimit_of_isHalfLimit
    (fun n => hX.isNeckOf (φ (χ n) + n₀)) (hX.tendsto.comp (hν.comp (hφ.comp hχ)).tendsto_atTop)
    (fun k => hX.hasRegularEnds_left.isRegular (.inl k))
    (fun k => hX.hasRegularEnds_left.isRegular (.inr k))
    (fun k => hX.hasRegularEnds_right.isRegular (.inr k)) (by linarith) (fun n => hr₁ _)
    (fun n => hvu _) (fun n => hvu' _) (ha.comp hχ) hb
  exact ⟨_, w, t₀, a, b, j, j₁, j₂, hν.comp (hφ.comp (hχ.comp hψ)), h⟩

end Sequences

end FurtherProofs.MonopoleKnot
