/-
The functional along a cylinder where the equation has another term for some time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The functional along a cylinder

Along a cylinder the functional of the slices of a monopole decreases.  If the equation has another
term for some time, then the functional may increase, by no more than a multiple of this time.  The
factor only depends on the growth of the term.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.HasGrowth N τ J B`: terms of linear growth `B`, for
  times in `J`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.sum_functional_le`: the
  functional at the ends of a union of cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- If the equation has another term of linear growth `B`, the functional increases at most with the
slope `C`. -/
def SliceDatum.IsSlope (D : SliceDatum) (B C : ℝ) : Prop :=
  ∀ x r, IsSmoothField x → IsSmoothField r →
    fieldNorm D.frame 0 r ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) →
      -fieldInner D.frame (gradient D.isLocalFrameOn D.field D.perturbation x)
        (gradient D.isLocalFrameOn D.field D.perturbation x + r) ≤ C

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace Neck

/-- The term `τ` of the equation is given by maps of pairs on the slices, which grow at most
linearly in the spinor and are zero for times which are not in `J`. -/
def HasGrowth (N : S.Neck) (τ : (M → PairSpace) → M → PairSpace) (J : Set ℝ) (B : ℝ) : Prop :=
  ∃ p : ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice,
    (∀ v, S.pairs.IsSmooth v → ∀ t y,
      τ v (N.map (t, y)) = N.datum.pathEquiv (0, fun t => p t (N.slice v t)) (t, y)) ∧
    (∀ t ∉ J, ∀ x, p t x = 0) ∧ ∀ t x, IsSmoothField x → IsSmoothField (p t x) ∧
      fieldNorm N.datum.frame 0 (p t x) ≤
        B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume N.datum.frame) + 1)

variable {N : S.Neck} {τ τ' : (M → PairSpace) → M → PairSpace} {J : Set ℝ} {B B' : ℝ}

theorem HasGrowth.mono (h : N.HasGrowth τ J B) (hB : B ≤ B') : N.HasGrowth τ J B' :=
  h.imp fun _ hp => ⟨hp.1, hp.2.1, fun t x hx => ⟨(hp.2.2 t x hx).1, (hp.2.2 t x hx).2.trans
    (mul_le_mul_of_nonneg_right hB (by positivity))⟩⟩

/-- The growth only depends on the values on the neck. -/
theorem HasGrowth.congr (h : N.HasGrowth τ J B) (h' : ∀ v p, τ' v (N.map p) = τ v (N.map p)) :
    N.HasGrowth τ' J B :=
  h.imp fun _ hp => ⟨fun v hv t y => (h' v (t, y)).trans (hp.1 v hv t y), hp.2⟩

/-- Sums of terms. -/
theorem HasGrowth.add (h : N.HasGrowth τ J B) (h' : N.HasGrowth τ' J B') :
    N.HasGrowth (fun v x => τ v x + τ' v x) J (B + B') := by
  obtain ⟨p, hp, h0, hB⟩ := h
  obtain ⟨p', hp', h0', hB'⟩ := h'
  refine ⟨p + p', fun v hv t y => ?_, fun t ht x => ?_, fun t x hx =>
    ⟨⟨(hB t x hx).1.1.add (hB' t x hx).1.1, (hB t x hx).1.2.add (hB' t x hx).1.2⟩, ?_⟩⟩
  · refine (congrArg₂ (· + ·) (hp v hv t y) (hp' v hv t y)).trans ?_
    refine (toPath_add N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
      0 0 (fun t => p t (N.slice v t)) (fun t => p' t (N.slice v t)) (t, y)).symm.trans ?_
    rw [add_zero]
    rfl
  · exact (congrArg₂ (· + ·) (h0 t ht x) (h0' t ht x)).trans (add_zero 0)
  · rw [add_mul]
    exact (fieldNorm_add_le N.datum.isLocalFrameOn 0 (hB t x hx).1 (hB' t x hx).1).trans
      (add_le_add (hB t x hx).2 (hB' t x hx).2)

/-- Multiples of terms. -/
theorem HasGrowth.const_smul (h : N.HasGrowth τ J B) (s : ℝ) :
    N.HasGrowth (fun v x => s • τ v x) J (|s| * B) := by
  obtain ⟨p, hp, h0, hB⟩ := h
  refine ⟨s • p, fun v hv t y => ?_, fun t ht x => ?_, fun t x hx =>
    ⟨isSmoothField_smul (hB t x hx).1 s, ?_⟩⟩
  · refine (congrArg (s • ·) (hp v hv t y)).trans ?_
    refine (toPath_smul N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
      0 (fun t => p t (N.slice v t)) (t, y) fun _ => s).symm.trans ?_
    simp only [Pi.zero_apply, smul_zero]
    rfl
  · exact (congrArg (s • ·) (h0 t ht x)).trans (smul_zero s)
  · rw [mul_assoc]
    exact (fieldNorm_smul N.datum.isLocalFrameOn 0 (hB t x hx).1 s).trans_le
      (mul_le_mul_of_nonneg_left (hB t x hx).2 (abs_nonneg s))

/-- The pair zero on the slices. -/
private theorem pathEquiv_zero (D : SliceDatum) (p : ℝ × D.Slice) : D.pathEquiv (0, 0) p = 0 := by
  have h := toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 0 p fun _ => 0
  simp only [zero_smul] at h
  exact h

/-- The norm of the pair zero. -/
private theorem fieldNorm_zero (D : SliceDatum) : IsSmoothField (0 : MonopoleFloer.Field D.Slice) ∧
    fieldNorm D.frame 0 (0 : MonopoleFloer.Field D.Slice) = 0 := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := fieldNorm_smul D.isLocalFrameOn 0 h0 0
  rw [zero_smul, abs_zero, zero_mul] at h1
  exact ⟨h0, h1⟩

/-- Terms which vanish on the neck. -/
theorem hasGrowth_of_eq_zero (h : ∀ v p, τ v (N.map p) = 0) : N.HasGrowth τ J 0 :=
  ⟨0, fun v _ t y => (h v _).trans (pathEquiv_zero N.datum (t, y)).symm, fun _ _ _ => rfl,
    fun _ _ _ => (fieldNorm_zero N.datum).imp id fun h => h.le.trans_eq (zero_mul _).symm⟩

/-- Finite sums of terms. -/
theorem HasGrowth.sum {A : Type*} {s : Finset A} {τ : A → (M → PairSpace) → M → PairSpace}
    {B : A → ℝ} (h : ∀ j ∈ s, N.HasGrowth (τ j) J (B j)) :
    N.HasGrowth (fun v x => ∑ j ∈ s, τ j v x) J (∑ j ∈ s, B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hasGrowth_of_eq_zero fun _ _ => rfl
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hj]
    exact h.1.add (ih h.2)

/-- Perturbations of the slices with a bounded weight. -/
theorem hasGrowth_term (hN : N.times = univ)
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) (hB : ∀ x, IsSmoothField x →
      fieldNorm N.datum.frame 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume N.datum.frame) + 1))
    {w : ℝ → ℝ} {C : ℝ} (hw : ∀ t, |w t| ≤ C) (hJ : ∀ t ∉ J, w t = 0) :
    N.HasGrowth ((N.perturb hq).term w) J (C * B) := by
  refine ⟨fun t x => w t • q x, fun v hv t y => ?_, fun t ht x => ?_, fun t x hx =>
    ⟨isSmoothField_smul (isSmoothField_apply hq.smooth hx) (w t), ?_⟩⟩
  · have h3 : (t, y) ∈ N.map.source := N.source_map ▸ ⟨hN ▸ mem_univ t, mem_univ y⟩
    refine ((N.perturb hq).term_eq_smul w v (N.map (t, y))).trans ((congrArg₂ (· • ·)
      (congrArg (fun p => w p.1) (N.map.left_inv h3))
      ((N.perturb hq).term_one_map v (t := t) (hN ▸ mem_univ t) y)).trans ?_)
    refine (toPath_smul N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
      0 (fun t => q (N.slice v t)) (t, y) w).symm.trans ?_
    simp only [Pi.zero_apply, smul_zero]
    rfl
  · exact (congrArg (· • q x) (hJ t ht)).trans (zero_smul ℝ _)
  · rw [fieldNorm_smul N.datum.isLocalFrameOn 0 (isSmoothField_apply hq.smooth hx), mul_assoc]
    exact mul_le_mul (hw t) (hB _ hx) (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hw t))

/-- Self-dual forms. -/
theorem exists_hasGrowth_of_isForm (hN : N.times = univ) {η : M → PairSpace} (hη : S.IsForm η)
    (hJ : IsCompact J) (h0 : ∀ t ∉ J, ∀ y, η (N.map (t, y)) = 0) :
    ∃ B, N.HasGrowth (fun _ => η) J B := by
  have h1 : N.datum.spinc.pairs.IsSmooth fun p => η (N.map p) :=
    SliceDatum.isSmooth_targets.1 (MetricBundle.isSmooth_iff.2 fun p =>
      (N.isIdentification_targets.isSmoothAt_comp_iff
        (N.source_map ▸ ⟨hN ▸ mem_univ _, mem_univ _⟩)).2 (hη.isSmooth.isSmoothAt _))
  obtain ⟨⟨c, z⟩, hz⟩ := N.datum.pathEquiv.surjective fun p => η (N.map p)
  rw [← hz, SliceDatum.isSmooth_pathEquiv] at h1
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff h1,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h1⟩
  have hc : c = 0 := by
    funext t y
    exact (congrArg (fun p : PairSpace => p.fst 0) (congrFun hz (t, y))).trans (hη.eq_zero _).1
  obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn
    (continuous_fieldNorm_family N.datum.isLocalFrameOn hzs 0).continuousOn
  refine ⟨|C|, fun t _ => J.indicator z t, fun v _ t y => ?_, fun t ht _ =>
    indicator_of_notMem ht z, fun t x _ => ?_⟩
  · by_cases ht : t ∈ J
    · exact (congrFun hz (t, y)).symm.trans (N.datum.pathEquiv_congr (congrFun hc t)
        (indicator_of_mem ht z).symm)
    · exact (h0 t ht y).trans ((pathEquiv_zero N.datum (t, y)).symm.trans
        (N.datum.pathEquiv_congr rfl (indicator_of_notMem ht z).symm))
  · dsimp only
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      exact ⟨MonopoleKnot.isSmoothField_slice hzs t, ((le_abs_self _).trans ((hC t ht).trans
        (le_abs_self C))).trans (le_mul_of_one_le_right (abs_nonneg C)
          (le_add_of_nonneg_left (Real.sqrt_nonneg _)))⟩
    · rw [indicator_of_notMem ht]
      exact (fieldNorm_zero N.datum).imp id fun h => h.trans_le (by positivity)

/-- **The functional along a neck** where the equation has another term for the times between `a`
and `b`. -/
theorem HasGrowth.functional_sub_le [BoundarylessManifold I M] (hN : N.times = univ) {a b : ℝ}
    (hab : a ≤ b) (h : N.HasGrowth τ (Icc a b) B) {C : ℝ} (hC : N.datum.IsSlope B C)
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    (h0 : ∀ p, S.equation v (N.map p) + (N.term 1 v (N.map p) + τ v (N.map p)) = 0) {s t : ℝ}
    (hs : s ≤ a) (ht : b ≤ t) :
    N.datum.functional (N.slice v t) - N.datum.functional (N.slice v s) ≤ C * (b - a) := by
  obtain ⟨p, hp, hp0, hpB⟩ := h
  have h1 (u : ℝ) := N.isSmoothField_slice hv (hN ▸ mem_univ u)
  refine N.functional_sub_le hv (r := fun u => p u (N.slice v u)) hs hab ht
    (fun _ _ => hN ▸ mem_univ _) (fun u _ y => ?_) (fun u hu => hp0 u hu _) fun u _ =>
      hC _ _ (h1 u) (hpB u _ (h1 u)).1 (hpB u _ (h1 u)).2
  refine (congrArg (S.equation v (N.map (u, y)) + ·) ?_).trans (h0 (u, y))
  rw [hp v hv u y, N.term_one_map v (hN ▸ mem_univ u) y]
  refine Eq.trans ?_ (toPath_add N.datum.isLocalFrameOn N.datum.contMDiff_field
    N.datum.field_ne_zero 0 0 (fun t => N.datum.perturbation (N.slice v t))
      (fun t => p t (N.slice v t)) (u, y))
  rw [add_zero]
  rfl

end Neck

namespace Cobordism.IsCylinder

/-- **The functional at the ends of a union of cylinders**, if the equation for the metric of the
cylinders has another term for the times between `a` and `b`. -/
theorem sum_functional_le [BoundarylessManifold I M] {ι : Type} [Fintype ι] {N : ι → SliceDatum}
    {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
    (h : W.IsCylinder c) {a b B : ℝ} (hab : a ≤ b) {C : ι → ℝ} (hC : ∀ i, (N i).IsSlope B (C i))
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
    (hl : P.metric l = 1) (hP : ∀ i, (h.neck i).HasGrowth
      (fun v x => P.term l v x - (h.neck i).term 1 v x) (Icc a b) B)
    {c' : Λ → (M → PairSpace) → Φ} [Zero Φ] {v : M → PairSpace}
    (hz : (P.problem c').IsSolution (l, v)) {y : ∀ k, MonopoleFloer.Field (Sum.elim N N k).Slice}
    (hy : ∀ k, IsSmoothField (y k)) (hv : IsAsymptotic W.toEnd v y) :
    ∑ k, Sum.elim (fun _ => -1) (fun _ => 1) k * (Sum.elim N N k).functional (y k) ≤
      (∑ i, C i) * (b - a) := by
  obtain ⟨r, -, hr⟩ := h.exists_slice_eq
  have h0 (i : ι) (p : ℝ × (N i).Slice) : S.equation v (c i p) + ((h.neck i).term 1 v (c i p) +
      (P.term l v (c i p) - (h.neck i).term 1 v (c i p))) = 0 := by
    rw [add_sub_cancel, ← S.theory_equation_eq hv.1 (.of_forall fun y =>
      congrArg (fun G : T.Stretch => G.toFun y) hl)]
    exact congrFun hz.equation_eq_zero (c i p)
  have h1 (i : ι) : (N i).functional (y (.inr i)) - (N i).functional (y (.inl i)) ≤
      C i * (b - a) := by
    obtain ⟨R, δ, hδ, h1⟩ := hv.2 (.inr i)
    obtain ⟨R', δ', hδ', h2⟩ := hv.2 (.inl i)
    refine le_of_tendsto ((h1.tendsto_functional hδ hv.1 (hy _)).sub
      (h2.tendsto_functional hδ' hv.1 (hy _))) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (b - r),
      eventually_ge_atTop (-a - r)] with s hs hb ha
    have h3 := ((hr i v (1 * s)).2 (mul_pos zero_lt_one hs)).2
    have h4 := ((hr i v (-1 * s)).1 (mul_neg_of_neg_of_pos (by norm_num) hs)).2
    refine le_of_eq_of_le (congrArg₂ (fun x y => (N i).functional x - (N i).functional y) h3 h4)
      ((hP i).functional_sub_le rfl hab (hC i) hv.1 (h0 i) ?_ ?_)
    · linarith
    · linarith
  rw [Fintype.sum_sum_type, add_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => le_of_eq_of_le ?_ (h1 i)
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

end Cobordism.IsCylinder

end SpincBundle

end FurtherProofs.MonopoleKnot
