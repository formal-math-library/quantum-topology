/-
Regular equations on a union of cylinders with a triangular matrix of numbers of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.SlabNumber
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular

/-!
# Thin slabs

A union of cylinders has equations which are constant in time off a slab as thin as we like, and
regular up to dimension zero: the perturbations of the slices are turned off for a short time, when
a small self-dual form acts.  On a slab which is thin enough the numbers of monopoles are a
triangular matrix with signs on the diagonal.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_isRegularTo`: the equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.eventually_triangular`: the matrix
  for thin slabs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_triangular`: **the matrix**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {ι : Type} [Fintype ι] {N : ι → SliceDatum} {W : S.Cobordism N N}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} (h : W.IsCylinder c)
  (hN : ∀ i, (N i).IsRegular)
include hN

variable {h} in
/-- **Small forms** make equations regular if no perturbation acts on a slab. -/
theorem IsOn.exists_isForm {P : S.Family Unit} (hP : h.IsOn P) {a δ : ℝ} (ha : 0 < a) (haδ : a ≤ δ)
    (hw : ∀ m, ∀ t ∈ Ioo (-a) a, (P.neckTerm m).weight t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : M → PairSpace) (hη : S.IsForm η), tsupport η ⊆ ⋃ i, c i '' Ioo (-a) a ×ˢ univ ∧
      (∀ x, ‖η x‖ ≤ ε) ∧ (∀ i, (h.neck i).HasGrowth (fun _ => η) (Icc (-δ) δ) ε) ∧
      ∀ x, ((P.addForm (b := fun _ => 1) contDiff_const hη).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x} 0 := by
  obtain ⟨K, hK, hKa, hKP, hKU⟩ := hP.exists_isCompact_disjoint (neg_lt_self ha) hw
  obtain ⟨η, hη, hηK, hr⟩ := hP.hasNecks.exists_isForm (Sum.rec hN hN)
    (fun U hU hne => h.exists_lt_time 0 hU hne) (f := fun _ => ()) contDiff_const
    (fun _ _ _ => ⟨0, rfl⟩) (k := 0) hK hKP hKU
  choose A hA using h.exists_hasGrowth_of_isForm (s := -δ) (t := δ) hη <| (hηK.trans hKa).trans <|
    iUnion_mono fun i => image_mono <| prod_mono_left fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C, hC⟩ := hη.hasCompactSupport.norm.exists_bound_of_continuous hη.isSmooth.continuous_norm
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ i, |A i| + |C|) / ε)
  rw [div_le_iff₀ hε] at hn
  have h0 : 0 ≤ ∑ i, |A i| := by positivity
  have h1 : S.IsForm ((n + 1 : ℝ)⁻¹ • η) := ⟨hη.isSmooth.const_smul _,
    hη.hasCompactSupport.smul_left, fun x => ⟨by simp [(hη.eq_zero x).1],
      by simp [(hη.eq_zero x).2]⟩⟩
  refine ⟨_, h1, ((closure_mono (Function.support_const_smul_subset _ _)).trans hηK).trans hKa,
    fun x => ?_, fun i => ((hA i).const_smul (n + 1 : ℝ)⁻¹).mono ?_, fun x => ?_⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have h2 := (Real.le_norm_self _).trans (hC x)
    linarith [le_abs_self C]
  · rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith [le_abs_self (A i), abs_nonneg C, Finset.single_le_sum (f := fun i => |A i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)]
  · have h2 : (P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).term =
        (P.addForm (b := fun _ => 1) contDiff_const h1).term := by
      funext l v x
      rw [Family.addForm_term, Family.addForm_term, one_smul, Pi.smul_apply]
    have h3 := hr n x
    rwa [Family.problem, h2] at h3

/-- **Regular equations** which are constant off a slab, and whose terms there grow almost as slowly
as those of the data. -/
theorem exists_isRegularTo {B : ι → ℝ}
    (hB : ∀ i x, IsSmoothField x → fieldNorm (N i).frame 0 ((N i).perturbation x) ≤
      B i * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (N i).frame) + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (b : Unit → ℝ) (hb : ContDiff ℝ ∞ b) (η : M → PairSpace)
      (hη : S.IsForm η), (∃ δ > 0, ∀ t, |t| < δ → w t = 0) ∧ (∀ t, δ < |t| → w t = 1) ∧
      (∀ x, (((h.family Unit hw).addForm hb hη).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x} 0) ∧
      ∀ i, (h.neck i).HasGrowth (fun v x => ((h.family Unit hw).addForm hb hη).term () v x -
        (h.neck i).term 1 v x) (Icc (-δ) δ) (B i + 1) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hχ : ContDiff ℝ ∞ fun t => 1 - χ t := contDiff_const.sub χ.contDiff
  have hχ0 (t : ℝ) (ht : |t| < δ / 2) : 1 - χ t = 0 := by
    rw [χ.one_of_mem_closedBall, sub_self]
    exact mem_closedBall_zero_iff.2 ht.le
  have hχ1 (t : ℝ) (ht : δ < |t|) : 1 - χ t = 1 := by
    rw [χ.zero_of_le_dist, sub_zero]
    exact ht.le.trans_eq (dist_zero_right t).symm
  obtain ⟨η, hη, -, -, hA, hr⟩ := (h.isOn_family (Λ := Unit) hχ hχ1).exists_isForm hN (half_pos hδ)
    (half_le_self hδ.le) (fun _ t ht => hχ0 t (abs_lt.2 ht)) one_pos
  refine ⟨_, hχ, _, contDiff_const, η, hη, ⟨δ / 2, half_pos hδ, hχ0⟩, hχ1, hr, fun i =>
    (h.hasGrowth_family hη hχ (fun t => ?_) (fun t ht => ?_) contDiff_const (hA i) (hB i)).mono ?_⟩
  · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg χ.nonneg]
    exact χ.le_one
  · exact hχ1 t (not_le.1 fun h1 => ht (abs_le.1 h1))
  · rw [abs_one, one_mul]

/-- **The matrix is triangular** for regular equations which are constant off a slab, if the slab is
thin: the height falls between different limits with monopoles, and the number of monopoles between
two equal limits is one up to sign. -/
theorem eventually_triangular (hE : finrank ℝ E = 4) {f : ∀ i, (N i).CriticalClass → ℝ}
    (hf : ∀ i, (N i).IsHeight (f i)) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {Q : S.Family Unit} (hQ : h.IsOn Q) {w : ℝ → ℝ}, ContDiff ℝ ∞ w →
      (∀ t, δ < |t| → w t = 1) →
      (∀ v x, Q.term () v x = Q.form () x + ∑ i, (h.neck i).term w v x) →
      (∀ i, (h.neck i).HasGrowth (fun v x => Q.term () v x - (h.neck i).term 1 v x)
        (Icc (-δ) δ) B) →
      (∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) →
      ∀ {r d o₀} (σ : W.SignSystem r d o₀),
        (∀ x y : ∀ i, (N i).CriticalClass,
          σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => y i) ≠ 0 →
            x = y ∨ ∑ i, f i (y i) < ∑ i, f i (x i)) ∧
        ∀ x : ∀ i, (N i).CriticalClass,
          σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => x i) = 1 ∨
            σ.number hQ.isCylindrical univ (fun | .inl i => x i | .inr i => x i) = -1 := by
  choose D hD0 hD using fun i => (N i).exists_fieldInner_le (B + 1)
  have hfin (i : ι) : Finite (N i).CriticalClass := (hN i).finite_criticalClass
  obtain ⟨g, hg, hg0⟩ : ∃ g, (∀ i, (N i).IsFunctionalGap g) ∧ 0 < g := by
    refine Eventually.exists (f := 𝓝[>] 0) (.and (eventually_all.2 fun i => ?_)
      eventually_mem_nhdsWithin)
    obtain ⟨g, hg0, hg⟩ := (hN i).exists_isFunctionalGap
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hg0)] with g' hg' x y z hx hy hz hne
    exact hg'.trans (hg hx hy hz hne)
  have hlim : Tendsto (fun δ : ℝ => (∑ i, D i) * (δ - -δ)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hδf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : (∀ i, (N i).CriticalClass) × (∀ i, (N i).CriticalClass),
      0 < ∑ i, f i (p.2 i) - ∑ i, f i (p.1 i) →
        (∑ i, D i) * (δ - -δ) < ∑ i, f i (p.2 i) - ∑ i, f i (p.1 i) :=
    eventually_all.2 fun p => eventually_imp_distrib_left.2 hlim.eventually_lt_const
  filter_upwards [hlim.eventually_lt_const hg0, hδf, self_mem_nhdsWithin]
    with δ hδg hδf hδ Q hQ w hw hw1 hQw hQB hr r d o₀ σ
  have h1 := contDiff_const (𝕜 := ℝ) (E := ℝ) (n := ∞) (c := (1 : ℝ))
  obtain ⟨R, hR, hRt, -⟩ := h.exists_segment (P := h.family Unit h1) (P' := Q) h1 hw (R := δ)
    (fun _ _ => rfl) hw1 (fun v x => congrArg _ (Finset.sum_congr rfl fun i _ => one_smul ℝ _)) hQw
  exact h.number_of_slab hE hN (neg_lt_self hδ) hD hg hδg hf σ
    (h.isOn_family (R := 1) h1 fun _ _ => rfl).isCylindrical
    ⟨rfl, fun i v x hx => h.family_term h1 () v hx⟩ hQ hr hR hRt hB hQB
    fun x y hxy => hδf (x, y) (sub_pos.2 hxy)

/-- **A triangular matrix.**  A union of cylinders has regular equations, with the weight zero for a
short time, such that the height falls between different limits with monopoles, and the number of
monopoles between two equal limits is one up to sign. -/
theorem exists_triangular (hE : finrank ℝ E = 4) {f : ∀ i, (N i).CriticalClass → ℝ}
    (hf : ∀ i, (N i).IsHeight (f i)) :
    ∃ (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (b : Unit → ℝ) (hb : ContDiff ℝ ∞ b) (η : M → PairSpace)
      (hη : S.IsForm η), (∃ δ > 0, ∀ t, |t| < δ → w t = 0) ∧ (∀ t, 1 < |t| → w t = 1) ∧
      (∀ x, (((h.family Unit hw).addForm hb hη).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x} 0) ∧
      ∀ (hQ : ((h.family Unit hw).addForm hb hη).IsCylindrical W) {r d o₀}
        (σ : W.SignSystem r d o₀),
        (∀ x y : ∀ i, (N i).CriticalClass,
          σ.number hQ univ (fun | .inl i => x i | .inr i => y i) ≠ 0 →
            x = y ∨ ∑ i, f i (y i) < ∑ i, f i (x i)) ∧
        ∀ x : ∀ i, (N i).CriticalClass,
          σ.number hQ univ (fun | .inl i => x i | .inr i => x i) = 1 ∨
            σ.number hQ univ (fun | .inl i => x i | .inr i => x i) = -1 := by
  choose B₀ hB₀ using fun i => (N i).isTame.linear_bound
  set B := ∑ i, |B₀ i| + 1
  have hB (i : ι) : B₀ i + 1 ≤ B := add_le_add_left ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))) 1
  obtain ⟨δ, h1, hδ1, hδ⟩ := ((h.eventually_triangular hN hE hf (B := B) (by positivity)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and
      self_mem_nhdsWithin)).exists
  obtain ⟨w, hw, b, hb, η, hη, hw0, hw1, hr, hQB⟩ := h.exists_isRegularTo hN hB₀ hδ
  exact ⟨w, hw, b, hb, η, hη, hw0, fun t ht => hw1 t (hδ1.trans_lt ht), hr, fun _ _ _ _ σ =>
    h1 ((h.isOn_family hw hw1).addForm hb hη) hw hw1
      (fun v x => congrArg _ (Finset.sum_congr rfl fun i _ => one_smul ℝ _))
      (fun i => (hQB i).mono (hB i)) hr σ⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
