/-
Sequential compactness of the critical points of a tame perturbation, up to isomorphism.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimitForms
import Canon.Lemmas.GaugeAnalysis.CritFinite.FiniteCriticalClass
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.CritFinite.PerturbationClauses
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPushSubseq

/-!
# Limits of critical points

On a closed manifold, for data with a tame perturbation, a sequence of critical points has a
subsequence whose classes are those of critical connections of one marked bundle that converge to
a critical connection uniformly on the patches.  The limit is critical as the curvature passes to
limits with one derivative and the gradient, being Lipschitz, to uniform limits.

## Main results

* `GaugeAnalysis.exists_connection_limit`: the limit is a connection.
* `GaugeAnalysis.mem_criticalSet_of_tendsto`: it is critical.
* `GaugeAnalysis.exists_criticalLimit`: sequential compactness.
* `GaugeAnalysis.hasCriticalLimits_of_isTamePerturbation`: the same in the form of `HasCriticalLimits`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {Q : BifoldBundle A}

/-- **A limit with all derivatives of connections is a connection.** -/
theorem exists_connection_limit {B : ℕ → FrameOneForm A} (hB : ∀ n, Q.IsConnection (B n))
    (h : ∀ i μ, ∀ x ∈ A.domain i, ∃ G, TendstoNear atTop (fun n y => B n i y μ) G x) :
    ∃ B₀, Q.IsConnection B₀ ∧ ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun n y => B n i y μ) (fun y => B₀ i y μ) x := by
  set B₀ : FrameOneForm A := fun i x μ => limUnder atTop fun n => B n i x μ
  have hout : ∀ i, ∀ x ∉ A.domain i, ∀ μ,
      Tendsto (fun n => B n i x μ) atTop (𝓝 (0 : End3)) := fun i x hx μ => by
    simp only [(hB _).2.1 i x hx, Pi.zero_apply]
    exact tendsto_const_nhds
  have hpt : ∀ i x μ, Tendsto (fun n => B n i x μ) atTop (𝓝 (B₀ i x μ)) := fun i x μ => by
    by_cases hx : x ∈ A.domain i
    · obtain ⟨G, hG⟩ := h i μ x hx
      have hG' := hG.tendsto_apply
      rw [show B₀ i x μ = G x from hG'.limUnder_eq]
      exact hG'
    · rw [show B₀ i x μ = 0 from (hout i x hx μ).limUnder_eq]
      exact hout i x hx μ
  have hnear : ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun n y => B n i y μ) (fun y => B₀ i y μ) x := fun i μ x hx => by
    obtain ⟨G, hG⟩ := h i μ x hx
    obtain ⟨V, hV, hxV, hf, hg, hd⟩ := id hG
    exact hG.congr (hV.mem_nhds hxV) (Eventually.of_forall fun n y _ => rfl) fun y hy =>
      (TendstoNear.tendsto_apply ⟨V, hV, hy, hf, hg, hd⟩).limUnder_eq
  refine ⟨B₀, ⟨fun i μ x hx => ?_, fun i x hx => funext fun μ => (hout i x hx μ).limUnder_eq,
    fun i x μ => ?_, fun i j V ψ hψ r hr hf μ => ?_⟩, hnear⟩
  · obtain ⟨V, hV, hxV, -, hg, -⟩ := hnear i μ x hx
    exact (hg.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  · exact tendsto_nhds_unique ((hpt i x μ).star.congr fun n => (hB n).2.2.1 i x μ)
      (hpt i x μ).neg
  · refine tendsto_nhds_unique
      (((tendsto_finsetSum _ fun ν _ => (hpt j (ψ r) ν).const_smul (jacobian ψ r ν μ)).mul_const
        (Q.transition i j r (ψ r))).congr fun n => (hB n).2.2.2 i j V ψ hψ r hr hf μ)
      (((hpt i r μ).const_mul (Q.transition i j r (ψ r))).sub_const _)

variable [IsManifold I ∞ M] [T2Space M] {U w : Set M} {s : Finset (Patch A)}

omit [IsManifold I ∞ M] [T2Space M] in
/-- The Hodge stars of the curvatures of forms converging with one derivative converge. -/
theorem tendsto_starTwo_curvature (g : BifoldMetric A) {B : ℕ → FrameOneForm A}
    {B₀ : FrameOneForm A} {i : A.Index} {x : Coord 3}
    (h : ∀ μ, TendstoNear atTop (fun n y => B n i y μ) (fun y => B₀ i y μ) x) (μ : Fin 3) :
    Tendsto (fun n => starTwo g (curvature (B n)) i x μ) atTop
      (𝓝 (starTwo g (curvature B₀) i x μ)) := by
  have hv := fun ν => (h ν).tendsto_apply
  have hd : ∀ ν d, Tendsto (fun n => pderiv d (fun y => B n i y ν) x) atTop
      (𝓝 (pderiv d (fun y => B₀ i y ν) x)) := fun ν d =>
    (tendstoNear_fderiv_apply (h ν) (EuclideanSpace.single d (1 : ℝ))).tendsto_apply
  exact (tendsto_finsetSum _ fun d _ => (((hd _ _).sub (hd _ _)).add
    (((hv _).mul (hv _)).sub ((hv _).mul (hv _)))).const_smul (g.gram i x μ d)).const_smul _

omit [T2Space M] in
/-- **The limit of critical connections is critical** for a tame perturbation, if the connections
converge with all derivatives in the charts and uniformly on the patches, whose halves cover. -/
theorem mem_criticalSet_of_tendsto {g : BifoldMetric A} {π : Perturbation A U w}
    (h : IsTamePerturbation g π (s : Set (Patch A)))
    (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    {L : SpinLift Q (U \ (∅ ∪ w))} {B : ℕ → FrameOneForm A} {B₀ : FrameOneForm A}
    (hB : ∀ n, B n ∈ criticalForms g π L) (hB₀ : Q.IsConnection B₀)
    (hnear : ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun n y => B n i y μ) (fun y => B₀ i y μ) x)
    (hunif : ∀ a ∈ s, ∀ μ,
      TendstoUniformlyOn (fun n => a.pullForm (B n) μ) (a.pullForm B₀ μ) atTop (cube 3 1)) :
    B₀ ∈ criticalForms g π L := by
  refine ⟨hB₀, fun i x hx => funext fun μ => ?_⟩
  -- a subsequence along which the forms on the patches converge at the rate `1 / (t + 1)`
  obtain ⟨σ, hσ, hrate⟩ := extraction_forall_of_eventually
    (P := fun t n => ∀ a ∈ s, ∀ ν, ∀ y ∈ cube 3 1,
      dist (a.pullForm B₀ ν y) (a.pullForm (B n) ν y) < 1 / ((t : ℝ) + 1)) fun t =>
    (Finset.eventually_all s).2 fun a ha => eventually_all.2 fun ν =>
      Metric.tendstoUniformlyOn_iff.1 (hunif a ha ν) _ (by positivity)
  set c : ℕ → ℝ := fun t => (t : ℝ) + 1
  have hsm : ∀ {b : FrameOneForm A}, Q.IsConnection b → ∀ a : Patch A, ∀ ν,
      ContDiffOn ℝ ∞ (a.pullForm b ν) (cube 3 1) := fun hb a ν =>
    (a.contDiffOn_pullForm hb ν).mono (a.cube_subset le_rfl)
  have hlip := h.lipschitz (fun _ => Q) (fun _ => L) (fun _ => B₀) (fun t => B (σ t)) c
    (fun _ => hB₀) (fun t => (hB (σ t)).1) fun a ha ν r hr =>
      IsBoundedFamily.of_norm_le (isOpen_cube r)
        (fun t => ((((hsm (hB (σ t)).1 a ν).sub (hsm hB₀ a ν)).const_smul (c t)).mono
          (cube_mono hr.le))) (C := 1) fun t y hy => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < c t),
            ← dist_eq_norm, dist_comm]
          have := hrate t a ha ν y (cube_mono hr.le hy)
          calc c t * dist (a.pullForm B₀ ν y) (a.pullForm (B (σ t)) ν y)
              ≤ c t * (1 / ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left this.le (by positivity)
            _ = 1 := by simp only [c]; field_simp
  obtain ⟨a, ha, hp⟩ := hcov (A.chart i x)
  have hp' : A.chart i x ∈ a.point '' a.source := image_mono (a.cube_subset (by norm_num)) hp
  have hz : a.chartInv i x ∈ cube 3 (1 / 2) := a.pointInv_mem (by norm_num) hp
  set z := a.chartInv i x
  set ν₀ := π.gradient g L B₀
  have hν₀ : Q.IsOneForm ν₀ := (h.isGradient Q L B₀ hB₀).1
  have hν : ∀ n, Q.IsOneForm (π.gradient g L (B n)) := fun n => (h.isGradient Q L _ (hB n).1).1
  have hcomp : ∀ d, Tendsto (fun t => π.gradient g L (B (σ t)) a.index (a.toFun z) d) atTop
      (𝓝 (ν₀ a.index (a.toFun z) d)) := by
    intro d
    obtain ⟨C, -, hC⟩ := (hlip a ha d (1 / 2) (by norm_num)).exists_norm_le
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun t : ℕ => C * (1 / ((t : ℝ) + 1))) (fun t => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C))
    have := hC t z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < c t)] at this
    rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact this
  have hpull : ∀ d, Tendsto (fun t => a.pullForm (π.gradient g L (B (σ t))) d z) atTop
      (𝓝 (a.pullForm ν₀ d z)) := fun d => by
    simp only [Patch.pullForm, formPotential_apply]
    exact tendsto_finsetSum _ fun e _ => (hcomp e).const_smul _
  have hgrad : Tendsto (fun t => π.gradient g L (B (σ t)) i x μ) atTop (𝓝 (ν₀ i x μ)) := by
    have key : ∀ t, π.gradient g L (B (σ t)) i x μ - ν₀ i x μ = star (a.chartChange i Q x) *
        (∑ e, fderiv ℝ (a.chartInv i) x (EuclideanSpace.single μ 1) e •
          (a.pullForm (π.gradient g L (B (σ t))) e z - a.pullForm ν₀ e z)) *
            a.chartChange i Q x := fun t => by
      have h := a.sub_apply_eq_pullForm (isConnection_add hB₀ hν₀)
        (isConnection_add hB₀ (hν (σ t))) hx hp' μ
      simpa only [Pi.add_apply, Patch.pullForm_add, add_sub_add_left_eq_sub] using h
    refine tendsto_sub_nhds_zero_iff.1 (((((tendsto_finsetSum Finset.univ fun e _ =>
      ((hpull e).sub_const (a.pullForm ν₀ e z)).const_smul
        (fderiv ℝ (a.chartInv i) x (EuclideanSpace.single μ 1) e)).const_mul
          (star (a.chartChange i Q x))).mul_const (a.chartChange i Q x)).congr
            fun t => (key t).symm).trans ?_)
    simp
  exact tendsto_nhds_unique
    (((tendsto_starTwo_curvature g (fun d => hnear i d x hx) μ).comp
      hσ.tendsto_atTop).add hgrad)
    (tendsto_const_nhds.congr fun t => (congrFun ((hB (σ t)).2 i x hx) μ).symm)

end GaugeAnalysis

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {U w : Set M}

/-- **Sequential compactness of the critical set up to isomorphism.**  For data with a tame
perturbation on patches that cover, and markings of each bundle in finitely many classes, a
sequence of critical points has a subsequence whose classes are those of critical connections of
one marked bundle which converge uniformly on the patches to a critical connection of it. -/
theorem exists_criticalLimit (a : FloerData I (∅ : Set M) U w) {s : Finset (Patch a.atlas)}
    (hcov : ∀ p : M, ∃ b ∈ s, p ∈ b.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas)))
    (hfin : ∀ Q : BifoldBundle a.atlas, ∃ t : Set (SpinLift Q (U \ (∅ ∪ w))), t.Finite ∧
      (∀ L ∈ t, L.IsMarking U w) ∧ ∀ L : SpinLift Q (U \ (∅ ∪ w)), L.IsMarking U w →
        ∃ L₀ ∈ t, L.IsCompatible L₀ (U \ (∅ ∪ w)) fun _ _ => 1)
    (c : ℕ → a.CriticalPoint) :
    ∃ (φ : ℕ → ℕ) (Q : BifoldBundle a.atlas) (L₀ : SpinLift Q (U \ (∅ ∪ w)))
      (hL₀ : L₀.IsMarking U w) (B₀ : FrameOneForm a.atlas) (B : ℕ → FrameOneForm a.atlas)
      (hB : ∀ n, B n ∈ criticalForms a.metric a.perturbation L₀),
      StrictMono φ ∧ B₀ ∈ criticalForms a.metric a.perturbation L₀ ∧
      (∀ n, (Quot.mk _ ⟨⟨Q, B n, (hB n).1, L₀, hL₀⟩, hB n⟩ : a.CriticalClass) =
        Quot.mk _ (c (φ n))) ∧
      ∀ b ∈ s, ∀ μ, ∀ r < 1, TendstoUniformlyOn (fun n => b.pullForm (B n) μ) (b.pullForm B₀ μ)
        atTop (cube 3 r) := by
  classical
  -- gauges, bounds and convergent subsequences
  choose u hu using fun n (b : Patch a.atlas) => b.exists_isGauge (c n).1.isConnection
  have hcritc : ∀ n, (c n).1.form ∈ criticalForms a.metric a.perturbation (c n).1.spin :=
    fun n => (c n).2
  have hbd : ∀ k, ∀ b ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k
      (fun n => b.gaugedForm (c n).1.form (u n b) μ) (cube 3 r) := fun k b hb μ r hr =>
    (h.isBoundedFamily_critical (fun n => (c n).1.spin) hcritc (fun n b _ => hu n b)
      k b hb r hr μ).1
  obtain ⟨φ, gch, hφ, hgch⟩ := exists_subseq_tendstoNear_frameChange
    (P := fun n => (c n).1.bundle) (fun n => (c n).1.isConnection) (fun n b _ => hu n b) hbd
  obtain ⟨ψ, α, hψ, hα⟩ := exists_subseq_tendstoNear_finite (σ := s × Fin 3)
    (U := fun _ => cube 3 1) (fun _ => isOpen_cube 1)
    (fun e n => e.1.1.gaugedForm (c (φ n)).1.form (u (φ n) e.1.1) e.2) fun e x hx k => by
      obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube hx
      exact ⟨cube 3 r, (isOpen_cube r).mem_nhds hxr, (hbd k e.1 e.1.2 e.2 r hr).comp_index φ⟩
  set φ₁ := φ ∘ ψ
  have hch : ∀ b ∈ s, ∀ d ∈ s, ∀ x ∈ (b.overlap d 1 le_rfl).set,
      TendstoNear atTop (fun n => b.frameChange d (c (φ₁ n)).1.bundle (u (φ₁ n))) (gch b d) x :=
    fun b hb d hd x hx =>
      (hgch b hb d hd x hx).comp_tendsto hψ.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  obtain ⟨ρ, hρ⟩ := exists_patchPartition s hcov
  have hframe : ∀ n, IsFrameField s (u n) := fun n b _ => ⟨(hu n b).1, (hu n b).2.1⟩
  -- a bundle to which all late ones are close
  have hclose := eventually_frameChange_close (l := atTop ×ˢ atTop)
    (P := fun ij : ℕ × ℕ => (c (φ₁ ij.1)).1.bundle) (Q := fun ij => (c (φ₁ ij.2)).1.bundle)
    (u := fun ij => u (φ₁ ij.1)) (w := fun ij => u (φ₁ ij.2))
    (show (7 / 8 : ℝ) < 1 by norm_num)
    (fun b hb d hd x hx => ⟨gch b d,
      (hch b hb d hd x hx).comp_tendsto tendsto_fst (Eventually.of_forall fun _ => rfl),
      (hch b hb d hd x hx).comp_tendsto tendsto_snd (Eventually.of_forall fun _ => rfl)⟩)
    (half_pos retractionRadius_pos)
  rw [prod_atTop_atTop_eq, eventually_atTop] at hclose
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := hclose
  set N := max N₁ N₂
  set Q := (c (φ₁ N)).1.bundle
  set v₁ := u (φ₁ N)
  have hcl : ∀ n, ∀ b ∈ s, ∀ d ∈ s, ∀ x ∈ (b.overlap d (7 / 8) (by norm_num)).set,
      ‖b.frameChange d (c (φ₁ (N + n))).1.bundle (u (φ₁ (N + n))) x - b.frameChange d Q v₁ x‖ ≤
        retractionRadius / 2 := fun n =>
    hN (N + n, N) ⟨(le_max_left _ _).trans (Nat.le_add_right N n), le_max_right _ _⟩
  choose τ hτ hτv using fun n => exists_isBundleIso_intertwiner hρ (hframe (φ₁ (N + n)))
    (hframe (φ₁ N)) (half_lt_self retractionRadius_pos) (hcl n)
  obtain ⟨θ, L₀, hθ, hL₀, hcomp⟩ := exists_subseq_marking (hfin Q)
    (fun n => (c (φ₁ (N + n))).1.spin) (fun n => (c (φ₁ (N + n))).1.isMarking) τ hτ
  set φ₂ : ℕ → ℕ := fun n => N + θ n
  have hφ₂ : StrictMono φ₂ := hθ.const_add N
  set B : ℕ → FrameOneForm a.atlas := fun n =>
    Marking.carriedForm (τ (θ n)) (c (φ₁ (φ₂ n))).1.form
  choose hB c' hc' hclass using fun n =>
    exists_criticalPoint_of_iso a (c (φ₁ (φ₂ n))) (hτ (θ n)) hL₀ (hcomp n)
  -- the limit
  have hpatch : ∀ b ∈ s, ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => b.pullForm (B n) μ) (G μ) x := by
    intro b hb
    obtain ⟨v₀, hv₀⟩ := b.exists_tendstoNear_intertwiner hρ hb (hframe (φ₁ N))
      (half_lt_self retractionRadius_pos) (P := fun n => (c (φ₁ (φ₂ n))).1.bundle)
      (u := fun n => u (φ₁ (φ₂ n))) (g := gch b) (fun n => hcl (θ n) b hb)
      fun d hd y hy => (hch b hb d hd y (b.overlap_mono d (by norm_num) le_rfl hy)).comp_tendsto
        hφ₂.tendsto_atTop (Eventually.of_forall fun _ => rfl)
    exact b.exists_tendstoNear_pullForm (fun n => hτ (θ n))
      (fun n => Marking.carries_carriedForm (hτ (θ n))) (fun n => (hu _ b).1)
      (fun n => (hu _ b).2.1) (hu (φ₁ N) b).1 (hu (φ₁ N) b).2.1
      (fun n y hy => hτv (θ n) b hb y hy) hv₀
      (α := fun μ => α (⟨b, hb⟩, μ)) fun μ x hx =>
        (hα (⟨b, hb⟩, μ) x (cube_mono (by norm_num) hx)).comp_tendsto hφ₂.tendsto_atTop
          (Eventually.of_forall fun _ => rfl)
  obtain ⟨B₀, hB₀, hnear⟩ := exists_connection_limit (fun n => (hB n).1)
    fun i μ x hx => exists_tendstoNear_component hcov (fun n => (hB n).1) hpatch i μ hx
  have hunif : ∀ b ∈ s, ∀ μ,
      TendstoUniformlyOn (fun n => b.pullForm (B n) μ) (b.pullForm B₀ μ) atTop (cube 3 1) :=
    fun b _ => b.tendstoUniformlyOn_pullForm fun ν y hy => hnear b.index ν y hy
  refine ⟨φ₁ ∘ φ₂, Q, L₀, hL₀, B₀, B, hB, (hφ.comp hψ).comp hφ₂,
    mem_criticalSet_of_tendsto h hcov hB hB₀ hnear hunif, fun n => ?_,
    fun b hb μ r hr => (hunif b hb μ).mono (cube_mono hr.le)⟩
  rw [show (⟨⟨Q, B n, (hB n).1, L₀, hL₀⟩, hB n⟩ : a.CriticalPoint) = c' n from
    Subtype.ext (hc' n).symm]
  exact hclass n

/-- A tame perturbation gives limits of critical points. -/
theorem hasCriticalLimits_of_isTamePerturbation (a : FloerData I (∅ : Set M) U w)
    {s : Finset (Patch a.atlas)} (hcov : ∀ p : M, ∃ b ∈ s, p ∈ b.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation a.metric a.perturbation (s : Set (Patch a.atlas)))
    (hfin : ∀ Q : BifoldBundle a.atlas, ∃ t : Set (SpinLift Q (U \ (∅ ∪ w))), t.Finite ∧
      (∀ L ∈ t, L.IsMarking U w) ∧ ∀ L : SpinLift Q (U \ (∅ ∪ w)), L.IsMarking U w →
        ∃ L₀ ∈ t, L.IsCompatible L₀ (U \ (∅ ∪ w)) fun _ _ => 1) :
    HasCriticalLimits a (s : Set (Patch a.atlas)) :=
  exists_criticalLimit a hcov h hfin

end GaugeAnalysis
