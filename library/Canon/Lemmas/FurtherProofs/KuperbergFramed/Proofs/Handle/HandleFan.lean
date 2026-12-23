/-
The fan of a handlebody with a new handle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckAway
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckWall

/-!
# The fan of a handlebody with a handle

When a handle is attached to a handlebody whose fan runs along the lines of the neck, the pushed fan
is a fan of the new handlebody, with the middle disc of the neck as the new disc.

## Main results

* `RunsInNeck.isDiscSystem_cons`: the discs of the new handlebody.
* `RunsInNeck.isFan`: its fan.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open IsPresentedFraming (fanVelocity IsFan IsFanNear IsNeatAt)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h h' : M → ℝ}
  {φ : OpenPartialHomeomorph M VecThree} {Θ e : VecThree → M} {k : Fin 2 → VecThree → VecThree}
  {x : Fin 2 → VecThree} {r s d : ℝ} {J : VecThree → VecThree} {g : ℕ} {γ : Fin g → Circle → M}
  {G G₀ : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The discs bounded by the circles `γ` in the side `h ≤ 0`, as in
`Kuperberg.IsPresentedFraming.IsFan`. -/
def IsDiscSystem (h : M → ℝ) (γ : Fin g → Circle → M) (Θ : VecThree → M)
    (D : Fin g → closedBall (0 : ℂ) 1 → M) : Prop :=
  (∀ j, Topology.IsEmbedding (D j) ∧ range (D j) ⊆ {p | 0 ≤ -1 * h p} ∧
    (∀ z : closedBall (0 : ℂ) 1, D j z ∈ {p | -1 * h p ≤ 0} ↔ ‖(z : ℂ)‖ = 1) ∧
    (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D j z = γ j u) ∧
    ∀ z, IsNeatAt (𝓡 3) {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} (range (D j)) (D j z)) ∧
  (Pairwise fun j j' => Disjoint (range (D j)) (range (D j'))) ∧
  Θ '' {v | 0 < -1 * v 2} = ({p | 0 ≤ -1 * h p} \ {p | -1 * h p ≤ 0}) \ ⋃ j, range (D j) ∧
  Θ '' {v | v 2 = 0} ⊆ ({p | 0 ≤ -1 * h p} ∩ {p | -1 * h p ≤ 0}) ∪ ⋃ j, range (D j)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The old discs do not meet the neck. -/
theorem RunsInNeck.notMem_of_mem_disc (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    {D : Fin g → closedBall (0 : ℂ) 1 → M} (hD : IsDiscSystem h γ Θ D)
    (hγ : ∀ j z, γ j z ∉ φ.symm '' neckCore s) {j : Fin g} {p : M} (hp : p ∈ range (D j)) :
    p ∉ φ.symm '' neckCore s := by
  rintro ⟨q, hq, rfl⟩
  have hr := hk.pos
  have hqb := neckCore_subset s hq
  have h1 : 0 ≤ -1 * h (φ.symm q) := (hD.1 j).2.1 hp
  have hq0 : neckCut q ≤ 0 := (hφ.apply_nonpos_iff hqb).1 (by linarith)
  obtain ⟨i, w, hw, rfl⟩ := hk.cover q hq hq0
  have hw2 : w 2 ≤ 0 := by rwa [← sign_nonpos_iff, ← hk.sign_eq i, sign_nonpos_iff]
  rcases hw2.lt_or_eq with hw2 | hw2
  · have h2 : φ.symm (k i w) ∈ Θ '' {v | 0 < -1 * v 2} := by
      refine ⟨x i + r • w, ?_, hk.apply_eq i w (mem_ball_zero_iff.1 hw).le hw2.le⟩
      have h3 : (x i + r • w) 2 = r * w 2 := by simp [hk.plane i]
      have h4 := mul_neg_of_pos_of_neg hr hw2
      show 0 < -1 * (x i + r • w) 2
      linarith
    rw [hD.2.2.1] at h2
    exact h2.2 (mem_iUnion.2 ⟨j, hp⟩)
  · have h2 : h (φ.symm (k i w)) = 0 := by
      rw [← sign_eq_zero_iff, hφ.sign_cut _ hqb, hk.sign_eq i, hw2, sign_zero]
    obtain ⟨z, hz⟩ := hp
    have h3 : ‖(z : ℂ)‖ = 1 := ((hD.1 j).2.2.1 z).1 (by
      rw [hz]
      show -1 * h (φ.symm (k i w)) ≤ 0
      rw [h2, mul_zero])
    have h4 := (hD.1 j).2.2.2.1 z ⟨z, mem_sphere_zero_iff_norm.2 h3⟩ rfl
    exact hγ j _ (h4.symm.trans hz ▸ mem_image_of_mem φ.symm hq)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The middle disc is embedded. -/
theorem isEmbedding_neckDisc (hφ : IsNeckChart h h' φ) (hd : d = 1 ∨ d = -1) :
    Topology.IsEmbedding fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z := by
  have hb : ∀ z : closedBall (0 : ℂ) 1,
      (!₂[d * (z : ℂ).im, -(z : ℂ).re, 0] : VecThree) ∈ φ.target := fun z =>
    hφ.subset_target (neckCore_subset 1 (disc_subset_neckCore one_pos
      (range_disc hd ▸ mem_range_self z)))
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 =>
      (!₂[d * (z : ℂ).im, -(z : ℂ).re, 0] : VecThree) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)
    · exact (Complex.continuous_re.comp continuous_subtype_val).neg
    · exact continuous_const
  refine (Continuous.isClosedEmbedding (φ.continuousOn_symm.comp_continuous hc hb)
    fun z z' he => ?_).isEmbedding
  have h1 := φ.symm.injOn (hb z) (hb z') he
  have h2 := congrArg (fun v : VecThree => v 0) h1
  have h3 := congrArg (fun v : VecThree => v 1) h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
  refine Subtype.ext (Complex.ext (by linarith) ?_)
  rcases hd with rfl | rfl <;> linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The discs of the new handlebody.** -/
theorem RunsInNeck.isDiscSystem_cons (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    (hJ : IsNeckSqueeze s J) (hs : 0 < s) {D : Fin g → closedBall (0 : ℂ) 1 → M}
    (hD : IsDiscSystem h γ Θ D) (hγ : ∀ j z, γ j z ∉ φ.symm '' neckCore s)
    (hd : d = 1 ∨ d = -1) :
    IsDiscSystem h' (Fin.cons (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) γ)
      (neckPush φ J ∘ Θ) (Fin.cons (fun z => neckDisc φ d z) D) := by
  have hoff := fun j p (hp : p ∈ range (D j)) => hk.notMem_of_mem_disc hφ hD hγ hp
  have hrange : range (fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z) =
      φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0} := by
    rw [← range_disc hd, ← range_comp]
    rfl
  have hcore : φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0} ⊆ φ.symm '' neckCore s :=
    image_mono (disc_subset_neckCore hs)
  have hunion : ⋃ j, range ((Fin.cons (fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z) D :
      Fin (g + 1) → closedBall (0 : ℂ) 1 → M) j) =
        φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0} ∪ ⋃ j, range (D j) := by
    ext p
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, hrange]
  have hside : ∀ q ∈ neckBox, (0 ≤ -1 * h' (φ.symm q) ↔ neck q ≤ 0) ∧
      (-1 * h' (φ.symm q) ≤ 0 ↔ 0 ≤ neck q) := fun q hq => by
    rw [neg_one_mul, Left.nonneg_neg_iff, Left.neg_nonpos_iff, ← sign_nonpos_iff, ← sign_nonneg_iff,
      hφ.sign_neck q hq, sign_nonpos_iff, sign_nonneg_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hmem : ∀ z : closedBall (0 : ℂ) 1,
      (!₂[d * (z : ℂ).im, -(z : ℂ).re, 0] : VecThree) ∈ {q | neck q ≤ 0 ∧ q 2 = 0} :=
    fun z => range_disc hd ▸ mem_range_self z
  have hbox : ∀ z : closedBall (0 : ℂ) 1,
      (!₂[d * (z : ℂ).im, -(z : ℂ).re, 0] : VecThree) ∈ neckBox :=
    fun z => neckCore_subset s (disc_subset_neckCore hs (hmem z))
  have hneg : ∀ (f : M → ℝ) p, p ∈ {p | 0 ≤ -1 * f p} \ {p | -1 * f p ≤ 0} ↔ f p < 0 :=
    fun f p => by
      rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, neg_one_mul, Left.nonneg_neg_iff,
        Left.neg_nonpos_iff, not_le, and_iff_right_iff_imp]
      exact le_of_lt
  have hnew : Topology.IsEmbedding (fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z) ∧
      range (fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z) ⊆ {p | 0 ≤ -1 * h' p} ∧
      (∀ z : closedBall (0 : ℂ) 1, neckDisc φ d z ∈ {p | -1 * h' p ≤ 0} ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        neckDisc φ d z = φ.symm !₂[d * (u : ℂ).im, -(u : ℂ).re, 0]) ∧
      ∀ z : closedBall (0 : ℂ) 1, IsNeatAt (𝓡 3) {p | 0 ≤ -1 * h' p} {p | -1 * h' p ≤ 0}
        (range fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z) (neckDisc φ d z) := by
    refine ⟨isEmbedding_neckDisc hφ hd, ?_, fun z => ?_, fun z u hz => ?_, fun z => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (hside _ (hbox z)).1.2 (hmem z).1
    · refine (hside _ (hbox z)).2.trans ?_
      rw [neck_disc hd]
      have h1 := mem_closedBall_zero_iff.1 z.2
      have h2 := norm_nonneg (z : ℂ)
      constructor
      · intro h3
        nlinarith
      · intro h3
        rw [h3]
        norm_num
    · rw [neckDisc, hz]
    · rw [hrange]
      exact hφ.isNeatAt_neckDisc (hmem z).1 (hmem z).2
  have hdisj : ∀ j, Disjoint (range fun z : closedBall (0 : ℂ) 1 => neckDisc φ d z)
      (range (D j)) :=
    fun j => disjoint_left.2 fun p hp hp' => hoff j p hp' (hcore (hrange ▸ hp))
  refine ⟨fun j => ?_, fun j j' => ?_, ?_, ?_⟩
  · refine Fin.cases hnew (fun j => ?_) j
    exact ⟨(hD.1 j).1, fun p hp => (mem_sides_iff (hφ.sign_eq hs (hoff j p hp))).1.2
      ((hD.1 j).2.1 hp), fun z => (mem_sides_iff (hφ.sign_eq hs
        (hoff j _ (mem_range_self z)))).2.trans ((hD.1 j).2.2.1 z), (hD.1 j).2.2.2.1, fun z =>
      isNeatAt_of_eventually ((hD.1 j).2.2.2.2 z) ((hφ.eventually_sign_eq hs
        (hoff j _ (mem_range_self z))).mono fun p hp => mem_sides_iff hp.2)⟩
  · refine Fin.cases (Fin.cases (fun hj => absurd rfl hj) (fun j' _ => hdisj j') j')
      (fun j => Fin.cases (fun _ => (hdisj j).symm)
        (fun j' hj => hD.2.1 fun h => hj (congrArg Fin.succ h)) j') j
  · rw [image_comp, hD.2.2.1, hunion]
    ext p
    have h1 : p ∈ neckPush φ J '' {p | h p < 0} ↔
        h' p < 0 ∧ p ∉ φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0} := by
      rw [hφ.image_neckPush hJ hs]
      exact Iff.rfl
    rw [Set.mem_sdiff, hneg, mem_union, not_or, ← and_assoc, ← h1]
    constructor
    · rintro ⟨p, ⟨hp, hpD⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ((hneg h p).1 hp), fun h2 => hpD ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      have h3 := ((hneg h p).1 hp).le
      rwa [hφ.neckPush_eq_self hJ h3 (hφ.apply_notMem hJ hs h3 (hoff j _ hj))] at h2
    · rintro ⟨⟨p, hp, rfl⟩, hpD⟩
      refine mem_image_of_mem _ ⟨(hneg h p).2 hp, fun h2 => hpD ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      rwa [hφ.neckPush_eq_self hJ (le_of_lt hp) (hoff j _ hj)]
  · rintro _ ⟨v, hv, rfl⟩
    rw [hunion]
    have hz : ∀ (f : M → ℝ) p, p ∈ {p | 0 ≤ -1 * f p} ∩ {p | -1 * f p ≤ 0} ↔ f p = 0 :=
      fun f p => by
        rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, neg_one_mul, Left.nonneg_neg_iff,
          Left.neg_nonpos_iff, le_antisymm_iff]
    rcases hD.2.2.2 (mem_image_of_mem Θ hv) with h1 | h1
    · rcases hφ.neckPush_of_eq_zero hJ hs ((hz h _).1 h1) with h2 | h2
      · exact .inl ((hz h' _).2 h2)
      · obtain ⟨q, hq, he⟩ := h2
        exact .inr (.inl ⟨q, ⟨le_of_lt hq.1, hq.2⟩, he⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      have h2 : 0 ≤ -1 * h (Θ v) := (hD.1 j).2.1 hj
      rw [Function.comp_apply, hφ.neckPush_eq_self hJ (by linarith) (hoff j _ hj)]
      exact .inr (.inr h1)

/-- **The pushed fan is a fan of the new handlebody**, when the frame keeps the conditions away from
the neck. -/
theorem RunsInNeck.isFan (hk : RunsInNeck φ Θ k x r s) (hφ : IsNeckChart h h' φ)
    (hJ : IsNeckSqueeze s J) (hs : 0 < s) (hh : Continuous h) (hG : IsFraming o G)
    (hGc : IsChartFrame φ (neckCore s) G)
    (hΘ : IsFan G₀ {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} γ (-1) e Θ)
    (hγ : ∀ j z, γ j z ∉ φ.symm '' neckCore s)
    (he : ∀ v, v 2 ≤ 0 → 2 ≤ ‖v‖ → Θ v ∉ φ.symm '' neckCore s)
    (hvel : ∀ v, v 2 < 0 → Θ v ∉ φ.symm '' neckCore s →
      -1 * fanVelocity G Θ v 0 < ‖fanVelocity G Θ v‖)
    (harr : ∀ x, x 2 = 0 → Θ x ∉ φ.symm '' neckCore s → (∀ j, Θ x ≠ γ j 1) → ArrivesAt G h Θ x)
    (hnear : ∀ j, IsFanNear G {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} (-1) Θ (γ j 1))
    (hd : d = 1 ∨ d = -1) :
    IsFan G {p | 0 ≤ -1 * h' p} {p | -1 * h' p ≤ 0}
      (Fin.cons (fun z : Circle => φ.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]) γ) (-1) e
        (neckPush φ J ∘ Θ) := by
  have hc' := continuousOn_of_isFan hΘ
  have hneg := fun v => neg_of_isFan hΘ (v := v)
  have hn := fun v => nonpos_of_isFan hΘ (v := v)
  obtain ⟨hc, hsm, hinj, hbij, ⟨D, hD⟩, hfar, -, -, -⟩ := hΘ
  have hD' : IsDiscSystem h γ Θ D := hD
  have hle : ∀ {v : VecThree}, 0 ≤ -1 * v 2 ↔ v 2 ≤ 0 := fun {v} => by
    rw [neg_one_mul, Left.nonneg_neg_iff]
  have hlt : ∀ {v : VecThree}, 0 < -1 * v 2 ↔ v 2 < 0 := fun {v} => by
    rw [neg_one_mul, Left.neg_pos_iff]
  have hopen : IsOpen {v : VecThree | 0 < -1 * v 2} := isOpen_lt continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hinj' : InjOn Θ {v | v 2 < 0} := hinj.mono fun v hv => hlt.2 hv
  have hbase : φ.symm !₂[d * ((1 : Circle) : ℂ).im, -((1 : Circle) : ℂ).re, 0] =
      φ.symm !₂[0, -1, 0] := by simp
  refine ⟨(hφ.continuousOn_neckPush hJ hs).comp hc fun v hv => hn v (hle.1 hv), fun v hv => ?_,
    (hφ.injOn_neckPush hJ hs).comp hinj fun v hv => hneg v (hlt.1 hv), fun v hv => ?_,
    ⟨_, hk.isDiscSystem_cons hφ hJ hs hD' hγ hd⟩, fun v hv hv2 => ?_, fun v hv => ?_,
    fun y hy hne => ?_, Fin.cases ?_ fun j => ?_⟩
  · exact (hφ.bijective_mfderiv_neckPush hh hJ hs (hneg v (hlt.1 hv))).1.comp_contMDiffWithinAt v
      (hsm v hv)
  · obtain ⟨h1, h2⟩ := hφ.bijective_mfderiv_neckPush hh hJ hs (hneg v (hlt.1 hv))
    rw [mfderiv_comp v (h1.mdifferentiableAt (by simp))
      (((hsm v hv).contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp))]
    exact h2.comp (hbij v hv)
  · exact (hφ.neckPush_eq_self hJ (hn v (hle.1 hv)) (he v (hle.1 hv) hv2)).trans (hfar v hv hv2)
  · by_cases hvc : Θ v ∈ φ.symm '' neckCore s
    · exact hk.lt_norm_fanVelocity hφ hJ hs hGc hc' hinj' hneg (hlt.1 hv) hvc
    · have h1 : neckPush φ J ∘ Θ =ᶠ[𝓝 v] Θ := by
        filter_upwards [hφ.eventually_comp_eq hJ hc' hn (hlt.1 hv).le hvc, hopen.mem_nhds hv]
          with v' h2 h3 using h2 (hlt.1 h3).le
      rw [fanVelocity_congr h1]
      exact hvel v (hlt.1 hv) hvc
  · by_cases hyc : Θ y ∈ φ.symm '' neckCore s
    · obtain ⟨ν, h1, h2, h3, h4⟩ := hk.exists_arrival hφ hJ hs hG hGc hc' hinj' hneg hy hyc
        (hn y hy.le) (hbase ▸ hne 0)
      refine ⟨ν, h1, h2, fun c hcs hcS => h3 c hcs fun t => ?_, fun h5 => h4 ?_⟩
      · have h5 : 0 ≤ -1 * h' (c t) := (hcS t).1
        have h6 : -1 * h' (c t) ≤ 0 := (hcS t).2
        linarith
      · have h6 : ¬ -1 * h' ((neckPush φ J ∘ Θ) y) ≤ 0 := h5
        linarith
    · have h1 := (hφ.eventually_comp_eq hJ hc' hn hy.le hyc).self_of_nhds hy.le
      exact hφ.arrivesAt_comp hJ hs hc' hn hy hyc (harr y hy hyc fun j h2 =>
        hne j.succ (h1.trans h2))
  · have h1 := hk.isFanNear hφ hJ hs hGc hc' hinj' hneg hn
    rw [← hbase] at h1
    exact h1
  · exact hφ.isFanNear_comp hJ hs hc' hn (hγ j 1) (hnear j)

end FurtherProofs.KuperbergFramed

end
