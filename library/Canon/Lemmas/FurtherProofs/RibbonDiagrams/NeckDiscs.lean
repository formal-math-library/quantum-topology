/-
Discs in one side of a splitting, pushed off the centres of the balls of a neck.
-/
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Neck
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# Discs off a neck

Let a function on a three-manifold be a positive multiple of the first coordinate in two balls.  A
disc on which the function has one sign, with boundary off the balls, is pushed off the centres of
the balls without leaving that side of the function: in each ball of half the radius a point moves
parallel to the first axis to the hemisphere.  So the disc comes from a disc in the manifold with a
neck in place of the two centres.

## Main results

* `FurtherProofs.RibbonDiagrams.IsNeck.exists_disc`: discs off a neck.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RibbonDiagrams

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Ball

variable {M : Type*} [TopologicalSpace M]

/-- A smooth map with bijective differential from Euclidean space carries the neighbourhoods of a
point to those of its value. -/
private theorem map_nhds_eq [ChartedSpace E3 M] {b : E3 → M} {y : E3}
    (hb : ContMDiffAt (𝓡 3) (𝓡 3) ∞ b y) (hd : Bijective (mfderiv (𝓡 3) (𝓡 3) b y)) :
    map b (𝓝 y) = 𝓝 (b y) := by
  have hm := (hb.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hs := ((contMDiffAt_iff_target.1 hb).2.contDiffAt).hasStrictFDerivAt (by simp)
  have he : fderiv ℝ (extChartAt (𝓡 3) (b y) ∘ b) y = mfderiv (𝓡 3) (𝓡 3) b y := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_id, modelWithCornersSelf_coe, range_id, id_eq] at hm
    exact HasFDerivAt.fderiv (hasFDerivWithinAt_univ.1 hm)
  have hmap := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (he ▸ hd.2))
  have hsymm := (chartAt E3 (b y)).symm.map_nhds_eq (mem_chart_target E3 (b y))
  rw [OpenPartialHomeomorph.left_inv _ (mem_chart_source E3 (b y))] at hsymm
  rw [← hsymm]
  have : map (chartAt E3 (b y) ∘ b) (𝓝 y) = 𝓝 (chartAt E3 (b y) (b y)) := by simpa using hmap
  rw [← this, map_map]
  refine map_congr ?_
  filter_upwards [hb.continuousAt.preimage_mem_nhds (chart_source_mem_nhds E3 (b y))] with z hz
  exact ((chartAt E3 (b y)).left_inv hz).symm

/-- The point of the ball of radius `1 / 2`, moved parallel to the first axis to the sphere. -/
private noncomputable def push (ε : ℝ) (y : E3) : E3 :=
  y + (ε * √(1 / 4 - (y 1 ^ 2 + y 2 ^ 2)) - y 0) • EuclideanSpace.single 0 1

private theorem continuous_push (ε : ℝ) : Continuous (push ε) := by
  unfold push
  fun_prop

private theorem push_zero (ε : ℝ) (y : E3) :
    push ε y 0 = ε * √(1 / 4 - (y 1 ^ 2 + y 2 ^ 2)) := by
  simp [push]

private theorem norm_push {ε : ℝ} (hε : ε ^ 2 = 1) {y : E3} (hy : ‖y‖ ≤ 1 / 2) :
    ‖push ε y‖ = 1 / 2 := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at h
  have h' : 0 ≤ 1 / 4 - (y 1 ^ 2 + y 2 ^ 2) := by nlinarith [sq_nonneg (y 0), norm_nonneg y]
  have : ‖push ε y‖ ^ 2 = (1 / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, push_zero, mul_pow, hε,
      Real.sq_sqrt h']
    simp [push]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 this

private theorem push_eq_self {ε : ℝ} (hε : ε ^ 2 = 1) {y : E3} (hy : ‖y‖ = 1 / 2)
    (h0 : 0 ≤ ε * y 0) : push ε y = y := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three, hy] at h
  have : 1 / 4 - (y 1 ^ 2 + y 2 ^ 2) = (ε * y 0) ^ 2 := by
    rw [mul_pow, hε]
    linarith
  rw [push, this, Real.sqrt_sq h0, ← mul_assoc, ← sq, hε]
  simp

variable [T2Space M]

/-- The side of a function in which it has one sign is pushed off the centre of a ball in which the
function is a positive multiple of the first coordinate. -/
private theorem exists_push {b : E3 → M} (hb : ∀ y ∈ ball (0 : E3) 1, map b (𝓝 y) = 𝓝 (b y))
    (hinj : InjOn b (ball 0 1)) {k : M → ℝ} (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ y ∈ ball (0 : E3) 1, k (b y) = δ * y 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ P : M → M, ContinuousOn P {x | σ * k x ≤ 0} ∧
      (∀ x, σ * k x ≤ 0 → σ * k (P x) ≤ 0 ∧ P x ≠ b 0) ∧ (∀ x ∉ b '' ball 0 1, P x = x) ∧
        ∀ x, P x = x ∨ P x ∈ b '' ball 0 1 := by
  set g : M → E3 := invFunOn b (ball 0 1)
  have hg : ∀ y ∈ ball (0 : E3) 1, g (b y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  have hopen : IsOpen (b '' ball 0 (1 / 2)) := isOpen_iff_mem_nhds.2 fun _ ⟨y, hy, e⟩ =>
    e ▸ hb y (ball_subset_ball (by norm_num) hy) ▸ image_mem_map (isOpen_ball.mem_nhds hy)
  have hsub : closedBall (0 : E3) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hcont : ∀ y ∈ ball (0 : E3) 1, ContinuousAt b y := fun y hy => (hb y hy).le
  have hclosed : IsClosed (b '' closedBall 0 (1 / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      fun y hy => (hcont y (hsub hy)).continuousWithinAt).isClosed
  have hgcont : ∀ y ∈ ball (0 : E3) 1, ContinuousAt g (b y) := fun y hy => by
    rw [ContinuousAt, hg y hy, ← hb y hy, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (hg z hz).symm
  obtain ⟨ε, hε, hεσ⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ σ * ε < 0 := by
    rcases hσ.lt_or_gt with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hpush : ∀ y ∈ closedBall (0 : E3) (1 / 2), ‖push ε y‖ = 1 / 2 := fun y hy =>
    norm_push hε (mem_closedBall_zero_iff.1 hy)
  have hpush' : ∀ y ∈ closedBall (0 : E3) (1 / 2), push ε y ∈ ball (0 : E3) 1 := fun y hy => by
    rw [mem_ball_zero_iff, hpush y hy]
    norm_num
  classical
  have hin : ∀ y ∈ closedBall (0 : E3) (1 / 2),
      (b '' closedBall 0 (1 / 2)).piecewise (b ∘ push ε ∘ g) id (b y) = b (push ε y) :=
    fun y hy => by
      rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem b hy), comp_apply, comp_apply, hg y (hsub hy)]
  refine ⟨(b '' closedBall 0 (1 / 2)).piecewise (b ∘ push ε ∘ g) id, ?_, fun x hx => ?_,
    fun x hx => piecewise_eq_of_notMem _ _ _ fun h => hx (image_mono hsub h), fun x => ?_⟩
  · have hC : IsClosed {x | σ * k x ≤ 0} := isClosed_le (by fun_prop) continuous_const
    have hunion : {x | σ * k x ≤ 0} = {x | σ * k x ≤ 0} ∩ b '' closedBall 0 (1 / 2) ∪
        {x | σ * k x ≤ 0} ∩ (b '' ball 0 (1 / 2))ᶜ := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      intro x _
      by_cases hx : x ∈ b '' ball 0 (1 / 2)
      · exact Or.inl (image_mono ball_subset_closedBall hx)
      · exact Or.inr hx
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hC.inter hclosed) (hC.inter hopen.isClosed_compl)
    · rintro _ ⟨-, y, hy, rfl⟩
      refine ContinuousWithinAt.congr (f := b ∘ push ε ∘ g) (ContinuousAt.continuousWithinAt ?_)
        (fun x hx => piecewise_eq_of_mem _ _ _ hx.2)
        (piecewise_eq_of_mem _ _ _ (mem_image_of_mem b hy))
      refine ContinuousAt.comp (g := b) (f := push ε ∘ g) ?_
        ((continuous_push ε).continuousAt.comp (hgcont y (hsub hy)))
      rw [comp_apply, hg y (hsub hy)]
      exact hcont _ (hpush' y hy)
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases h : x ∈ b '' closedBall 0 (1 / 2)
      · obtain ⟨y, hy, rfl⟩ := h
        have hy' : ‖y‖ = 1 / 2 := by
          refine le_antisymm (mem_closedBall_zero_iff.1 hy) (not_lt.1 fun h => hx.2 ?_)
          exact mem_image_of_mem b (mem_ball_zero_iff.2 h)
        have h0 : σ * (δ * y 0) ≤ 0 := hball y (hsub hy) ▸ hx.1
        rw [hin y hy, push_eq_self hε hy' (not_lt.1 fun h' => ?_), id]
        have := mul_pos (mul_pos_of_neg_of_neg hεσ h') hδ
        rw [show σ * ε * (ε * y 0) * δ = ε ^ 2 * (σ * (δ * y 0)) by ring, hε] at this
        linarith
      · exact piecewise_eq_of_notMem _ _ _ h
  · by_cases h : x ∈ b '' closedBall 0 (1 / 2)
    · obtain ⟨y, hy, rfl⟩ := h
      rw [hin y hy, hball _ (hpush' y hy), push_zero]
      refine ⟨?_, fun e => ?_⟩
      · rw [show σ * (δ * (ε * √(1 / 4 - (y 1 ^ 2 + y 2 ^ 2)))) =
          σ * ε * (δ * √(1 / 4 - (y 1 ^ 2 + y 2 ^ 2))) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg hεσ.le (by positivity)
      · have := hpush y hy
        rw [hinj (hpush' y hy) (mem_ball_self one_pos) e, norm_zero] at this
        norm_num at this
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact ⟨hx, fun (e : x = b 0) => h (e ▸ mem_image_of_mem b (by simp))⟩
  · by_cases h : x ∈ b '' closedBall 0 (1 / 2)
    · obtain ⟨y, hy, rfl⟩ := h
      exact Or.inr (hin y hy ▸ mem_image_of_mem b (hpush' y hy))
    · exact Or.inl (piecewise_eq_of_notMem _ _ _ h)

end Ball

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- The points of a manifold off the centres of the balls of a neck depend continuously on their
images. -/
private theorem IsNeck.exists_inverse (h : IsNeck i G b) :
    ∃ j : M → N, ContinuousOn j (range fun c => b c 0)ᶜ ∧
      ∀ x ∉ range fun c => b c 0, j x ∉ G '' ({0} ×ˢ univ) ∧ i (j x) = x := by
  have hcb : ∀ c, ContinuousAt (b c) 0 := fun c =>
    (h.contMDiffOn_ball c).continuousOn.continuousAt (ball_mem_nhds _ one_pos)
  have hnot : ∀ v, ¬ ContinuousAt i (G (0, v)) := fun v hv => by
    have hG : ContinuousAt G (0, v) := h.contMDiffOn_neck.continuousOn.continuousAt
      (prod_mem_nhds (Ioo_mem_nhds (by norm_num) one_pos) univ_mem)
    have hlim : ∀ ε : ℝ, Tendsto (fun s : ℝ => i (G (ε * s, v))) (𝓝[>] 0) (𝓝 (i (G (0, v)))) :=
      fun ε => by
        refine (hv.comp hG).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
        exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hsmul : ∀ c, Tendsto (fun s : ℝ => b c (s • (v : E3))) (𝓝[>] 0) (𝓝 (b c 0)) := fun c =>
      (hcb c).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    have hIoo : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    have h1 := tendsto_nhds_unique ((hlim 1).congr' (hIoo.mono fun s hs => by
      rw [one_mul, (h.apply_neck s hs v).1])) (hsmul true)
    have h2 := tendsto_nhds_unique ((hlim (-1)).congr' (hIoo.mono fun s hs => by
      rw [neg_one_mul, (h.apply_neck s hs v).2])) (hsmul false)
    exact h.disjoint_ball.notMem_of_mem_left (mem_image_of_mem _ (mem_ball_self one_pos))
      (h1.symm.trans h2 ▸ mem_image_of_mem _ (mem_ball_self one_pos))
  have hmem : ∀ x ∉ G '' ({0} ×ˢ univ), (G '' ({0} ×ˢ univ))ᶜ ∈ 𝓝 x := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := h.isLocalDiffeomorphOn ⟨x, hx⟩
    refine mem_of_superset (Φ.open_source.mem_nhds hxΦ) ?_
    rintro _ hz ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩
    refine hnot v (ContinuousAt.congr ?_ (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz)).symm)
    exact Φ.toOpenPartialHomeomorph.continuousAt hz
  have : Nonempty N := ⟨G (0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have hj : ∀ x ∉ range fun c => b c 0, x ∈ i '' (G '' ({0} ×ˢ univ))ᶜ := fun x hx =>
    h.image_compl ▸ hx
  refine ⟨invFunOn i (G '' ({0} ×ˢ univ))ᶜ, fun x hx => ContinuousAt.continuousWithinAt ?_,
    fun x hx => ⟨invFunOn_mem (hj x hx), invFunOn_eq (hj x hx)⟩⟩
  obtain ⟨y, hy, rfl⟩ := hj x hx
  have hinv := h.injOn_compl.leftInvOn_invFunOn
  rw [ContinuousAt, hinv hy, ← h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq hy,
    tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [hmem y hy] with z hz using (hinv hz).symm

/-- **Discs off a neck.**  A disc in one side of a function which in the two balls is a positive
multiple of the first coordinate, with boundary off the balls, is pushed off the centres of the
balls inside that side, so it comes from a disc in the manifold with the neck. -/
theorem IsNeck.exists_disc (h : IsNeck i G b) {k : M → ℝ} (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, k (b j y) = δ * y 0) {σ : ℝ}
    (hσ : σ ≠ 0) (F : C(closedBall (0 : ℂ) 1, M)) (hF : ∀ ζ, σ * k (F ζ) ≤ 0)
    (hoff : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → ∀ j, F ζ ∉ b j '' ball 0 1) :
    ∃ F' : C(closedBall (0 : ℂ) 1, N),
      (∀ ζ, F' ζ ∉ G '' ({0} ×ˢ univ) ∧ σ * k (i (F' ζ)) ≤ 0) ∧
        ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → i (F' ζ) = F ζ := by
  have hb : ∀ c, ∀ y ∈ ball (0 : E3) 1, map (b c) (𝓝 y) = 𝓝 (b c y) := fun c y hy =>
    map_nhds_eq ((h.contMDiffOn_ball c).contMDiffAt (isOpen_ball.mem_nhds hy))
      (h.bijective_mfderiv_ball c y hy)
  choose P hPc hP hPoff hPid using fun c =>
    exists_push (hb c) (h.injOn_ball c) hk hδ (hball c) hσ
  obtain ⟨j, hjc, hj⟩ := h.exists_inverse
  have hne : ∀ x, σ * k x ≤ 0 → P true (P false x) ∉ range fun c => b c 0 := by
    rintro x hx ⟨c, hc⟩
    have h1 := hP false x hx
    cases c
    · rcases hPid true (P false x) with e | e
      · exact h1.2 (e ▸ hc.symm)
      · exact h.disjoint_ball.notMem_of_mem_left e (hc ▸ mem_image_of_mem _ (by simp))
    · exact (hP true _ h1.1).2 hc.symm
  refine ⟨⟨fun ζ => j (P true (P false (F ζ))), ?_⟩, fun ζ => ?_, fun ζ hζ => ?_⟩
  · exact hjc.comp_continuous ((hPc true).comp_continuous
      ((hPc false).comp_continuous F.continuous hF) fun ζ => (hP false _ (hF ζ)).1)
        fun ζ => hne _ (hF ζ)
  · have h1 := hj _ (hne _ (hF ζ))
    exact ⟨h1.1, h1.2.symm ▸ (hP true _ (hP false _ (hF ζ)).1).1⟩
  · refine (hj _ (hne _ (hF ζ))).2.trans ?_
    rw [hPoff false _ (hoff ζ hζ false), hPoff true _ (hoff ζ hζ true)]

end FurtherProofs.RibbonDiagrams
