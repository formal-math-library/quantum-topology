/-
Spaces of parameters with faces at infinity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Ray

/-!
# Faces at infinity

The last coordinate of a space of parameters, up to a function of the other ones, is the distance to
a face at infinity.  For several faces, in different directions, there is a smooth function which
is this distance near compact parts of the faces, far out, and whose sublevels are compact.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_levelFunction`
-/

open scoped ContDiff Topology
open Set Filter Metric
open FurtherProofs.SingularCube (faceTime faceMap faceMap_faceTime contDiff_faceMap
  contDiff_faceTime)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

private theorem faceMap_eq_add {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (e : (Λ' × ℝ) ≃L[ℝ] Λ) {g : Λ' → ℝ} (t : ℝ)
    (l : Λ') : faceMap e g t l = faceMap e g 0 l + t • e (0, 1) := by
  rw [faceMap, faceMap, ← map_smul, ← map_add]
  simp [add_comm]

/-- The points of a ray are far from another ray. -/
private theorem exists_forall_mul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v v' : V}
    (h : ¬SameRay ℝ v v') :
    ∃ δ > 0, ∀ s a : ℝ, 0 ≤ s → 0 ≤ a → δ * s ≤ ‖s • v' - a • v‖ := by
  have hv : v ≠ 0 := fun hv => h (hv ▸ .zero_left _)
  have h1 : IsClosed ((fun a : ℝ => a • v) '' Ici 0) :=
    (isClosedEmbedding_smul_left hv).isClosedMap _ isClosed_Ici
  have h2 : v' ∉ (fun a : ℝ => a • v) '' Ici 0 := by
    rintro ⟨a, ha, rfl⟩
    exact h (SameRay.sameRay_nonneg_smul_right v ha)
  obtain ⟨δ, hδ, h3⟩ := isOpen_iff.1 h1.isOpen_compl v' h2
  refine ⟨δ, hδ, fun s a hs ha => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [mul_zero]
    exact norm_nonneg _
  have h4 : δ ≤ ‖v' - (a / s) • v‖ := by
    by_contra! h4
    exact h3 (mem_ball_iff_norm'.2 h4) ⟨a / s, div_nonneg ha hs.le, rfl⟩
  have h5 : s • v' - a • v = s • (v' - (a / s) • v) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hs.ne']
  rw [h5, norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
  gcongr

/-- Over compact parts two faces do not meet far out. -/
private theorem exists_forall_faceTime_lt {Λ Λ₁ Λ₂ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
    {e₁ : (Λ₁ × ℝ) ≃L[ℝ] Λ} {e₂ : (Λ₂ × ℝ) ≃L[ℝ] Λ} (h : ¬SameRay ℝ (e₁ (0, 1)) (e₂ (0, 1)))
    {g₁ : Λ₁ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) {g₂ : Λ₂ → ℝ} (hg₂ : ContDiff ℝ ∞ g₂) {C₁ : Set Λ₁}
    (hC₁ : IsCompact C₁) {C₂ : Set Λ₂} (hC₂ : IsCompact C₂) :
    ∃ R, ∀ l, (e₁.symm l).1 ∈ C₁ → (e₂.symm l).1 ∈ C₂ → 0 ≤ faceTime e₁ g₁ l →
      faceTime e₂ g₂ l < R := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_mul_le h
  obtain ⟨B₁, hB₁⟩ := hC₁.exists_bound_of_continuousOn
    (contDiff_faceMap e₁ hg₁ 0).continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hC₂.exists_bound_of_continuousOn
    (contDiff_faceMap e₂ hg₂ 0).continuous.continuousOn
  refine ⟨max 0 ((B₁ + B₂) / δ) + 1, fun l hl₁ hl₂ hl => ?_⟩
  refine lt_add_of_le_of_pos ?_ one_pos
  rcases le_or_gt (faceTime e₂ g₂ l) 0 with h2 | h2
  · exact h2.trans (le_max_left _ _)
  refine le_max_of_le_right ((le_div_iff₀' hδ).2 ((h1 _ _ h2.le hl).trans ?_))
  have h3 := (faceMap_eq_add e₁ (g := g₁) (faceTime e₁ g₁ l) (e₁.symm l).1).symm.trans
    ((faceMap_faceTime e₁ l).trans ((faceMap_faceTime e₂ l).symm.trans
      (faceMap_eq_add e₂ (g := g₂) (faceTime e₂ g₂ l) (e₂.symm l).1)))
  have h4 : faceTime e₂ g₂ l • e₂ (0, 1) - faceTime e₁ g₁ l • e₁ (0, 1) =
      faceMap e₁ g₁ 0 (e₁.symm l).1 - faceMap e₂ g₂ 0 (e₂.symm l).1 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← h3]
  rw [h4]
  exact (norm_sub_le _ _).trans (add_le_add (hB₁ _ hl₁) (hB₂ _ hl₂))

private theorem step_lt_one {s : ℝ} (hs : s < 0) : step s < 1 := by
  rcases le_or_gt s (-1) with h | h
  · rw [step_of_le h]
    exact one_pos
  · refine (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)).trans_lt ?_
    linarith

/-- A bounded set lies in the interior of a ball. -/
private theorem exists_bump {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    (hs : Bornology.IsBounded s) : ∃ f : ContDiffBump (0 : V), s ⊆ ball 0 f.rIn := by
  obtain ⟨r, hr⟩ := hs.subset_ball 0
  exact ⟨⟨max r 1, max r 1 + 1, by positivity, lt_add_one _⟩, hr.trans (ball_subset_ball
    (le_max_left r 1))⟩

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {β : Type*}
  [Fintype β] {Λ' : β → Type*} [∀ w, NormedAddCommGroup (Λ' w)] [∀ w, NormedSpace ℝ (Λ' w)]
  [∀ w, FiniteDimensional ℝ (Λ' w)] {e : ∀ w, (Λ' w × ℝ) ≃L[ℝ] Λ}

/-- **The distance to several faces.**  Over bounded parts of the faces, far out, it is given by one
smooth function with compact sublevels. -/
theorem eventually_exists_levelFunction
    (he : Pairwise fun w w' => ¬SameRay ℝ (e w (0, 1)) (e w' (0, 1))) {g : ∀ w, Λ' w → ℝ}
    (hg : ∀ w, ContDiff ℝ ∞ (g w)) {U : ∀ w, Set (Λ' w)} (hU : ∀ w, IsOpen (U w))
    (hUb : ∀ w, Bornology.IsBounded (U w)) {K : Set Λ} (hK : IsCompact K) :
    ∀ᶠ t in atTop, (∀ w w' l, ((e w).symm l).1 ∈ U w → ((e w').symm l).1 ∈ U w' →
        0 < faceTime (e w) (g w) l → t ≤ faceTime (e w') (g w') l → w = w') ∧
      ∃ φ : Λ → ℝ, ContDiff ℝ ∞ φ ∧ IsCompact {l | φ l ≤ 1 / 2} ∧ (∀ l ∈ K, φ l < 0) ∧
        ∀ w l, ((e w).symm l).1 ∈ U w → 0 < faceTime (e w) (g w) l →
          (faceTime (e w) (g w) l < t → φ l < 0) ∧ (t < faceTime (e w) (g w) l → 0 < φ l) ∧
            (faceTime (e w) (g w) l = t → φ =ᶠ[𝓝 l] fun m => faceTime (e w) (g w) m - t) := by
  choose χ hχ using fun w => exists_bump (hUb w)
  have h1 (w w') : ∃ R, w ≠ w' → ∀ l, ((e w).symm l).1 ∈ closedBall 0 (χ w).rOut →
      ((e w').symm l).1 ∈ closedBall 0 (χ w').rOut → 0 ≤ faceTime (e w) (g w) l →
        faceTime (e w') (g w') l < R := by
    by_cases h : w = w'
    · exact ⟨0, fun h' => absurd h h'⟩
    · exact (exists_forall_faceTime_lt (he h) (hg w) (hg w') (isCompact_closedBall _ _)
        (isCompact_closedBall _ _)).imp fun _ h _ => h
  choose R hR using h1
  choose B hB using fun w => hK.exists_bound_of_continuousOn
    (contDiff_faceTime (e w) (hg w)).continuous.continuousOn
  filter_upwards [eventually_all.2 fun w => eventually_all.2 fun w' =>
    eventually_ge_atTop (R w w' + 1), eventually_all.2 fun w => eventually_ge_atTop (B w + 1)]
    with t ht ht'
  have hχ' {w} {l : Λ' w} (hl : l ∈ U w) : l ∈ closedBall 0 (χ w).rOut :=
    closedBall_subset_closedBall (χ w).rIn_lt_rOut.le (ball_subset_closedBall (hχ w hl))
  have h2 {w w' l} (h : w ≠ w') (hl : ((e w).symm l).1 ∈ U w) (hl0 : 0 < faceTime (e w) (g w) l)
      (hl' : ((e w').symm l).1 ∈ closedBall 0 (χ w').rOut) : faceTime (e w') (g w') l - t < -1 := by
    linarith [hR w w' h l (hχ' hl) hl' hl0.le, ht w w']
  refine ⟨fun w w' l hl hl' h0 h => ?_, ?_⟩
  · by_contra hw
    linarith [h2 hw hl h0 (hχ' hl')]
  -- the function is changed far out
  have h3 (w) : IsCompact ((fun p : Λ' w × ℝ => faceMap (e w) (g w) p.2 p.1) ''
      closedBall 0 (χ w).rOut ×ˢ Icc 0 (t + 1)) := by
    refine ((isCompact_closedBall _ _).prod isCompact_Icc).image ?_
    have := (hg w).continuous
    unfold faceMap
    fun_prop
  obtain ⟨f, hf⟩ := exists_bump (hK.union (isCompact_iUnion h3)).isBounded
  have hf1 {l} (hl : l ∈ K ∪ ⋃ w, (fun p : Λ' w × ℝ => faceMap (e w) (g w) p.2 p.1) ''
      closedBall 0 (χ w).rOut ×ˢ Icc 0 (t + 1)) : f l = 1 :=
    f.one_of_mem_closedBall (ball_subset_closedBall (hf hl))
  let φ (l : Λ) : ℝ := ∑ w, χ w ((e w).symm l).1 * step (faceTime (e w) (g w) l - t) +
    3 * (1 - f l) - 1
  have h4 : ContDiff ℝ ∞ φ := by
    refine ((ContDiff.sum fun w _ => ?_).add (contDiff_const.mul
      (contDiff_const.sub f.contDiff))).sub contDiff_const
    exact ((χ w).contDiff.comp (contDiff_fst.comp (e w).symm.contDiff)).mul
      (contDiff_step.comp ((contDiff_faceTime (e w) (hg w)).sub contDiff_const))
  refine ⟨φ, h4, ?_, fun l hl => ?_, fun w l hl h0 => ?_⟩
  · refine (isCompact_closedBall (0 : Λ) f.rOut).of_isClosed_subset
      (isClosed_le h4.continuous continuous_const) fun l hl => ?_
    by_contra hc
    have h5 : 0 ≤ ∑ w, χ w ((e w).symm l).1 * step (faceTime (e w) (g w) l - t) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (χ w).nonneg (step_nonneg _)
    have h6 : φ l ≤ 1 / 2 := hl
    simp only [φ, f.zero_of_le_dist (not_le.1 hc).le] at h6
    linarith
  · simp only [φ, hf1 (.inl hl)]
    rw [Finset.sum_eq_zero fun w _ => by
      rw [step_of_le (by linarith [(le_abs_self _).trans (hB w l hl), ht' w]), mul_zero]]
    norm_num
  · have h5 {m} (hm : ((e w).symm m).1 ∈ U w) (hm0 : 0 < faceTime (e w) (g w) m) :
        φ m = step (faceTime (e w) (g w) m - t) + 3 * (1 - f m) - 1 := by
      have h5 : χ w ((e w).symm m).1 = 1 :=
        (χ w).one_of_mem_closedBall (ball_subset_closedBall (hχ w hm))
      simp only [φ]
      rw [Finset.sum_eq_single w (fun w' _ hw => ?_) fun h => absurd (Finset.mem_univ w) h, h5,
        one_mul]
      by_cases h6 : ((e w').symm m).1 ∈ closedBall 0 (χ w').rOut
      · rw [step_of_le (h2 hw.symm hm hm0 h6).le, mul_zero]
      · rw [(χ w').zero_of_le_dist (not_le.1 h6).le, zero_mul]
    have h6 {m} (hm : ((e w).symm m).1 ∈ U w) (hm0 : 0 < faceTime (e w) (g w) m)
        (hmt : faceTime (e w) (g w) m ≤ t + 1) : f m = 1 :=
      hf1 (.inr (mem_iUnion.2 ⟨w, (((e w).symm m).1, faceTime (e w) (g w) m), ⟨hχ' hm, hm0.le, hmt⟩,
        faceMap_faceTime (e w) m⟩))
    have h7 := (contDiff_faceTime (e w) (hg w)).continuous.tendsto l
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
    · rw [h5 hl h0, h6 hl h0 (by linarith)]
      linarith [step_lt_one (s := faceTime (e w) (g w) l - t) (by linarith)]
    · rw [h5 hl h0, step_of_ge (by linarith)]
      linarith [f.le_one (x := l)]
    · have h8 := (continuous_fst.comp (e w).symm.continuous).tendsto l
      filter_upwards [h8.eventually ((hU w).mem_nhds hl), h7.eventually_const_lt h0,
        h7.eventually_lt_const (u := t + 1) (by linarith),
        h7.eventually_const_lt (u := t - 1 / 2) (by linarith)] with m h9 h10 h11 h12
      rw [h5 h9 h10, h6 h9 h10 h11.le, step_of_ge (by linarith)]
      ring

end FurtherProofs.InstantonKnot.Bordism
