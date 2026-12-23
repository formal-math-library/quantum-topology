/-
Legs from a saddle to the peaks of a function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.ArcSides
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PeakFunction
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.StarLeg
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.StarLegs
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.TurnDown
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Legs from a saddle to the peaks

A function on a closed surface has its peaks on loops through one point and saddles elsewhere.  The
parts above a level come to the loops, and so to their common point.  So two legs lead from a saddle
to this point, one on each side.

## Main results

* `FurtherProofs.ContactClass.IsPeakFunction.not_isLocalExtr`: no other peaks or valleys.
* `FurtherProofs.ContactClass.IsPositiveSystem.exists_isSaddleLegs`: the two legs.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {h ν : X → ℝ} {Γ : Set X} {c : ℝ}

/-- Off its peaks the function has no local extrema. -/
theorem IsPeakFunction.not_isLocalExtr (hν : IsPeakFunction h Γ c ν) {x : X} (hx : 0 < h x)
    (hxΓ : x ∉ Γ) : ¬ IsLocalExtr ν x := fun he => by
  have h0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν x = 0 := by
    have h1 := ((hν.contMDiffAt x hxΓ).mdifferentiableAt (by simp)).mfderiv
    rw [h1, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    refine IsLocalExtr.fderiv_eq_zero (IsLocalExtr.comp_continuous (f := ν) ?_
      (continuousAt_extChartAt_symm x))
    rwa [extChartAt_to_inv]
  obtain ⟨C, hC, hC0, -, hCν⟩ := hν.exists_saddle x hx hxΓ h0
  have h1 : Tendsto C (𝓝 0) (𝓝 x) := hC0 ▸ hC.self_of_nhds.continuousAt.tendsto
  have key : ∀ v : ℂ, Tendsto (fun t : ℝ => t * v) (𝓝[≠] 0) (𝓝 0) := fun v =>
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  rcases he with he | he
  · obtain ⟨t, ⟨h2, h3⟩, h4⟩ := (((key Complex.I).eventually
      ((h1.eventually he).and hCν)).and self_mem_nhdsWithin).exists
    have h5 : 0 < t ^ 2 := sq_pos_iff.2 h4
    rw [h3] at h2
    simp only [mul_pow, Complex.I_sq, mul_neg, mul_one, Complex.neg_re] at h2
    norm_cast at h2
    exact h2.not_gt (add_lt_of_le_of_neg le_rfl (neg_lt_zero.2 h5))
  · obtain ⟨t, ⟨h2, h3⟩, h4⟩ := (((key 1).eventually
      ((h1.eventually he).and hCν)).and self_mem_nhdsWithin).exists
    have h5 : 0 < t ^ 2 := sq_pos_iff.2 h4
    rw [h3, mul_one] at h2
    norm_cast at h2
    exact h2.not_gt (lt_add_of_pos_right _ h5)

/-- The function is positive exactly where `h` is, and has the same zeros. -/
theorem IsPeakFunction.pos_iff (hν : IsPeakFunction h Γ c ν) (x : X) : 0 < ν x ↔ 0 < h x := by
  refine ⟨fun h0 => ?_, hν.pos x⟩
  by_contra! h1
  rw [(hν.eventuallyEq x h1).self_of_nhds] at h0
  exact h0.not_ge h1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- A component of a set is relatively closed. -/
theorem mem_connectedComponentIn_of_mem_closure {W : Set X} {x y : X}
    (hy : y ∈ closure (connectedComponentIn W x)) (hyW : y ∈ W) (hx : x ∈ W) :
    y ∈ connectedComponentIn W x :=
  (isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
    (insert_subset hy subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hyW (connectedComponentIn_subset W x)) (mem_insert y _)

/-- A part above a level comes to the peaks or to the rest of what is taken out. -/
theorem IsPeakFunction.exists_mem_closure [CompactSpace X] (hν : IsPeakFunction h Γ c ν) {b : ℝ}
    (hb : 0 ≤ b) {Z : Set X} (hZ : IsClosed Z) (hΓZ : Γ ⊆ Z) {x : X} (hx : b < ν x) (hxZ : x ∉ Z) :
    ∃ y ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x), b < ν y ∧ y ∈ Z := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hO : IsOpen ({y | b < ν y} \ Z) := (isOpen_lt continuous_const hν.continuous).sdiff hZ
  set U := connectedComponentIn ({y | b < ν y} \ Z) x with hU
  have hxU : x ∈ U := mem_connectedComponentIn ⟨hx, hxZ⟩
  obtain ⟨y, hy, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn (s := closure U)
    ⟨x, subset_closure hxU⟩ hν.continuous.continuousOn
  have hby : b < ν y := lt_of_lt_of_le hx (hmax (subset_closure hxU))
  refine ⟨y, hy, hby, ?_⟩
  by_contra hyZ
  have hyU : y ∈ U := mem_connectedComponentIn_of_mem_closure hy ⟨hby, hyZ⟩ ⟨hx, hxZ⟩
  refine hν.not_isLocalExtr ((hν.pos_iff y).1 (hb.trans_lt hby)) (fun h1 => hyZ (hΓZ h1))
    (Or.inr ?_)
  filter_upwards [hO.connectedComponentIn.mem_nhds hyU] with z hz using hmax (subset_closure hz)

variable {κ : Type*} {g : κ → ℝ → X} {w : X} {χ : ℂ → X} {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X}

/-- A part above a level comes to the common point of the loops. -/
theorem IsPositiveSystem.mem_closure_component [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    [Finite κ] (hg : IsPositiveSystem h g w χ a S)
    (hν : IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν) {b : ℝ} (hb : 0 ≤ b) {Z : Set X}
    (hZ : IsClosed Z) (hΓZ : ⋃ i, g i '' Icc 0 1 ⊆ Z)
    (hZg : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (g i u), z ∈ Z → z ∈ ⋃ i, g i '' Icc 0 1) {x : X}
    (hx : b < ν x) (hxZ : x ∉ Z)
    (hK : ∀ y ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x), b < ν y → y ∈ Z →
      y ∉ ⋃ i, g i '' Icc 0 1 → w ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x)) :
    w ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x) := by
  obtain ⟨y, hy, hby, hyZ⟩ := hν.exists_mem_closure hb hZ hΓZ hx hxZ
  by_cases hyΓ : y ∈ ⋃ i, g i '' Icc 0 1
  swap
  · exact hK y hy hby hyZ hyΓ
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hyΓ
  rcases hu.1.eq_or_lt with rfl | h0
  · rwa [hg.apply_zero] at hy
  rcases hu.2.eq_or_lt with rfl | h1
  · rwa [hg.apply_one] at hy
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, g i t ∈ {y | b < ν y} ∩ Z := fun t ht => by
    have h2 : g i t ∈ ⋃ i, g i '' Icc 0 1 := mem_iUnion.2 ⟨i, t, ht, rfl⟩
    exact ⟨(hx.trans_le (hν.le x)).trans_eq ((hν.eq_iff _).2 h2).symm, hΓZ h2⟩
  have h2 := image_subset_closure_of_arc (isOpen_lt continuous_const hν.continuous) (c := g i)
    isPreconnected_Ioo isOpen_Ioo (fun t _ => ⟨hg.contMDiff i t, hg.mfderiv_ne_zero i t⟩)
    (fun t ht => hmem t (Ioo_subset_Icc_self ht)) (fun t ht V hV => by
      filter_upwards [hZg i t ht, hg.eventually_branch ht hV] with z h2 h3 h4 using h3 (h2 h4))
    ⟨_, hy, mem_image_of_mem _ ⟨h0, h1⟩⟩
  rw [← hg.apply_zero i]
  refine closure_minimal h2 isClosed_closure ?_
  exact (hg.contMDiff i).continuous.continuousAt.continuousWithinAt.mem_closure_image (by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one)

/-- **Hyperbolic coordinates** on one side of a saddle. -/
theorem exists_hyperbolicChart {C : ℝ × ℝ → X} {r x₀ σ : ℝ} (hx₀ : 0 < x₀) (hr : x₀ < r)
    (hσ : σ = 1 ∨ σ = -1) (hC : ∀ p ∈ ball (0 : ℝ × ℝ) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ C p) (hCi : InjOn C (ball 0 r)) :
    ∃ (P : ℝ × ℝ → X) (η : ℝ), 0 < η ∧ η < x₀ ∧ (∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P p) ∧ InjOn P (Ioo (-η) η ×ˢ Ioo (-η) η) ∧
      (∀ s, P (s, 0) = C (σ * (x₀ + s), 0)) ∧ ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
        ∃ z ∈ ball (0 : ℝ × ℝ) r, P p = C z ∧ z.1 ^ 2 - z.2 ^ 2 = (x₀ + p.1) ^ 2 := by
  let H : ℝ × ℝ → ℝ × ℝ := fun p => (σ * ((x₀ + p.1) * Real.cosh p.2), (x₀ + p.1) * Real.sinh p.2)
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_const.mul ((contDiff_const.add contDiff_fst).mul
      (Real.contDiff_cosh.comp contDiff_snd))).prodMk
      ((contDiff_const.add contDiff_fst).mul (Real.contDiff_sinh.comp contDiff_snd))
  have hσ1 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ1
  have hsq : ∀ p, (H p).1 ^ 2 - (H p).2 ^ 2 = (x₀ + p.1) ^ 2 := fun p => by
    simp only [H, mul_pow, hσ1, one_mul, ← mul_sub, Real.cosh_sq_sub_sinh_sq, mul_one]
  have hH0 : H 0 ∈ ball (0 : ℝ × ℝ) r := by
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · rcases hσ with h1 | h1 <;> simpa [H, h1, abs_of_pos hx₀] using hr
    · simpa [H] using hx₀.trans hr
  obtain ⟨η, hη, hηH⟩ := Metric.eventually_nhds_iff_ball.1
    (hH.continuous.continuousAt.eventually (isOpen_ball.mem_nhds hH0))
  have hmem : ∀ p ∈ Ioo (-min η (x₀ / 2)) (min η (x₀ / 2)) ×ˢ Ioo (-min η (x₀ / 2))
      (min η (x₀ / 2)), H p ∈ ball (0 : ℝ × ℝ) r ∧ 0 < x₀ + p.1 := fun p hp => by
    refine ⟨hηH p ?_, by linarith [hp.1.1, min_le_right η (x₀ / 2)]⟩
    rw [← ball_prod_same]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.ball_eq_Ioo, zero_sub, zero_add]
    exact prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) hp
  refine ⟨C ∘ H, min η (x₀ / 2), lt_min hη (half_pos hx₀),
    (min_le_right _ _).trans_lt (half_lt_self hx₀), fun p hp => ?_, fun p hp q hq he => ?_,
    fun s => by simp [H], fun p hp => ⟨H p, (hmem p hp).1, rfl, hsq p⟩⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 2) X (isLocalDiffeomorphAt_of_partials (s := p.1)
      (u := p.2) (A := (σ * Real.cosh p.2, Real.sinh p.2))
      (B := (σ * ((x₀ + p.1) * Real.sinh p.2), (x₀ + p.1) * Real.cosh p.2))
      (Eventually.of_forall fun _ => hH.contDiffAt) ?_ ?_ ?_) (hC _ (hmem p hp).1)
    · have h1 := (hasDerivAt_id p.1).const_add x₀
      simpa using ((h1.mul_const (Real.cosh p.2)).const_mul σ).prodMk (h1.mul_const (Real.sinh p.2))
    · exact (((Real.hasDerivAt_cosh p.2).const_mul (x₀ + p.1)).const_mul σ).prodMk
        ((Real.hasDerivAt_sinh p.2).const_mul (x₀ + p.1))
    · have h1 := Real.cosh_sq_sub_sinh_sq p.2
      have h2 : σ * Real.cosh p.2 * ((x₀ + p.1) * Real.cosh p.2) -
          Real.sinh p.2 * (σ * ((x₀ + p.1) * Real.sinh p.2)) = σ * (x₀ + p.1) := by
        linear_combination σ * (x₀ + p.1) * h1
      rw [h2]
      exact mul_ne_zero hσ0 (hmem p hp).2.ne'
  · have h1 : H p = H q := hCi (hmem p hp).1 (hmem q hq).1 he
    have h2 := hsq p
    rw [h1, hsq q] at h2
    have h3 : x₀ + p.1 = x₀ + q.1 :=
      ((sq_eq_sq₀ (hmem q hq).2.le (hmem p hp).2.le).1 h2).symm
    have h4 := congrArg Prod.snd h1
    simp only [H, h3] at h4
    exact Prod.ext (add_left_cancel h3)
      (Real.sinh_strictMono.injective (mul_left_cancel₀ (hmem q hq).2.ne' h4))

/-- **A leg to the common point** of the loops from the edge of a part above a level. -/
theorem IsPositiveSystem.exists_leg [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    [Finite κ] [Nonempty κ] (hg : IsPositiveSystem h g w χ a S)
    (hν : IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν) {b : ℝ} (hb : 0 ≤ b) {Z : Set X}
    (hZ : IsClosed Z) (hΓZ : ⋃ i, g i '' Icc 0 1 ⊆ Z)
    (hZg : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (g i u), z ∈ Z → z ∈ ⋃ i, g i '' Icc 0 1)
    (hK : ∀ x, ∀ y ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x), b < ν y → y ∈ Z →
      y ∉ ⋃ i, g i '' Icc 0 1 → w ∈ closure (connectedComponentIn ({y | b < ν y} \ Z) x))
    {A : Set ℂ} (hA0 : A.Nonempty)
    (hstar : ∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ Z ↔ ∃ β ∈ A, ∃ t : ℝ, 0 ≤ t ∧ z = t * β) {P : ℝ × ℝ → X}
    {η : ℝ} (hη : 0 < η)
    (hP : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P p)
    (hPi : InjOn P (Ioo (-η) η ×ˢ Ioo (-η) η)) (hPZ : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, P p ∉ Z)
    (hPb : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, b < ν (P p) ↔ 0 < p.1) :
    ∃ (l : ℝ → X) (ℓ : ℝ) (β : ℂ), 0 < ℓ ∧ ‖β‖ = 1 ∧ β ∉ A ∧
      (∀ s ∈ Icc 0 ℓ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ l s ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) l s (1 : ℝ) ≠ 0) ∧ InjOn l (Icc 0 ℓ) ∧
      (∀ s ∈ Ioo 0 ℓ, b < ν (l s) ∧ l s ∉ Z) ∧ (∀ᶠ s in 𝓝 (0 : ℝ), l s = P (s, 0)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), l (ℓ - s) = χ ((s / 3 : ℝ) * β) := by
  have hw : χ 0 = w := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    simpa [hg.apply_zero i] using (hg.apply_ray i).self_of_nhds.1.symm
  have hwΓ : w ∈ ⋃ i, g i '' Icc 0 1 := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    exact mem_iUnion.2 ⟨i, 0, by simp, hg.apply_zero i⟩
  have h0 : (0 : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by simp [hη]
  have h1 : (η / 2, (0 : ℝ)) ∈ Ioo (-η) η ×ˢ Ioo (-η) η :=
    ⟨⟨neg_lt_iff_pos_add.2 (add_pos (div_pos hη zero_lt_two) hη), half_lt_self hη⟩, by simp [hη]⟩
  have hO : IsOpen {y | b < ν y} := isOpen_lt continuous_const hν.continuous
  have hb1 : b < ν (P (η / 2, 0)) := (hPb _ h1).2 (half_pos hη)
  have hχO : χ 0 ∈ {y | b < ν y} := by
    rw [hw, mem_ofPred_eq, (hν.eq_iff w).2 hwΓ]
    exact hb1.trans_le (hν.le _)
  have hPU : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
      P p ∈ connectedComponentIn ({y | b < ν y} \ Z) (P (η / 2, 0)) ↔ 0 < p.1 := fun p hp => by
    refine ⟨fun h2 => (hPb p hp).1 (connectedComponentIn_subset _ _ h2).1, fun h2 => ?_⟩
    have h3 : Ioo 0 η ×ˢ Ioo (-η) η ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
      prod_mono (Ioo_subset_Ioo_left (neg_nonpos.2 hη.le)) subset_rfl
    refine (((isPreconnected_Ioo.prod isPreconnected_Ioo).image P fun p hp =>
      (hP p (h3 hp)).contMDiffAt.continuousAt.continuousWithinAt).subset_connectedComponentIn
      (mem_image_of_mem P (show (η / 2, (0 : ℝ)) ∈ Ioo 0 η ×ˢ Ioo (-η) η from
        ⟨⟨half_pos hη, half_lt_self hη⟩, by simp [hη]⟩)) ?_)
            (mem_image_of_mem P ⟨⟨h2, hp.1.2⟩, hp.2⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hPb p (h3 hp)).2 hp.1.1, hPZ p (h3 hp)⟩
  obtain ⟨l, ℓ, β, hℓ, hβ, hβA, hl, hli, hlU, hl0, hl1⟩ := exists_starLeg hO hZ
    hg.isLocalDiffeomorphAt_star hχO hA0 hstar rfl (hw ▸
      hg.mem_closure_component hν hb hZ hΓZ hZg hb1 (hPZ _ h1) (hK _)) hη hP hPi hPU
    fun h2 => hPZ 0 h0 (h2 ▸ hw ▸ hΓZ hwΓ)
  exact ⟨l, ℓ, β, hℓ, hβ, hβA, hl, hli,
    fun s hs => show l s ∈ {y | b < ν y} \ Z from connectedComponentIn_subset _ _ (hlU s hs),
    hl0, hl1⟩

/-- The curves `l i` lead from the two sides of the saddle of `ν` at the centre of the chart `C` to
the centre of the chart `χ`, off `Γ` and above the level of their beginning. -/
structure IsSaddleLegs (ν : X → ℝ) (Γ : Set X) (χ : ℂ → X) (C : ℝ × ℝ → X) (r x₀ : ℝ)
    (l : Bool → ℝ → X) (ℓ : Bool → ℝ) (β : Bool → ℂ) : Prop where
  pos_start : 0 < x₀
  start_lt : x₀ < r
  isLocalDiffeomorphAt : ∀ p ∈ ball (0 : ℝ × ℝ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ C p
  injOn_chart : InjOn C (ball 0 r)
  apply_chart : ∀ p ∈ ball (0 : ℝ × ℝ) r, ν (C p) = ν (C 0) + p.1 ^ 2 - p.2 ^ 2
  notMem_chart : ∀ p ∈ ball (0 : ℝ × ℝ) r, C p ∉ Γ
  pos_chart : ∀ p ∈ ball (0 : ℝ × ℝ) r, 0 < ν (C p)
  pos : ∀ i, 0 < ℓ i
  immersed : ∀ i, ∀ s ∈ Icc 0 (ℓ i), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (l i) s ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (l i) s (1 : ℝ) ≠ 0
  injOn : ∀ i, InjOn (l i) (Icc 0 (ℓ i))
  lt : ∀ i, ∀ s ∈ Ioo 0 (ℓ i), ν (C 0) + x₀ ^ 2 < ν (l i s) ∧ l i s ∉ Γ
  ne : ∀ s ∈ Ioo 0 (ℓ false), ∀ t ∈ Ioo 0 (ℓ true), l false s ≠ l true t
  apply_start : ∀ᶠ s in 𝓝 (0 : ℝ), l false s = C (x₀ + s, 0) ∧ l true s = C (-(x₀ + s), 0)
  apply_end : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), l i (ℓ i - s) = χ ((s / 3 : ℝ) * β i)

/-- **Two legs from a saddle** lead to the common point of the loops, along new rays. -/
theorem IsPositiveSystem.exists_isSaddleLegs [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]
    [Finite κ] [Nonempty κ] (hg : IsPositiveSystem h g w χ a S)
    (hν : IsPeakFunction h (⋃ i, g i '' Icc 0 1) c ν) {q : X} (hq : 0 < h q)
    (hqΓ : q ∉ ⋃ i, g i '' Icc 0 1) (hq0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q = 0) :
    ∃ (C : ℝ × ℝ → X) (r x₀ : ℝ) (l : Bool → ℝ → X) (ℓ : Bool → ℝ) (β : Bool → ℂ),
      IsSaddleLegs ν (⋃ i, g i '' Icc 0 1) χ C r x₀ l ℓ β ∧ C 0 = q ∧ (∀ i, ‖β i‖ = 1) ∧
        (∀ i, β i ∉ range a) ∧ β false ≠ β true := by
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓ
  have hw : χ 0 = w := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    simpa [hg.apply_zero i] using (hg.apply_ray i).self_of_nhds.1.symm
  have hwΓ : w ∈ Γ := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    exact mem_iUnion.2 ⟨i, 0, by simp, hg.apply_zero i⟩
  have hΓc : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (hg.contMDiff i).continuous).isClosed
  -- a chart at the saddle
  obtain ⟨c', hc', hc0, hci, hcν⟩ := hν.exists_saddle q hq hqΓ hq0
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hC0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (c' ∘ e) 0 := by
    refine IsLocalDiffeomorphAt.comp (𝓡 2) X (e.toDiffeomorph.isLocalDiffeomorph 0) ?_
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c' 0
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c' 0 :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint hc' ⟨hci,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
            (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hci⟩
    simpa using h1
  have hCc : ContinuousAt (c' ∘ e) 0 := hC0.contMDiffAt.continuousAt
  obtain ⟨Φ, hΦ0, hCΦ⟩ := hC0
  have he0 : (c' ∘ e) 0 = q := by simp [hc0]
  have hνC : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ν ((c' ∘ e) p) = ν ((c' ∘ e) 0) + p.1 ^ 2 - p.2 ^ 2 := by
    have h1 : Tendsto e (𝓝 0) (𝓝 0) := e.continuous.tendsto' _ _ (map_zero e)
    filter_upwards [h1.eventually hcν] with p hp
    rw [comp_apply, hp, he0, sq, Complex.mul_re, add_sub_assoc, sq, sq]
    rfl
  obtain ⟨C, hC⟩ : ∃ C, C = c' ∘ e := ⟨_, rfl⟩
  rw [← hC] at hCc hCΦ he0 hνC
  obtain ⟨r, hr, hrC⟩ := Metric.eventually_nhds_iff_ball.1 (((Φ.open_source.eventually_mem
    hΦ0).and hνC).and ((hCc.eventually_mem (hΓc.isOpen_compl.mem_nhds (he0.symm ▸ hqΓ))).and
      (hCc.eventually (hν.continuous.continuousAt.eventually (lt_mem_nhds (he0.symm ▸
        hν.pos q hq))))))
  have hCl : ∀ p ∈ ball (0 : ℝ × ℝ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ C p :=
    fun p hp => ⟨Φ, (hrC p hp).1.1, hCΦ⟩
  have hCi : InjOn C (ball 0 r) := fun p hp p' hp' h1 => by
    rw [hCΦ (hrC p hp).1.1, hCΦ (hrC p' hp').1.1] at h1
    exact Φ.injOn (hrC p hp).1.1 (hrC p' hp').1.1 h1
  have hx₀ : 0 < r / 2 := half_pos hr
  have hx₀r : r / 2 < r := half_lt_self hr
  obtain ⟨x₀, hx⟩ : ∃ x₀, x₀ = r / 2 := ⟨_, rfl⟩
  rw [← hx] at hx₀ hx₀r
  have hax : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (σ * x₀, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := fun σ hσ => by
    rw [← ball_prod_same]
    refine ⟨?_, by simpa using hr⟩
    rcases hσ with h1 | h1 <;> simpa [h1, abs_of_pos hx₀] using hx₀r
  have hνx : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ν (C (σ * x₀, 0)) = ν (C 0) + x₀ ^ 2 := fun σ hσ => by
    rw [(hrC _ (hax σ hσ)).1.2]
    rcases hσ with rfl | rfl <;> ring
  have hb : 0 ≤ ν (C 0) + x₀ ^ 2 := by
    have h1 := hν.pos q hq
    rw [← he0] at h1
    positivity
  -- the first leg
  obtain ⟨P, η, hη, hηx, hP, hPi, hP0, hPC⟩ := exists_hyperbolicChart hx₀ hx₀r (Or.inl rfl) hCl hCi
  obtain ⟨P', η', hη', hηx', hP', hPi', hP0', hPC'⟩ :=
    exists_hyperbolicChart hx₀ hx₀r (Or.inr rfl) hCl hCi
  have hPb : ∀ {P : ℝ × ℝ → X} {η : ℝ} {p : ℝ × ℝ}, η < x₀ → p ∈ Ioo (-η) η ×ˢ Ioo (-η) η →
      (∃ z ∈ ball (0 : ℝ × ℝ) r, P p = C z ∧ z.1 ^ 2 - z.2 ^ 2 = (x₀ + p.1) ^ 2) →
      P p ∉ Γ ∧ (ν (C 0) + x₀ ^ 2 < ν (P p) ↔ 0 < p.1) := fun {P η p} hη hp ⟨z, hz, h1, h2⟩ => by
    rw [h1, (hrC z hz).1.2, add_sub_assoc, h2, add_lt_add_iff_left,
      sq_lt_sq₀ hx₀.le (neg_le_iff_add_nonneg.1 ((neg_le.2 hp.1.1.le).trans hη.le)),
          lt_add_iff_pos_right]
    exact ⟨(hrC z hz).2.1, Iff.rfl⟩
  obtain ⟨l₁, ℓ₁, β₁, hℓ₁, hβ₁, hβa₁, hl₁, hli₁, hlt₁, hl0₁, hl1₁⟩ := hg.exists_leg hν hb hΓc
    subset_rfl (fun i u _ => Eventually.of_forall fun _ => id)
    (fun _ y _ _ h1 h2 => absurd h1 h2) (range_nonempty a) (hg.eventually_mem_iff hw) hη hP hPi
    (fun p hp => (hPb hηx hp (hPC p hp)).1) fun p hp => (hPb hηx hp (hPC p hp)).2
  have hl₁0 : l₁ 0 = C (x₀, 0) := by rw [hl0₁.self_of_nhds, hP0, one_mul, add_zero]
  have hl₁1 : l₁ ℓ₁ = w := by simpa [hw] using hl1₁.self_of_nhds
  have hc₁ : ContinuousOn l₁ (Icc 0 ℓ₁) := fun s hs =>
    (hl₁ s hs).1.continuousAt.continuousWithinAt
  have hax1 : (x₀, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by simpa using hax 1 (Or.inl rfl)
  have hν₁0 : ν (l₁ 0) = ν (C 0) + x₀ ^ 2 := by
    rw [hl₁0]
    simpa using hνx 1 (Or.inl rfl)
  have hl₁Γ : ∀ s ∈ Ico 0 ℓ₁, l₁ s ∉ Γ := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [hl₁0]
      exact (hrC _ hax1).2.1
    · exact (hlt₁ s ⟨h0, hs.2⟩).2
  -- the second leg
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Γ ∪ l₁ '' Icc 0 ℓ₁ := ⟨_, rfl⟩
  have hlc : IsClosed (l₁ '' Icc 0 ℓ₁) := (isCompact_Icc.image_of_continuousOn hc₁).isClosed
  have hZc : IsClosed Z := hZ ▸ hΓc.union hlc
  have hlg : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, g i u ∉ l₁ '' Icc 0 ℓ₁ := by
    rintro i u hu ⟨s, hs, he⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · exact hg.apply_ne hu (he.symm.trans hl₁1)
    · exact hl₁Γ s ⟨hs.1, h1⟩ (he ▸ mem_iUnion.2 ⟨i, u, Ioo_subset_Icc_self hu, rfl⟩)
  have hP0Z : P' 0 ∉ Z := by
    have h1 : P' 0 = C (-1 * x₀, 0) := (hP0' 0).trans (by rw [add_zero])
    rw [hZ, h1]
    rintro (h2 | ⟨s, hs, he⟩)
    · exact (hrC _ (hax _ (Or.inr rfl))).2.1 h2
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [hl₁0] at he
      have h2 := congrArg Prod.fst (hCi hax1 (hax _ (Or.inr rfl)) he)
      simp only at h2
      linarith
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [hl₁1] at he
      exact (hrC _ (hax _ (Or.inr rfl))).2.1 (he ▸ hwΓ)
    · have h2 := (hlt₁ s ⟨h0, h1⟩).1
      rw [he, hνx _ (Or.inr rfl)] at h2
      exact lt_irrefl _ h2
  have hsq : ∀ η : ℝ, Ioo (-η) η ×ˢ Ioo (-η) η = ball (0 : ℝ × ℝ) η := fun η => by
    rw [← ball_prod_same]
    simp [Real.ball_eq_Ioo]
  obtain ⟨η₂, hη₂, hη₂η, hP'Z⟩ : ∃ η₂ > 0, η₂ ≤ η' ∧ ∀ p ∈ Ioo (-η₂) η₂ ×ˢ Ioo (-η₂) η₂,
      P' p ∉ Z := by
    have h1 : ContinuousAt P' 0 :=
      (hP' 0 (by rw [hsq]; exact mem_ball_self hη')).contMDiffAt.continuousAt
    obtain ⟨δ, hδ, hδZ⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.eventually_mem (hZc.isOpen_compl.mem_nhds hP0Z))
    refine ⟨min η' δ, lt_min hη' hδ, min_le_left _ _, fun p hp => hδZ p ?_⟩
    rw [hsq] at hp
    exact ball_subset_ball (min_le_right _ _) hp
  have hsub : Ioo (-η₂) η₂ ×ˢ Ioo (-η₂) η₂ ⊆ Ioo (-η') η' ×ˢ Ioo (-η') η' := by
    rw [hsq, hsq]
    exact ball_subset_ball hη₂η
  have hstar : ∀ᶠ z in 𝓝 (0 : ℂ),
      χ z ∈ Z ↔ ∃ β ∈ insert β₁ (range a), ∃ t : ℝ, 0 ≤ t ∧ z = t * β := by
    filter_upwards [hg.eventually_mem_iff hw, eventually_mem_leg_iff hg.isLocalDiffeomorphAt_star
      hℓ₁ (v := 3⁻¹) (by norm_num) hβ₁ hc₁ (fun s hs he => hl₁Γ s hs (he ▸ hw ▸ hwΓ)) (by
        simpa only [div_eq_inv_mul] using hl1₁)] with z h1 h2
    rw [hZ, mem_union, h1, h2, exists_mem_insert, or_comm]
  have hK : ∀ x, ∀ y ∈ closure (connectedComponentIn ({y | ν (C 0) + x₀ ^ 2 < ν y} \ Z) x),
      ν (C 0) + x₀ ^ 2 < ν y → y ∈ Z → y ∉ Γ →
        w ∈ closure (connectedComponentIn ({y | ν (C 0) + x₀ ^ 2 < ν y} \ Z) x) := by
    intro x y hy hby hyZ hyΓ
    rw [hZ] at hyZ
    obtain ⟨s, hs, rfl⟩ := hyZ.resolve_left hyΓ
    rcases hs.1.eq_or_lt with rfl | h0
    · exact absurd hν₁0 hby.ne'
    rcases hs.2.eq_or_lt with rfl | h1
    · rwa [hl₁1] at hy
    have h2 := image_subset_closure_of_arc (isOpen_lt continuous_const hν.continuous) (c := l₁)
      isPreconnected_Ioo isOpen_Ioo (fun t ht => hl₁ t (Ioo_subset_Icc_self ht))
      (fun t ht => ⟨(hlt₁ t ht).1, hZ ▸ Or.inr (mem_image_of_mem l₁ (Ioo_subset_Icc_self ht))⟩)
      (fun t ht V hV => by
        have h3 : IsClosed (l₁ '' (Icc 0 ℓ₁ \ interior V)) :=
          ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn
            (hc₁.mono sdiff_subset)).isClosed
        have h4 : l₁ t ∉ l₁ '' (Icc 0 ℓ₁ \ interior V) := by
          rintro ⟨t', ht', he⟩
          exact ht'.2 (hli₁ ht'.1 (Ioo_subset_Icc_self ht) he ▸ mem_interior_iff_mem_nhds.2 hV)
        filter_upwards [hΓc.isOpen_compl.mem_nhds (hlt₁ t ht).2, h3.isOpen_compl.mem_nhds h4]
          with z h5 h6 h7
        rw [hZ] at h7
        obtain ⟨t', ht', rfl⟩ := h7.resolve_left h5
        refine ⟨t', ?_, rfl⟩
        by_contra h8
        exact h6 ⟨t', ⟨ht', fun h9 => h8 (interior_subset h9)⟩, rfl⟩)
      ⟨_, hy, mem_image_of_mem _ ⟨h0, h1⟩⟩
    rw [← hl₁1]
    refine closure_minimal h2 isClosed_closure ?_
    exact (hl₁ ℓ₁ (right_mem_Icc.2 hℓ₁.le)).1.continuousAt.continuousWithinAt.mem_closure_image (by
      rw [closure_Ioo hℓ₁.ne]
      exact right_mem_Icc.2 hℓ₁.le)
  obtain ⟨l₂, ℓ₂, β₂, hℓ₂, hβ₂, hβa₂, hl₂, hli₂, hlt₂, hl0₂, hl1₂⟩ := hg.exists_leg hν hb hZc
    (hZ ▸ subset_union_left) (fun i u hu => by
      filter_upwards [hlc.isOpen_compl.mem_nhds (hlg i u hu)] with z h1 h2
      rw [hZ] at h2
      exact h2.resolve_right h1)
    hK (insert_nonempty β₁ _) hstar hη₂ (fun p hp => hP' p (hsub hp))
    (hPi'.mono hsub) hP'Z fun p hp => (hPb hηx' (hsub hp) (hPC' p (hsub hp))).2
  refine ⟨C, r, x₀, fun i => bif i then l₂ else l₁, fun i => bif i then ℓ₂ else ℓ₁,
    fun i => bif i then β₂ else β₁, ?_, he0, Bool.forall_bool.2 ⟨hβ₁, hβ₂⟩, Bool.forall_bool.2
      ⟨hβa₁, fun h1 => hβa₂ (mem_insert_of_mem _ h1)⟩, fun h1 : β₁ = β₂ => hβa₂ (Or.inl h1.symm)⟩
  exact
    { pos_start := hx₀
      start_lt := hx₀r
      isLocalDiffeomorphAt := hCl
      injOn_chart := hCi
      apply_chart := fun p hp => (hrC p hp).1.2
      notMem_chart := fun p hp => (hrC p hp).2.1
      pos_chart := fun p hp => (hrC p hp).2.2
      pos := Bool.forall_bool.2 ⟨hℓ₁, hℓ₂⟩
      immersed := Bool.forall_bool.2 ⟨hl₁, hl₂⟩
      injOn := Bool.forall_bool.2 ⟨hli₁, hli₂⟩
      lt := Bool.forall_bool.2 ⟨hlt₁, fun s hs => ⟨(hlt₂ s hs).1, fun h1 => (hlt₂ s hs).2
        (hZ ▸ Or.inl h1)⟩⟩
      ne := fun s hs t ht h1 => (hlt₂ t ht).2 (hZ ▸ Or.inr ⟨s, Ioo_subset_Icc_self hs, h1⟩)
      apply_start := by
        filter_upwards [hl0₁, hl0₂] with s h1 h2
        simp only [cond_false, cond_true, h1, h2, hP0, hP0', one_mul, neg_mul, and_self]
      apply_end := Bool.forall_bool.2 ⟨hl1₁, hl1₂⟩ }

end FurtherProofs.ContactClass
