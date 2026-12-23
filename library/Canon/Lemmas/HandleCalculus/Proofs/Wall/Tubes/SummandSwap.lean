/-
Exchanging the summand of a sum off a closed set.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Neck
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.GluckCriterion.Models
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exchanging a summand

A diffeomorphism between the complements of closed sets in two closed four-manifolds, the centre
of the ball of a connected sum lying off the first set, extends by the identity of the other
summand to one between the complements of these sets in the two sums.

## Main results

* `HandleCalculus.Wall.exists_summandSwap`: the extension.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {Z W S S' : ClosedFour} {i₁ : R4 → Z.carrier} {i₂ : R4 → S.carrier}
  {j₁ : Z.carrier → W.carrier} {j₂ : S.carrier → W.carrier}

/-- Inversion turns a dilation into the inverse one. -/
theorem inversion_inv_smul {c : ℝ} (hc : c ≠ 0) (x : R4) :
    c • EuclideanGeometry.inversion (0 : R4) 1 x =
      EuclideanGeometry.inversion (0 : R4) 1 (c⁻¹ • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [EuclideanGeometry.inversion_def, dist_zero_right, vsub_eq_sub, sub_zero,
      vadd_eq_add, add_zero, norm_smul, norm_inv, Real.norm_eq_abs, smul_smul]
    congr 1
    have := norm_ne_zero_iff.2 hx
    have := sq_abs c
    field_simp
    linear_combination -this

/-- A dilation of four-space preserves the orientation of the model. -/
theorem preserves_smul {c : ℝ} (hc : 0 < c)
    (o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o)
      fun x : R4 => c • x := by
  let A : R4 ≃ₗ[ℝ] R4 := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R4)
    (Units.mk0 c hc.ne')).toLinearEquiv
  have hA : (A : R4 →ₗ[ℝ] R4) = c • LinearMap.id := LinearMap.ext fun _ => rfl
  refine fun x => ⟨A, fun v => ?_, ?_⟩
  · have hF : HasFDerivAt (fun x : R4 => c • x) (c • ContinuousLinearMap.id ℝ R4) x :=
      (hasFDerivAt_id x).const_smul c
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : R4 →L[ℝ] R4 => L v) hF.fderiv.symm
  · have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ R4)) A o = o :=
      (_root_.Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)).mpr (by
        rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hc _)
    open Manifold in exact (Orientation.reindex_finCongr_self _ _).trans h1

/-- Sum data are unchanged by a dilation of one ball and the inverse one of the other. -/
theorem sumData_smul {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
    (h : BordismB.IsSumData o S Z W i₁ i₂ j₁ j₂) {c : ℝ} (hc : 0 < c) :
    BordismB.IsSumData o S Z W (fun x => i₁ (c⁻¹ • x)) (fun x => i₂ (c • x)) j₁ j₂ := by
  have hd : ∀ {a : ℝ}, a ≠ 0 → IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ fun x : R4 => a • x :=
    fun ha => (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R4)
      (Units.mk0 _ ha)).toDiffeomorph.isLocalDiffeomorph
  have hdd : ∀ {a : ℝ} (x : R4), a ≠ 0 →
      MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) (fun x : R4 => a • x) x :=
    fun x ha => ((hd ha) x).contMDiffAt.mdifferentiableAt (by simp)
  have hci := inv_pos.2 hc
  have h0 : i₁ (c⁻¹ • 0) = i₁ 0 ∧ i₂ (c • 0) = i₂ 0 := by simp
  refine ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hd hci.ne' x) (h.left _),
    h.left_inj.comp (smul_right_injective R4 hci.ne'),
    fun x => IsLocalDiffeomorphAt.comp _ _ (hd hc.ne' x) (h.right _),
    h.right_inj.comp (smul_right_injective R4 hc.ne'), fun x =>
      Manifold.Orientation.PreservesAt.comp (h.preserves _) (preserves_smul hci o x)
        ((h.left _).contMDiffAt.mdifferentiableAt (by simp)) (hdd x hci.ne'),
    fun x => Manifold.Orientation.PreservesAt.comp (h.reverses _) (preserves_smul hc o x)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp)) (hdd x hc.ne'),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, h.map_inEnd, h.map_outEnd⟩
  · simpa only [h0] using h.smooth₁
  · simpa only [h0] using h.injOn₁
  · simpa only [h0] using h.smooth₂
  · simpa only [h0] using h.injOn₂
  · simpa only [h0] using h.preserves₁
  · simpa only [h0] using h.preserves₂
  · simpa only [h0] using h.cover
  · have himg : (fun x => i₁ (c⁻¹ • x)) '' {0}ᶜ = i₁ '' {0}ᶜ := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c⁻¹ • x, smul_ne_zero hci.ne' hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c • x, smul_ne_zero hc.ne' hx, by simp [smul_smul, hc.ne']⟩
    simpa only [h0, himg] using h.inter
  · rw [h.glue _ (smul_ne_zero hci.ne' hx), ← inversion_inv_smul hc.ne']

/-- The inversion exchanges the ball of radius two and the outside of that of radius one half. -/
theorem norm_inversion_lt_two {v : R4} (hv : v ≠ 0) (h : 1 / 2 < ‖v‖) :
    ‖EuclideanGeometry.inversion (0 : R4) 1 v‖ < 2 := by
  rw [HandleCalculus.norm_inversion_unit, div_lt_iff₀ (norm_pos_iff.2 hv)]
  linarith

/-- A ball whose centre lies in an open set is changed outside radius two to lie in it, after a
dilation. -/
theorem exists_ball_in {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
    (h : BordismB.IsSumData o S Z W i₁ i₂ j₁ j₂) {K : Set S.carrier} (hK : IsClosed K)
    (hi : i₂ 0 ∉ K) :
    ∃ (c : ℝ) (b : R4 → S.carrier), 0 < c ∧ IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ b ∧
      Injective b ∧ (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Reverses S.orientation b ∧
      (∀ v, b v ∉ K) ∧ EqOn b (fun v => i₂ (c • v)) (ball 0 2) := by
  obtain ⟨σ, hσd, hσi, hσo, hσr, hσ1⟩ := Manifold.exists_ballShrink (n := 3)
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ball (0 : R4) ε ⊆ i₂ ⁻¹' Kᶜ :=
    Metric.mem_nhds_iff.1 ((hK.isOpen_compl.preimage h.right.contMDiff.continuous).mem_nhds hi)
  obtain ⟨c, hc, hcε⟩ : ∃ c : ℝ, 0 < c ∧ c * 4 ≤ ε := ⟨ε / 4, by linarith, by linarith⟩
  let τ : R4 → R4 := fun v => (2 : ℝ) • σ ((1 / 2 : ℝ) • v)
  have hsd : ∀ {a : ℝ}, a ≠ 0 → IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ fun x : R4 => a • x :=
    fun ha => (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R4)
      (Units.mk0 _ ha)).toDiffeomorph.isLocalDiffeomorph
  have hτd : IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ τ := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hsd (by norm_num) v) (hσd _))
      (hsd two_ne_zero _)
  have hτ2 : EqOn τ id (ball 0 2) := fun v hv => by
    rw [mem_ball_zero_iff] at hv
    show (2 : ℝ) • σ ((1 / 2 : ℝ) • v) = v
    rw [hσ1 _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), smul_smul]
    norm_num
  have hτo : (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o) τ :=
    Manifold.Orientation.preserves_of_connected hτd (x₀ := 0)
      (((Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).preservesAt_id 0).congr_of_eventuallyEq
        (eventually_of_mem (ball_mem_nhds 0 two_pos) fun v hv => (hτ2 hv).symm))
  have hd := sumData_smul h hc
  refine ⟨c, fun v => i₂ (c • τ v), hc,
    fun v => IsLocalDiffeomorphAt.comp _ _ (hτd v) (hd.right _),
    hd.right_inj.comp fun v w e => ?_, fun v =>
      Manifold.Orientation.PreservesAt.comp (f := τ) (hd.reverses (τ v)) (hτo v)
        ((hd.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hτd v).contMDiffAt.mdifferentiableAt (by simp)),
    fun v => hεK ?_, fun v hv => ?_⟩
  · have := hσi (smul_right_injective R4 two_ne_zero e)
    exact smul_right_injective R4 (by norm_num : (1 / 2 : ℝ) ≠ 0) this
  · rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_two]
    nlinarith [hσr ((1 / 2 : ℝ) • v), norm_nonneg (σ ((1 / 2 : ℝ) • v))]
  · show i₂ (c • τ v) = i₂ (c • v)
    rw [hτ2 hv]
    rfl

/-- The data of a swap of summands: a positive diffeomorphism of the complements of two closed
sets. -/
structure IsSummandIso (S S' : ClosedFour) (K : Set S.carrier) (K' : Set S'.carrier)
    (g : S.carrier → S'.carrier) : Prop where
  closed : IsClosed K
  closed' : IsClosed K'
  isLocalDiffeomorphAt : ∀ y ∉ K, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g y
  preservesAt : ∀ y ∉ K, S.orientation.PreservesAt S'.orientation g y
  injOn : InjOn g Kᶜ
  image_eq : g '' Kᶜ = K'ᶜ

variable {K : Set S.carrier} {K' : Set S'.carrier} {g : S.carrier → S'.carrier}

/-- A summand swap carries a ball off the first set to one off the second. -/
theorem IsSummandIso.comp_ball (hg : IsSummandIso S S' K K' g)
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {b : R4 → S.carrier}
    (hbd : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ b) (hbi : Injective b)
    (hbo : (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Reverses S.orientation b)
    (hb : ∀ v, b v ∉ K) :
    IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ (g ∘ b) ∧ Injective (g ∘ b) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Reverses S'.orientation (g ∘ b) :=
  ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hbd v) (hg.isLocalDiffeomorphAt _ (hb v)),
    fun _ _ e => hbi (hg.injOn (hb _) (hb _) e),
    fun v => Manifold.Orientation.PreservesAt.comp (hg.preservesAt _ (hb v)).neg (hbo v)
      ((hg.isLocalDiffeomorphAt _ (hb v)).contMDiffAt.mdifferentiableAt (by simp))
      ((hbd v).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- **Exchanging a summand.**  A positive diffeomorphism off closed sets of two summands gives
one off their images in two sums, the identity on the other summand. -/
theorem exists_summandSwap {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
    (h : BordismB.IsSumData o S Z W i₁ i₂ j₁ j₂) (hg : IsSummandIso S S' K K' g)
    (hi : i₂ 0 ∉ K) :
    ∃ (W' : ClosedFour) (a : R4 → Z.carrier) (b : R4 → S'.carrier) (j₁' : Z.carrier → W'.carrier)
      (j₂' : S'.carrier → W'.carrier) (Θ : W.carrier → W'.carrier) (C : Set S.carrier),
      BordismB.IsSumData o S' Z W' a b j₁' j₂' ∧ b 0 = g (i₂ 0) ∧ IsCompact C ∧ Disjoint C K ∧
      i₂ 0 ∈ C ∧
      (∀ z ∉ j₂ '' K, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ Θ z ∧
        W.orientation.PreservesAt W'.orientation Θ z) ∧
      InjOn Θ (j₂ '' K)ᶜ ∧ Θ '' (j₂ '' K)ᶜ = (j₂' '' K')ᶜ ∧
      ∀ y ∉ C, y ∉ K → Θ (j₂ y) = j₂' (g y) := by
  obtain ⟨c, b, hc, hbd, hbi, hbo, hbK, hbe⟩ := exists_ball_in h hg.closed hi
  have hd := sumData_smul h hc
  obtain ⟨hgd, hgi, hgo⟩ := hg.comp_ball hbd hbi hbo hbK
  obtain ⟨W', j₁', j₂', hd'⟩ := BordismB.exists_isSumData (W := Z) (S := S') hd.left hd.left_inj
    hgd hgi hd.preserves hgo
  set A : R4 → Z.carrier := fun x => i₁ (c⁻¹ • x)
  set B : R4 → S.carrier := fun x => i₂ (c • x)
  have hbB : ∀ v : R4, ‖v‖ < 2 → b v = B v := fun v hv => hbe (mem_ball_zero_iff.2 hv)
  have hsmall : B '' closedBall 0 (1 / 2) = b '' closedBall 0 (1 / 2) :=
    (hbe.mono (closedBall_subset_ball (by norm_num))).image_eq.symm
  have hBK : ∀ v : R4, ‖v‖ < 2 → B v ∉ K := fun v hv => hbB v hv ▸ hbK v
  set C := B '' closedBall 0 (1 / 2) with hC
  have hCK : ∀ {y}, y ∈ C → y ∉ K := by
    rintro _ ⟨v, hv, rfl⟩
    exact hBK v ((mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num))
  have hk₁ : ∀ {x}, x ∉ A '' closedBall 0 (1 / 2) → x ≠ A 0 := fun hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂ : ∀ {y}, y ∉ C → y ≠ B 0 := fun hy e =>
    hy ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂' : ∀ {y}, y ∉ C → y ∉ K → g y ≠ (g ∘ b) 0 := fun hy hyK e =>
    hk₂ hy ((hg.injOn hyK (hbK 0) e).trans (hbB 0 (by simp)))
  have houtA : ∀ {v : R4}, A v ∉ A '' closedBall 0 (1 / 2) →
      ‖EuclideanGeometry.inversion (0 : R4) 1 v‖ < 2 ∧ v ≠ 0 := fun {v} hv => by
    have hv0 : v ≠ 0 := fun e => hv ⟨0, mem_closedBall_self (by norm_num), by rw [e]⟩
    exact ⟨norm_inversion_lt_two hv0 (lt_of_not_ge fun hle =>
      hv ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩), hv0⟩
  have key : ∀ x ∉ A '' closedBall 0 (1 / 2), ∀ y ∉ C, y ∉ K → j₁ x = j₂ y →
      j₁' x = j₂' (g y) := by
    intro x hx y hy _ e
    obtain ⟨v, -, rfl, rfl⟩ := hd.exists_of_eq (hk₁ hx) (hk₂ hy) e
    obtain ⟨hw, hv⟩ := houtA hx
    rw [hd'.glue v hv]
    exact congrArg (fun z => j₂' (g z)) (hbB _ hw)
  have hex : ∀ z, ∃ w, (∀ x ∉ A '' closedBall 0 (1 / 2), j₁ x = z → j₁' x = w) ∧
      ∀ y ∉ C, y ∉ K → j₂ y = z → j₂' (g y) = w := by
    intro z
    by_cases hz : ∃ x ∉ A '' closedBall 0 (1 / 2), j₁ x = z
    · obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨j₁' x, fun a ha e => by rw [hd.inj_left (hk₁ ha) (hk₁ hx) e],
        fun y hy hyK e => (key x hx y hy hyK e.symm).symm⟩
    · rcases HandleCalculus.sumData_exists_outside hd z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact absurd ⟨x, hx, rfl⟩ hz
      · exact ⟨j₂' (g y), fun a ha e => absurd ⟨a, ha, e⟩ hz,
          fun y' hy' _ e => by rw [hd.injOn₂ (hk₂ hy') (hk₂ hy) e]⟩
  choose Θ hΘ₁ hΘ₂ using hex
  have hΘ₁' : ∀ x ∉ A '' closedBall 0 (1 / 2), Θ (j₁ x) = j₁' x := fun x hx =>
    (hΘ₁ _ x hx rfl).symm
  have hΘ₂' : ∀ y ∉ C, y ∉ K → Θ (j₂ y) = j₂' (g y) := fun y hy hyK => (hΘ₂ _ y hy hyK rfl).symm
  -- every point off the image of the set has one of the two kinds of names
  have hname : ∀ z ∉ j₂ '' K, (∃ x ∉ A '' closedBall 0 (1 / 2), j₁ x = z) ∨
      ∃ y, y ∉ C ∧ y ∉ K ∧ j₂ y = z := fun z hz => by
    rcases HandleCalculus.sumData_exists_outside hd z with hx | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr ⟨y, hy, fun hyK => hz ⟨y, hyK, rfl⟩, rfl⟩
  have hCc : IsCompact C := (isCompact_closedBall _ _).image hd.right.contMDiff.continuous
  refine ⟨W', A, g ∘ b, j₁', j₂', Θ, C, hd', ?_, hCc,
    disjoint_left.2 fun y hy => hCK hy, ⟨0, mem_closedBall_self (by norm_num), by simp [B]⟩,
    fun z hz => ?_, ?_, ?_, hΘ₂'⟩
  · show g (b 0) = g (i₂ 0)
    rw [hbB 0 (by simp)]
    simp [B]
  · have ho₁ : IsOpen (A '' closedBall 0 (1 / 2))ᶜ :=
      ((isCompact_closedBall _ _).image hd.left.contMDiff.continuous).isClosed.isOpen_compl
    rcases hname z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, hyK, rfl⟩
    · have hev : Θ ∘ j₁ =ᶠ[𝓝 x] j₁' := eventually_of_mem (ho₁.mem_nhds hx) fun a ha => hΘ₁' a ha
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁' x := hd'.smooth₁ ⟨x, hk₁ hx⟩
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hd.smooth₁ ⟨x, hk₁ hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (hd.preserves₁ x (hk₁ hx))
        ((hd'.preserves₁ x (hk₁ hx)).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((hd.smooth₁ ⟨x, hk₁ hx⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have ho₂ : IsOpen (C ∪ K)ᶜ := (hCc.isClosed.union hg.closed).isOpen_compl
      have hev : Θ ∘ j₂ =ᶠ[𝓝 y] j₂' ∘ g :=
        eventually_of_mem (ho₂.mem_nhds fun h' => h'.elim hy hyK)
          fun a ha => hΘ₂' a (fun h' => ha (Or.inl h')) fun h' => ha (Or.inr h')
      have hg' := hk₂' hy hyK
      have hl₁ := hg.isLocalDiffeomorphAt y hyK
      have hl₂ : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₂' (g y) := hd'.smooth₂ ⟨g y, hg'⟩
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (j₂' ∘ g) y :=
        IsLocalDiffeomorphAt.comp _ _ hl₁ hl₂
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hd.smooth₂ ⟨y, hk₂ hy⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (hd.preserves₂ y (hk₂ hy))
        ((Manifold.Orientation.PreservesAt.comp (hd'.preserves₂ (g y) hg')
          (hg.preservesAt y hyK) (hl₂.contMDiffAt.mdifferentiableAt (by simp))
          (hl₁.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((hd.smooth₂ ⟨y, hk₂ hy⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
  · intro z hz z' hz' e
    have mixed : ∀ x ∉ A '' closedBall 0 (1 / 2), ∀ y, y ∉ C → y ∉ K →
        j₁' x = j₂' (g y) → j₁ x = j₂ y := by
      intro x hx y hy hyK he
      obtain ⟨v, -, rfl, hv⟩ := hd'.exists_of_eq (hk₁ hx) (hk₂' hy hyK) he
      obtain ⟨hw, hv0⟩ := houtA hx
      rw [hd.glue v hv0]
      exact congrArg j₂ ((hg.injOn hyK (hbK _) hv).trans (hbB _ hw)).symm
    rcases hname z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, hyK, rfl⟩ <;>
      rcases hname z' hz' with ⟨x', hx', rfl⟩ | ⟨y', hy', hyK', rfl⟩
    · rw [hΘ₁' x hx, hΘ₁' x' hx'] at e
      rw [hd'.inj_left (hk₁ hx) (hk₁ hx') e]
    · rw [hΘ₁' x hx, hΘ₂' y' hy' hyK'] at e
      exact mixed x hx y' hy' hyK' e
    · rw [hΘ₂' y hy hyK, hΘ₁' x' hx'] at e
      exact (mixed x' hx' y hy hyK e.symm).symm
    · rw [hΘ₂' y hy hyK, hΘ₂' y' hy' hyK'] at e
      rw [hg.injOn hyK hyK' (hd'.injOn₂ (hk₂' hy hyK) (hk₂' hy' hyK') e)]
  · refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨y', hy', hye⟩
      have hy0 : y' ≠ (g ∘ b) 0 := fun e => by
        subst e
        exact (hg.image_eq.subset ⟨_, hbK 0, rfl⟩) hy'
      rcases hname z hz with ⟨x, hx, rfl⟩ | ⟨y, hy, hyK, rfl⟩
      · rw [hΘ₁' x hx] at hye
        obtain ⟨v, -, -, hv⟩ := hd'.exists_of_eq (hk₁ hx) hy0 hye.symm
        exact (hg.image_eq.subset ⟨_, hbK _, rfl⟩) (hv ▸ hy')
      · rw [hΘ₂' y hy hyK] at hye
        exact (hg.image_eq.subset ⟨y, hyK, rfl⟩)
          (hd'.injOn₂ hy0 (hk₂' hy hyK) hye ▸ hy')
    · rcases HandleCalculus.sumData_exists_outside hd' w with ⟨x, hx, rfl⟩ | ⟨y', hy', rfl⟩
      · refine ⟨j₁ x, ?_, hΘ₁' x hx⟩
        rintro ⟨y, hyK, hye⟩
        obtain ⟨v, -, rfl, rfl⟩ := hd.exists_of_eq (hk₁ hx) (hk₂ fun h' => hCK h' hyK) hye.symm
        exact hBK _ (houtA hx).1 hyK
      · obtain ⟨y, hyK, rfl⟩ := hg.image_eq.symm.subset
          (show y' ∈ K'ᶜ from fun h' => hw ⟨y', h', rfl⟩)
        have hy : y ∉ C := fun h' => hy' (by
          rw [hsmall] at h'
          rw [image_comp]
          exact ⟨y, h', rfl⟩)
        refine ⟨j₂ y, ?_, hΘ₂' y hy hyK⟩
        rintro ⟨y₁, hy₁K, hy₁⟩
        exact hyK (hd.injOn₂ (hk₂ fun h' => hCK h' hy₁K) (hk₂ hy) hy₁ ▸ hy₁K)

end HandleCalculus.Wall
