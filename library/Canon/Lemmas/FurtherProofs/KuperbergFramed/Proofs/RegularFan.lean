/-
A fan which agrees with given charts near two points of the surface.
-/
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ChangeChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.DilatedFan

/-!
# Fans in given charts

A chart which straightens the surface is carried to a fan near a point of the boundary plane by an
isotopy which keeps the surface.  So a fan may be assumed to agree with given charts near two points
of the surface.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.exists_regular`: the fan.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan fanInversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The inversion of the half space preserves orientation. -/
theorem preservesAt_fanInversion {v : VecThree} (hv : v ≠ 0) :
    (Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3) fanInversion v := by
  let R := (Submodule.span ℝ {(EuclideanSpace.single 0 1 : VecThree)})ᗮ.reflection
  have h1 : fanInversion = R ∘ EuclideanGeometry.inversion 0 1 := by
    funext w
    ext i
    fin_cases i <;> simp [fanInversion, R, EuclideanGeometry.inversion,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left]
    ring
  rw [h1]
  have h2 := (Orientation.euclidean_reverses_reflection (EuclideanSpace.single (0 : Fin 3) 1)
    (by simp) (EuclideanGeometry.inversion 0 1 v)).neg
  rw [Orientation.neg_neg] at h2
  exact h2.comp (Orientation.preservesAt_neg_inversion _ hv)
    (R.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt) (mdifferentiableAt_inversion hv)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ κ κ' : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A germ of a chart is stretched to a given chart** by isotopies which keep the surface and rest
off a neighbourhood of the unit ball of the chart. -/
theorem eventually_exists_isotopy [T2Space M] (hκ : IsSurfaceChart o h κ) {U : Set VecThree}
    (hU : IsOpen U) (hU0 : 0 ∈ U) (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ κ' U)
    (ho : (Orientation.euclidean 3).PreservesAt o κ' 0)
    (hh : ∀ v ∈ U, SignType.sign (h (κ' v)) = SignType.sign (v 2)) (h0 : κ' 0 = κ 0) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧ (∀ p, Φ 0 p = p) ∧
        (∀ t, ∀ p ∉ κ '' closedBall 0 (1 + η), Φ t p = p) ∧
        (∀ t p, SignType.sign (h (Φ t p)) = SignType.sign (h p)) ∧
        ∀ v, ‖v‖ ≤ 1 → Φ 1 (κ' (r • v)) = κ v := by
  obtain ⟨Ψ, hΨ, hΨ0, -, hfix, hside, he⟩ := exists_isotopy_of_germ hκ hU hU0 hs ho hh h0
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 he
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hρ hη) one_pos)] with r ⟨hr, hr'⟩
  obtain ⟨⟨hrρ, hrη⟩, hr1⟩ : (r < ρ ∧ r < η) ∧ r < 1 := by simpa using hr'
  have hE := isSurfaceChart_comp_smul hκ hr
  obtain ⟨D, hD⟩ := exists_isDilation (hE.2.2.1.isLocalDiffeomorph hE.1) hE.2.1
    ((one_le_inv₀ hr).2 hr1.le)
  have hsymm {t : ℝ} {x y : M} (e : Ψ t x = y) : (Ψ t).symm y = x := by
    rw [← e, Diffeomorph.symm_apply_apply]
  refine ⟨fun t => (Ψ t).symm.trans (D t), hD.contMDiff.comp (contMDiff_fst.prodMk fun q =>
    contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint), fun p => ?_, fun t p hp => ?_,
    fun t p => ?_, fun v hv => ?_⟩
  · exact (hD.zero _).trans (hsymm (hΨ0 p))
  · have h1 : (Ψ t).symm p = p := hsymm (hfix t p fun h1 => hp (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) h1))
    refine (congrArg (D t) h1).trans (hD.eq_self t ?_)
    rintro ⟨q, hq, e⟩
    refine hp ⟨r • q, ?_, e⟩
    rw [mem_closedBall_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h2 := mul_le_mul_of_nonneg_left hq hr.le
    rw [mul_add, mul_inv_cancel₀ hr.ne', mul_one] at h2
    linarith
  · have h1 := hside t ((Ψ t).symm p)
    rw [Diffeomorph.apply_symm_apply] at h1
    exact (hD.sign_apply hE.2.2.2 t _).trans h1.symm
  · have h1 : (Ψ 1).symm (κ' (r • v)) = κ (r • v) := by
      refine hsymm (hball _ (mem_ball_zero_iff.2 ?_)).symm
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hv).trans_lt hrρ
    refine (congrArg (D 1) h1).trans ((hD.apply_eq (by simp) hv).trans (congrArg κ ?_))
    rw [one_pow, one_mul, add_sub_cancel, smul_inv_smul₀ hr.ne']

/-- **Near a point of the boundary plane a fan is a germ of a chart** which straightens the
surface. -/
theorem surfaceGerm_fanInversion (hχ : IsSurfaceChart o h χ) {x : VecThree} (hx : x ≠ 0)
    (hx2 : x 2 = 0) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun v => χ (fanInversion (x + v))) (ball 0 ‖x‖) ∧
      (Orientation.euclidean 3).PreservesAt o (fun v => χ (fanInversion (x + v))) 0 ∧
      ∀ v ∈ ball 0 ‖x‖, SignType.sign (h (χ (fanInversion (x + v)))) = SignType.sign (v 2) := by
  have h0 (v : VecThree) (hv : v ∈ ball 0 ‖x‖) : x + v ≠ 0 := fun e => by
    rw [mem_ball_zero_iff, ← norm_neg, ← eq_neg_of_add_eq_zero_left e] at hv
    exact hv.false
  have hs : ContDiff ℝ ∞ fun v : VecThree => x + v := contDiff_const.add contDiff_id
  have hx0 : (0 : VecThree) ∈ ball 0 ‖x‖ := mem_ball_self (norm_pos_iff.2 hx)
  have hi (v : VecThree) (hv : v ∈ ball 0 ‖x‖) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun v => fanInversion (x + v)) v :=
    ((contDiffAt_fanInversion (h0 v hv)).comp v hs.contDiffAt).contMDiffAt
  refine ⟨fun v hv => (hχ.1.contMDiffAt.comp v (hi v hv)).contMDiffWithinAt, ?_, fun v hv => ?_⟩
  · exact (hχ.2.2.1 _).comp ((preservesAt_fanInversion (h0 0 hx0)).comp
      (Orientation.euclidean_preserves_add_left x 0)
      ((contDiffAt_fanInversion (h0 0 hx0)).contMDiffAt.mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp))) (hχ.1.mdifferentiableAt (by simp))
      ((hi 0 hx0).mdifferentiableAt (by simp))
  · rw [hχ.2.2.2, fanInversion_apply_two, PiLp.add_apply, hx2, zero_add, sign_mul,
      sign_pos (inv_pos.2 (pow_pos (norm_pos_iff.2 (h0 v hv)) 2)), one_mul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A closed set off the unit ball of a chart is off a larger ball. -/
theorem exists_disjoint_closedBall (hκ : Continuous κ) {A : Set M} (hA : IsClosed A)
    (h1 : Disjoint (κ '' closedBall 0 1) A) : ∃ η > 0, Disjoint (κ '' closedBall 0 (1 + η)) A := by
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall (0 : VecThree) 1).exists_cthickening_subset_open
    (hA.isOpen_compl.preimage hκ) fun v hv => disjoint_left.1 h1 (mem_image_of_mem κ hv)
  rw [cthickening_closedBall hη.le zero_le_one, add_comm] at hsub
  refine ⟨η, hη, disjoint_left.2 ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hsub hv

/-- **The fan agrees with given charts near two points of the surface**, after a homotopy of the
framing. -/
theorem HasLooseFan.exists_regular [T2Space M] (hF : HasLooseFan o h σ γ χ F)
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hγc : ∀ j, Continuous (γ j)) (hγ : ∀ v j z, χ v ≠ γ j z) {κ : Fin 2 → VecThree → M}
    (hκ : ∀ i, IsSurfaceChart o h (κ i)) (h0 : ∀ i, κ i 0 ∈ range χ)
    (hκχ : ∀ i, Disjoint (κ i '' closedBall 0 1) (χ '' closedBall 0 1))
    (hκγ : ∀ i j, Disjoint (κ i '' closedBall 0 1) (range (γ j)))
    (hκκ : Disjoint (κ 0 '' closedBall 0 1) (κ 1 '' closedBall 0 1)) :
    ∃ (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (Θ : VecThree → M)
      (x : Fin 2 → VecThree) (r : ℝ), 0 < r ∧ IsSideHomotopic o h σ γ χ F G ∧
      IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ ∧
      ∀ i, x i 2 = 0 ∧ ∀ v, ‖v‖ ≤ 1 → 0 ≤ σ * v 2 → Θ (x i + r • v) = κ i v := by
  have hE := isSurfaceChart_comp_add hχ (c := !₂[0, σ / 2, 0]) rfl
  -- the points of the boundary plane
  have hu (i : Fin 2) : ∃ u : VecThree, u ≠ 0 ∧ u 2 = 0 ∧ χ (!₂[0, σ / 2, 0] + u) = κ i 0 := by
    obtain ⟨v, hv⟩ := h0 i
    refine ⟨v - !₂[0, σ / 2, 0], fun h1 => ?_, ?_, by rw [add_sub_cancel, hv]⟩
    · refine disjoint_left.1 (hκχ i) ⟨0, by simp, hv.symm⟩ ⟨v, mem_closedBall_zero_iff.2
        (norm_le_one_of_mem_startBall hσ ?_), rfl⟩
      rw [sub_eq_zero.1 h1]
      exact mem_closedBall_self (by norm_num)
    · have h1 := hχ.2.2.2 v
      rw [hv, (hκ i).2.2.2, PiLp.zero_apply, sign_zero, eq_comm, sign_eq_zero_iff] at h1
      simpa using h1
  choose u hu0 hu2 huE using hu
  have hx0 (i : Fin 2) : fanInversion (u i) ≠ 0 := fun h1 => hu0 i (by
    rw [← (fanInversion_fanInversion (hu0 i)).2, h1]
    simp [fanInversion])
  have hx2 (i : Fin 2) : fanInversion (u i) 2 = 0 := by
    rw [fanInversion_apply_two, hu2, mul_zero]
  obtain ⟨G, Θ, hFG, hΘ, hΘE⟩ := hF.exists_dilated hσ hh hreg hχ hγ (2 * (‖u 0‖ + ‖u 1‖))
  have hΘκ (i : Fin 2) {v : VecThree} (hv : ‖v‖ ≤ ‖fanInversion (u i)‖ / 2) (hv2 : 0 ≤ σ * v 2) :
      Θ (fanInversion (u i) + v) =
        χ (!₂[0, σ / 2, 0] + fanInversion (fanInversion (u i) + v)) := by
    refine hΘE _ (by rwa [PiLp.add_apply, hx2, zero_add]) ?_
    have h1 : ‖u i‖ * ‖fanInversion (u i)‖ = 1 := by
      rw [(fanInversion_fanInversion (hu0 i)).1, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hu0 i))]
    have h2 : ‖u i‖ ≤ ‖u 0‖ + ‖u 1‖ := by fin_cases i <;> simp
    have h3 : ‖fanInversion (u i)‖ / 2 ≤ ‖fanInversion (u i) + v‖ := by
      linarith [norm_sub_le_norm_add (fanInversion (u i)) v]
    nlinarith [norm_nonneg (u i), norm_nonneg (fanInversion (u i) + v)]
  -- the supports of the isotopies
  set B : Set M := χ '' closedBall 0 1 ∪ ⋃ j, range (γ j)
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hχ.1.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (hγc j)).isClosed)
  have hκB (i : Fin 2) : Disjoint (κ i '' closedBall 0 1) B :=
    disjoint_union_right.2 ⟨hκχ i, disjoint_iUnion_right.2 (hκγ i)⟩
  have hcl (i : Fin 2) (ρ : ℝ) : IsClosed (κ i '' closedBall 0 ρ) :=
    ((isCompact_closedBall _ _).image (hκ i).1.continuous).isClosed
  obtain ⟨η₀, hη₀, hd₀⟩ := exists_disjoint_closedBall (hκ 0).1.continuous (hB.union (hcl 1 1))
    (disjoint_union_right.2 ⟨hκB 0, hκκ⟩)
  rw [disjoint_union_right] at hd₀
  obtain ⟨η₁, hη₁, hd₁⟩ := exists_disjoint_closedBall (hκ 1).1.continuous
    (hB.union (hcl 0 (1 + η₀))) (disjoint_union_right.2 ⟨hκB 1, hd₀.2.symm⟩)
  rw [disjoint_union_right] at hd₁
  -- the isotopies
  have hiso (i : Fin 2) {η : ℝ} (hη : 0 < η) := by
    obtain ⟨h1, h2, h3⟩ := surfaceGerm_fanInversion hE (hx0 i) (hx2 i)
    exact eventually_exists_isotopy (hκ i) isOpen_ball (mem_ball_self (norm_pos_iff.2 (hx0 i))) h1
      h2 h3 (by rw [add_zero, (fanInversion_fanInversion (hu0 i)).2, huE]) hη
  have hsmall (i : Fin 2) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ ‖fanInversion (u i)‖ / 2 :=
    nhdsWithin_le_nhds (ge_mem_nhds (half_pos (norm_pos_iff.2 (hx0 i))))
  obtain ⟨r, ⟨Φ₀, h₀, h₀0, h₀fix, h₀s, h₀κ⟩, ⟨Φ₁, h₁, h₁0, h₁fix, h₁s, h₁κ⟩, hr₀, hr₁, hr⟩ :=
    ((hiso 0 hη₀).and ((hiso 1 hη₁).and ((hsmall 0).and ((hsmall 1).and
      eventually_mem_nhdsWithin)))).exists
  have hr : 0 < r := hr
  set Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun t => (Φ₁ t).trans (Φ₀ t)
  have hΦB : ∀ᶠ p in 𝓝ˢ B, ∀ t, Φ t p = p := by
    have h2 : IsOpen ((κ 0 '' closedBall 0 (1 + η₀))ᶜ ∩ (κ 1 '' closedBall 0 (1 + η₁))ᶜ) :=
      (hcl 0 _).isOpen_compl.inter (hcl 1 _).isOpen_compl
    filter_upwards [h2.mem_nhdsSet.2 fun p hp =>
      ⟨disjoint_right.1 hd₀.1 hp, disjoint_right.1 hd₁.1 hp⟩] with p hp t
    exact (congrArg (Φ₀ t) (h₁fix t p hp.2)).trans (h₀fix t p hp.1)
  have hside (t : ℝ) (p : M) := side_iff_of_sign_eq (h := h) (φ := Φ t) (p := p)
    ((h₀s t _).trans (h₁s t p))
  have hball {v : VecThree} (hv : v ∈ startBall σ) : χ v ∈ B :=
    .inl (mem_image_of_mem χ (mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ hv)))
  have hcirc (j : Fin g) (z : Circle) : γ j z ∈ B := .inr (mem_iUnion.2 ⟨j, z, rfl⟩)
  have hZ : sideZeros γ χ σ ⊆ B := by
    rintro _ (⟨j, rfl⟩ | ⟨v, hv, rfl⟩)
    exacts [hcirc j 1, hball hv]
  obtain ⟨δ, hδ, hG, hp⟩ : ∃ δ > 0, IsFraming o G ∧ IsSidePinned h σ γ χ δ G := by
    obtain ⟨δ, hδ, K, -, -, rfl, hK⟩ := hFG
    exact ⟨δ, hδ, hK 1⟩
  have hrv {v : VecThree} (hv : ‖v‖ ≤ 1) : ‖r • v‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv
  have hrσ {v : VecThree} (hv : 0 ≤ σ * v 2) : 0 ≤ σ * (r • v) 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg hr.le hv
  refine ⟨mapFraming (Φ 1) (by simp) G, Φ 1 ∘ Θ, fun i => fanInversion (u i), r, hr,
    hFG.trans (isSideHomotopic_isotopy hG hδ hp hγc hh hreg (h₀.comp (contMDiff_fst.prodMk h₁))
      (fun p => (congrArg (Φ₀ 0) (h₁0 p)).trans (h₀0 p)) hside
      (hΦB.filter_mono (nhdsSet_mono hZ))), isFan_carried hσ hΘ (Φ 1)
        (fun j z => hΦB.self_of_nhdsSet _ (hcirc j z) 1) (hside 1)
        (fun v hv => hΦB.self_of_nhdsSet _ (hball hv) 1), Fin.forall_fin_two.2
          ⟨⟨hx2 0, fun v hv hv2 => ?_⟩, ⟨hx2 1, fun v hv hv2 => ?_⟩⟩⟩
  · have h1 := h₀κ v hv
    refine (congrArg (Φ 1) (hΘκ 0 ((hrv hv).trans hr₀) (hrσ hv2))).trans ((congrArg (Φ₀ 1)
      (h₁fix 1 _ fun h2 => disjoint_left.1 hd₁.2 h2 ?_)).trans h1)
    by_contra h3
    rw [h₀fix 1 _ h3] at h1
    exact h3 ⟨v, mem_closedBall_zero_iff.2 (hv.trans (by linarith)), h1.symm⟩
  · exact (congrArg (Φ 1) (hΘκ 1 ((hrv hv).trans hr₁) (hrσ hv2))).trans ((congrArg (Φ₀ 1)
      (h₁κ v hv)).trans (h₀fix 1 _ (disjoint_right.1 hd₀.2
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv)))))

end FurtherProofs.KuperbergFramed

end
