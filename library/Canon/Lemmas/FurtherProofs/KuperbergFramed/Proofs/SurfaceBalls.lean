/-
Balls with centres on a surface are exchanged by isotopies.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ChangeChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FieldFlow

/-!
# Balls with centres on a surface

Two balls in charts which straighten a surface are exchanged by an isotopy which keeps the two sides
of the surface.  The isotopy rests near a given closed set if the centres of the balls can be joined
in the surface off this set.

## Main results

* `FurtherProofs.KuperbergFramed.isSurfaceChart_isotopy`: isotopies carry charts of a surface.
* `FurtherProofs.KuperbergFramed.exists_isotopy_concentricBalls`: balls with one centre.
* `FurtherProofs.KuperbergFramed.exists_isotopy_surfaceBalls`: the isotopy.
-/

open Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {k : M → ℝ}
  {K : Set M} {p : M} {η η' : EuclideanSpace ℝ (Fin 3) → M} {Φ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The isotopies which keep the two sides of a surface and rest near a closed set. -/
private structure IsSideIsotopy (k : M → ℝ) (K : Set M) (Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2
  zero (p : M) : Φ 0 p = p
  sign (t : ℝ) (p : M) : SignType.sign (k (Φ t p)) = SignType.sign (k p)
  rest : ∀ᶠ p in 𝓝ˢ K, ∀ t, Φ t p = p

private theorem IsSideIsotopy.trans (hΦ : IsSideIsotopy k K Φ) (hΨ : IsSideIsotopy k K Ψ) :
    IsSideIsotopy k K fun t => (Φ t).trans (Ψ t) where
  contMDiff := hΨ.contMDiff.comp (contMDiff_fst.prodMk hΦ.contMDiff)
  zero p := (congrArg (Ψ 0) (hΦ.zero p)).trans (hΨ.zero p)
  sign t p := (hΨ.sign t _).trans (hΦ.sign t p)
  rest := by
    filter_upwards [hΦ.rest, hΨ.rest] with p h1 h2 t
    exact (congrArg (Ψ t) (h1 t)).trans (h2 t)

/-- The image of a chart stays off the closed set. -/
private theorem IsSideIsotopy.disjoint_range (hΦ : IsSideIsotopy k K Φ)
    (h : Disjoint (range η) K) (t : ℝ) : Disjoint (range fun v => Φ t (η v)) K := by
  refine disjoint_left.2 ?_
  rintro _ ⟨v, rfl⟩ hv
  have h1 : Φ t (η v) = η v := (Φ t).injective (hΦ.rest.self_of_nhdsSet _ hv t)
  exact disjoint_left.1 h (mem_range_self v) (h1 ▸ hv)

/-- **An isotopy which keeps the two sides of a surface carries charts of the surface.** -/
theorem isSurfaceChart_isotopy [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hη : IsSurfaceChart o k η)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (hΦ0 : ∀ p, Φ 0 p = p) {t : ℝ} (h : ∀ p, SignType.sign (k (Φ t p)) = SignType.sign (k p)) :
    IsSurfaceChart o k fun v => Φ t (η v) :=
  ⟨(Φ t).contMDiff.comp hη.1, (Φ t).injective.comp hη.2.1, fun v =>
    Manifold.Orientation.PreservesAt.comp
      (o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0) t (η v)) (hη.2.2.1 v)
      ((Φ t).contMDiff.mdifferentiableAt (by simp)) (hη.1.mdifferentiableAt (by simp)),
    fun v => (h _).trans (hη.2.2.2 v)⟩

variable [T2Space M]

/-- An isotopy which is supported in a compact set off `K` rests near `K`. -/
private theorem eventually_rest {C : Set M} (hC : IsCompact C) (hCK : Disjoint C K)
    (h : ∀ t, ∀ p ∉ C, Φ t p = p) : ∀ᶠ p in 𝓝ˢ K, ∀ t, Φ t p = p :=
  mem_of_superset (hC.isClosed.isOpen_compl.mem_nhdsSet.2 hCK.subset_compl_left)
    fun p hp t => h t p hp

variable [IsManifold (𝓡 3) ∞ M]

private theorem IsSideIsotopy.symm (hΦ : IsSideIsotopy k K Φ) :
    IsSideIsotopy k K fun t => (Φ t).symm where
  contMDiff _ := contMDiffAt_symm_family hΦ.contMDiff BoundarylessManifold.isInteriorPoint
  zero p := (Φ 0).injective (((Φ 0).apply_symm_apply p).trans (hΦ.zero p).symm)
  sign t p := by rw [← hΦ.sign t, (Φ t).apply_symm_apply]
  rest := hΦ.rest.mono fun p h t => (Φ t).injective (((Φ t).apply_symm_apply p).trans (h t).symm)

/-- A point of a surface is moved to every nearby one by an isotopy. -/
private theorem eventually_exists_isotopy (o : Manifold.Orientation (𝓡 3) M)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hp : k p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0)
    (hK : IsClosed K) (hpK : p ∉ K) :
    ∀ᶠ q in 𝓝 p, k q = 0 → ∃ Φ, IsSideIsotopy k K Φ ∧ Φ 1 p = q := by
  obtain ⟨χ, ⟨hs, hi, ho, hsign⟩, rfl⟩ := exists_isSurfaceChart o hk hp hreg
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := ho.isLocalDiffeomorph hs
  obtain ⟨r, hr, hrK⟩ := nhds_basis_closedBall.mem_iff.1
    (hs.continuous.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hpK))
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  filter_upwards [hloc.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 (half_pos hr))]
  rintro _ ⟨v, hv, rfl⟩ hkv
  have hv2 : v 2 = 0 := by rw [← sign_eq_zero_iff, ← hsign, hkv, sign_zero]
  obtain ⟨g, hg, hg0, hadd, hd, hfix, hcurve⟩ := SmallFacts.exists_fieldFlow
    (V := fun x => f x • v) (f.contDiff.smul contDiff_const) f.hasCompactSupport.smul_right
  have hg2 (t : ℝ) (x) : g t x 2 = x 2 := by
    have h (s : ℝ) : HasDerivAt (fun s => g s x 2) 0 s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (hd x s)).congr_deriv (by simp [hv2])
    exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv)
      t 0).trans (by rw [hg0])
  have hg1 : g 1 0 = v := by
    have h := hcurve (fun s => s • v) 1 zero_le_one fun s hs =>
      ((hasDerivAt_id s).smul_const v).congr_deriv ?_
    · simpa using h
    · rw [f.one_of_mem_closedBall]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans (mem_closedBall_zero_iff.1 hv)
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  obtain ⟨Φ, hΦ, hΦ0, hΦχ, hΦC⟩ := exists_diffeomorph_family_implant hi hloc
    (isCompact_closedBall 0 r) (k := fun t x => g t x) (l := fun t x => g (-t) x) hm
    (hm.comp (contMDiff_fst.neg.prodMk contMDiff_snd)) (fun t x => by rw [← hadd]; simp [hg0])
    (fun t x => by rw [← hadd]; simp [hg0]) hg0 fun t x hx => hfix t x fun h => hx
      (f.tsupport_eq ▸ tsupport_smul_subset_left _ _ h)
  refine ⟨Φ, ⟨hΦ, hΦ0, fun t x => ?_, eventually_rest ((isCompact_closedBall 0 r).image
    hs.continuous) (disjoint_left.2 (forall_mem_image.2 hrK)) hΦC⟩,
    (hΦχ 1 0).trans (congrArg χ hg1)⟩
  by_cases hx : x ∈ range χ
  · obtain ⟨w, rfl⟩ := hx
    rw [hΦχ, hsign, hsign, hg2]
  · rw [hΦC t x fun h => hx (image_subset_range _ _ h)]

/-- The contraction of a ball in a chart of a surface keeps the sides of the surface. -/
private theorem exists_isSideIsotopy_smul {o : Manifold.Orientation (𝓡 3) M}
    (hη : IsSurfaceChart o k η) {c r R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hηK : Disjoint (η '' closedBall 0 R) K) :
    ∃ Φ, IsSideIsotopy k K Φ ∧ (∀ t, Φ t (η 0) = η 0) ∧
      ∀ v, ‖v‖ ≤ r → Φ 1 (η v) = η (c • v) := by
  obtain ⟨Φ, hΦ, hΦ0, hfix, hray, hin⟩ :=
    exists_chartShrink (hη.2.2.1.isLocalDiffeomorph hη.1) hη.2.1 hc hc1 hr hrR
  refine ⟨Φ, ⟨hΦ, hΦ0, fun t p => ?_, eventually_rest ((isCompact_closedBall 0 R).image
    hη.1.continuous) hηK hfix⟩, fun t => ?_, hin⟩
  · by_cases hp : p ∈ range η
    · obtain ⟨q, rfl⟩ := hp
      obtain ⟨a, ha, haq⟩ := hray t q
      rw [haq, hη.2.2.2, hη.2.2.2, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
    · rw [hfix t p fun h => hp (image_subset_range _ _ h)]
  · obtain ⟨a, -, h⟩ := hray t 0
    rwa [smul_zero] at h

/-- **Two balls with one centre on a surface** are exchanged by an isotopy which keeps the two
sides, the centre and the points near a closed set. -/
theorem exists_isotopy_concentricBalls {o : Manifold.Orientation (𝓡 3) M}
    (hη : IsSurfaceChart o k η) (hη' : IsSurfaceChart o k η') (h0 : η' 0 = η 0) (hK : IsClosed K)
    (hηK : Disjoint (η '' closedBall 0 1) K) (hηK' : Disjoint (η' '' closedBall 0 1) K) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p)) ∧
      (∀ᶠ p in 𝓝ˢ K, ∀ t, Φ t p = p) ∧ (∀ t, Φ t (η 0) = η 0) ∧
      ∀ᶠ v in 𝓝ˢ (closedBall 0 1), Φ 1 (η v) = η' v := by
  -- larger balls off the closed set
  obtain ⟨R, hR, hηR, hηR'⟩ : ∃ R > 1, Disjoint (η '' closedBall 0 R) K ∧
      Disjoint (η' '' closedBall 0 R) K := by
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      |>.exists_cthickening_subset_open ((hK.isOpen_compl.preimage hη.1.continuous).inter
        (hK.isOpen_compl.preimage hη'.1.continuous)) fun v hv =>
          ⟨disjoint_left.1 hηK (mem_image_of_mem η hv),
            disjoint_left.1 hηK' (mem_image_of_mem η' hv)⟩
    rw [cthickening_closedBall hδ.le zero_le_one] at h
    exact ⟨δ + 1, by linarith, disjoint_left.2 (forall_mem_image.2 fun v hv => (h hv).1),
      disjoint_left.2 (forall_mem_image.2 fun v hv => (h hv).2)⟩
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hr0 : 0 < r := one_pos.trans hr
  have hR0 : 0 < R := one_pos.trans hR
  -- the charts near the centre
  obtain ⟨Ψ, hΨ, hΨ0, hΨc, hΨfix, hΨs, he⟩ := exists_isotopy_of_surfaceCharts
    (isSurfaceChart_comp_smul hη hR0) (isSurfaceChart_comp_smul hη' hR0) (by simpa using h0)
  simp only [smul_zero] at hΨc
  have hΨ' : IsSideIsotopy k K Ψ := by
    refine ⟨hΨ, hΨ0, hΨs, eventually_rest ((isCompact_closedBall 0 R).image hη.1.continuous) hηR
      fun t p hp => hΨfix t p ?_⟩
    rintro ⟨v, hv, rfl⟩
    refine hp (mem_image_of_mem η (mem_closedBall_zero_iff.2 ?_))
    rw [norm_smul, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_right hR0.le (mem_ball_zero_iff.1 hv).le
  -- the balls
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 he
  have hc : 0 < min 1 (R * (ε / (2 * r))) := lt_min one_pos (by positivity)
  obtain ⟨D, hD, hDc, hDη⟩ := exists_isSideIsotopy_smul hη hc (min_le_left _ _) hr0 hrR hηR
  obtain ⟨D', hD', hDc', hDη'⟩ := exists_isSideIsotopy_smul hη' hc (min_le_left _ _) hr0 hrR hηR'
  set c := min 1 (R * (ε / (2 * r)))
  have h := (hD.trans hΨ').trans hD'.symm
  refine ⟨_, h.contMDiff, h.zero, h.sign, h.rest, fun t => ?_, ?_⟩
  · change (D' t).symm (Ψ t (D t (η 0))) = η 0
    rw [hDc, hΨc, ← h0]
    exact (D' t).injective (((D' t).apply_symm_apply _).trans (hDc' t).symm)
  · filter_upwards [isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball hr)] with v hv
    have hv' := (mem_ball_zero_iff.1 hv).le
    change (D' 1).symm (Ψ 1 (D 1 (η v))) = η' v
    have e := hball ((R⁻¹ * c) • v) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R⁻¹ * c * ‖v‖ ≤ R⁻¹ * (R * (ε / (2 * r))) * r :=
            mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hv'
              (norm_nonneg v) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε)
    rw [smul_smul, mul_inv_cancel_left₀ hR0.ne'] at e
    rw [hDη v hv', ← e, ← hDη' v hv', Diffeomorph.symm_apply_apply]

/-- **Two balls with centres on a surface** are exchanged by an isotopy which keeps the two sides
and the points near a closed set, if their centres can be joined in the surface off this set. -/
theorem exists_isotopy_surfaceBalls {o : Manifold.Orientation (𝓡 3) M}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0) (hη : IsSurfaceChart o k η)
    (hη' : IsSurfaceChart o k η') (hK : IsClosed K) (hηK : Disjoint (range η) K)
    (hηK' : Disjoint (range η') K)
    (hcomp : η' 0 ∈ connectedComponentIn ({p | k p = 0} \ K) (η 0)) :
    ∃ Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p)) ∧
      (∀ᶠ p in 𝓝ˢ K, ∀ t, Φ t p = p) ∧ ∀ᶠ v in 𝓝ˢ (closedBall 0 1), Φ 1 (η v) = η' v := by
  -- the centres
  obtain ⟨Φ, hΦ, hΦ1⟩ : ∃ Φ, IsSideIsotopy k K Φ ∧ Φ 1 (η 0) = η' 0 := by
    refine isPreconnected_connectedComponentIn.induction₂
      (fun x y => ∃ Φ, IsSideIsotopy k K Φ ∧ Φ 1 x = y) (fun x hx => ?_) ?_ ?_
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hcomp⟩)) hcomp
    · obtain ⟨hx0, hxK⟩ := connectedComponentIn_subset _ _ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_exists_isotopy o hk hx0 (hkreg x hx0) hK hxK)] with y hy h
      exact h (connectedComponentIn_subset _ _ hy).1
    · rintro x y z - - - ⟨Φ, hΦ, rfl⟩ ⟨Ψ, hΨ, rfl⟩
      exact ⟨_, hΦ.trans hΨ, rfl⟩
    · rintro x y - - ⟨Φ, hΦ, rfl⟩
      exact ⟨_, hΦ.symm, (Φ 1).symm_apply_apply x⟩
  -- the charts near the centres
  have h1 := isSurfaceChart_isotopy hη hΦ.contMDiff hΦ.zero (hΦ.sign 1)
  have h1K := hΦ.disjoint_range hηK 1
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨK, -, hΨη⟩ := exists_isotopy_concentricBalls h1 hη' hΦ1.symm hK
    (h1K.mono_left (image_subset_range _ _)) (hηK'.mono_left (image_subset_range _ _))
  have h := hΦ.trans ⟨hΨ, hΨ0, hΨs, hΨK⟩
  exact ⟨_, h.contMDiff, h.zero, h.sign, h.rest, hΨη⟩

end FurtherProofs.KuperbergFramed
