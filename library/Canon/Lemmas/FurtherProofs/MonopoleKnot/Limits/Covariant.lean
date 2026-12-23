/-
The covariant derivatives of the spinors of pairs and the speed of pairs on necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Charge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Weitzenbock

/-!
# Covariant derivatives and the energy

On a compact part of a four-manifold the energy, the spinor and the left side of the Seiberg-Witten
equations bound the covariant derivative of the spinor.  On a neck they bound the speed of the
slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_integral_covariant_le`: compact parts.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_integral_gaugeVelocity_le`: necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (direction spinorSMul)

section Path

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The covariant derivative of the spinor of a path in the direction of the line. -/
private theorem covariant_toPath_zero {c : ℝ → Y → ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) (p : ℝ × Y) :
    (cylinderSpinors he hu h0).covariant (fun q => (toPath he hu h0 c z q).fst)
      (fun q => (toPath he hu h0 c z q).snd) 0 p =
        toSpinor he hu h0 (timeDeriv 1 z p.1 + orbitDirection he u (z p.1) (c p.1)).2 p.2 := by
  obtain ⟨r, -, h⟩ := exists_toSpinor_eq he hu h0 p.2
  have h1 : (cylinderSpinors he hu h0).plus.IsDiffAt (fun q => (toPath he hu h0 c z q).snd) p :=
    (MetricBundle.isDiffAt_prod.1 (((isSmooth_toPath he hu h0).2 hz).isDiffAt p)).2
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (z p.1).2 p.2 :=
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz
  have h2 : (cylinderSpinors he hu h0).plus.deriv 0 (fun q => (toPath he hu h0 c z q).snd) p =
      deriv (fun t => (z t).2 p.2) p.1 * r := by
    refine (MetricBundle.cylinder_deriv_zero h1).trans ?_
    have h3 : DifferentiableAt ℝ (fun t => (z t).2 p.2) p.1 :=
      ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) p.1
    refine (congrArg (fun f => deriv f p.1) (funext fun t => h (z t).2)).trans ?_
    exact deriv_mul_const h3 _
  have h4 : phase Complex.I (toPath he hu h0 c z p).snd =
      spinorSMul (direction he u p.2) Complex.I ((z p.1).2 p.2) * r :=
    (phase_toSpinor he hu h0 Complex.I).trans (h _)
  refine Eq.trans ?_ (h _).symm
  rw [SpincBundle.covariant, h2, h4, timeDeriv_one]
  exact ((add_mul _ _ _).trans (congrArg _ (smul_mul_assoc _ _ _))).symm

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}

/-- The curvature of a bundle is bounded on a compact set. -/
private theorem exists_norm_curvatureMap_le_of_isCompact {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) {K : Set M}
    (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ i j p, ‖F.curvatureMap i j x p‖ ≤ C * ‖p‖ := by
  have h0 {C C' : ℝ} (h : C ≤ C') {x : M} (hx : ∀ i j p, ‖F.curvatureMap i j x p‖ ≤ C * ‖p‖)
      (i j p) : ‖F.curvatureMap i j x p‖ ≤ C' * ‖p‖ :=
    (hx i j p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg p))
  refine hK.induction_on (p := fun s => ∃ C, 0 ≤ C ∧ ∀ x ∈ s, ∀ i j p,
    ‖F.curvatureMap i j x p‖ ≤ C * ‖p‖) ⟨0, by simp⟩
    (fun s t hst ⟨C, h, hC⟩ => ⟨C, h, fun x hx => hC x (hst hx)⟩)
    (fun s t ⟨C, h, hC⟩ ⟨C', _, hC'⟩ => ⟨max C C', le_max_of_le_left h, fun x hx => hx.elim
      (fun hx => h0 (le_max_left _ _) (hC x hx)) fun hx => h0 (le_max_right _ _) (hC' x hx)⟩)
    fun x _ => ?_
  obtain ⟨C, hC⟩ := exists_norm_curvatureMap_le F x
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, |C|, abs_nonneg C, fun y hy => h0 (le_abs_self C) hy⟩

namespace SpincBundle

variable {S : SpincBundle T} {v : M → PairSpace}

/-- The bound for the energy of a pair, its spinor and the left side of the equations. -/
private theorem continuous_density (hv : S.pairs.IsSmooth v) :
    Continuous fun x => 1 + ‖S.equation v x‖ ^ 2 + S.energyDensity (fun y => (v y).fst) x +
      ‖(v x).snd‖ ^ 4 := by
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hv
  have h1 := continuous_energyDensity (S := S) ha
  have h2 := (S.isSmooth_equation hv).continuous_norm
  have h3 := hφ.continuous_norm
  fun_prop

/-- **The speed on a neck** is given by the curvature and the covariant derivative of the spinor in
the direction of the time. -/
theorem Neck.gaugeVelocity_apply (N : S.Neck) (hv : S.pairs.IsSmooth v) {t : ℝ} (ht : t ∈ N.times)
    (y : N.datum.Slice) :
    let g := gaugeVelocity N.datum.isLocalFrameOn N.datum.field (fun t y => 2 * N.time v t y)
      (N.slice v) t
    (∀ i, g.1 y i = 2 * S.curvature (fun x => (v x).fst) 0 i.succ (N.map (t, y))) ∧
      ‖g.2 y‖ = ‖S.covariant (fun x => (v x).fst) (fun x => (v x).snd) 0 (N.map (t, y))‖ := by
  intro g
  have : Nonempty N.datum.Slice := ⟨y⟩
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  have hg : g = timeDeriv 1 z t + orbitDirection he N.datum.field (z t) (c t) := by
    have h1 : timeDeriv 1 (N.slice v) t = timeDeriv 1 z t := by
      rw [timeDeriv_one, timeDeriv_one]
      exact Prod.ext (funext fun y => EventuallyEq.deriv_eq
        (hcz.mono fun s hs => congrArg (fun w => w.1 y) hs.2.symm)) (funext fun y =>
          EventuallyEq.deriv_eq (hcz.mono fun s hs => congrArg (fun w => w.2 y) hs.2.symm))
    have h2 : (fun y => 2 * N.time v t y / 2) = c t := by
      rw [hcz.self_of_nhds.1]
      exact funext fun y => mul_div_cancel_left₀ _ two_ne_zero
    simp only [g, gaugeVelocity, h1, h2, hcz.self_of_nhds.2]
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hv
  have hc := eventuallyEq_toPath hcz y
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : S.curvature (fun x => (v x).fst) 0 i.succ (N.map (t, y)) =
        deriv (fun s => (z s).1 y i) t / 2 - frameDeriv N.datum.frame i (c t) y :=
      ((curvature_comp N.isIdentification_plus hy (ha.isDiffAt _) 0 i.succ).symm.trans
        (curvature_congr (hc.mono fun _ hq => congrArg _ hq) 0 i.succ)).trans
          (curvature_toPath_zero he hu h0 hz i)
    have h2 : g.1 y i =
        deriv (fun s => (z s).1 y i) t + -2 * frameDeriv N.datum.frame i (c t) y := by
      rw [hg, (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hzs t y).1 i).deriv]
      rfl
    rw [h1, h2]
    ring
  · have h1 : S.covariant (fun x => (v x).fst) (fun x => (v x).snd) 0 (N.map (t, y)) =
        N.datum.spinc.covariant (fun q => (toPath he hu h0 c z q).fst)
          (fun q => (toPath he hu h0 c z q).snd) 0 (t, y) := by
      have h2 := (N.isIdentification_plus.deriv_comp hy (hφ.isDiffAt _) 0).symm.trans
        (MetricBundle.deriv_congr_of_eventuallyEq (hc.mono fun _ hq => congrArg WithLp.snd hq) 0)
      have h3 : v (N.map (t, y)) = toPath he hu h0 c z (t, y) := hc.self_of_nhds
      rw [covariant, covariant, h2, h3]
    rw [h1, hg]
    exact ((congrArg norm (covariant_toPath_zero he hu h0 hz (t, y))).trans
      (norm_toSpinor he hu h0)).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

variable (S) in
/-- **The covariant derivative of a spinor** on a compact part is bounded by the energy. -/
theorem exists_integral_covariant_le {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) : ∃ C, ∀ v, S.pairs.IsSmooth v →
      ∫ x, χ x ^ 2 * ∑ i,
          ‖S.covariant (fun y => (v y).fst) (fun y => (v y).snd) i x‖ ^ 2 ∂T.volume ≤
        C * ∫ x in tsupport χ, (1 + ‖S.equation v x‖ ^ 2 + S.energyDensity (fun y => (v y).fst) x +
          ‖(v x).snd‖ ^ 4) ∂T.volume := by
  set d := (MetricBundle.trivial T ℝ).gradient χ
  have hd := (MetricBundle.isSmooth_gradient
    (MetricBundle.isSmooth_trivial (T := T).2 hχ)).continuous_norm
  obtain ⟨C, hC0, hC⟩ := exists_norm_curvatureMap_le_of_isCompact S.plus hc
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove_image (f := fun x => |χ x| + ‖d x‖)
    (hχ.continuous.abs.add hd).continuousOn
  have hB' (x : M) (hx : x ∈ tsupport χ) : χ x ^ 2 ≤ B ^ 2 ∧ ‖d x‖ ^ 2 ≤ B ^ 2 := by
    have h := hB (mem_image_of_mem _ hx)
    have := abs_nonneg (χ x)
    have := norm_nonneg (d x)
    rw [← sq_abs]
    exact ⟨pow_le_pow_left₀ (by positivity) (by linarith) 2,
      pow_le_pow_left₀ (by positivity) (by linarith) 2⟩
  refine ⟨(11 + 32 * C) * B ^ 2, fun v hv => ?_⟩
  have h1 := S.integral_norm_gradient_smul_le hχ hc hC hv
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hv
  set φ : M → ℍ[ℝ] := fun x => (v x).snd
  set S' := S.twist ha with hS'
  have hφ' : S'.plus.IsSmooth φ := hφ
  have hf : S'.plus.IsSmooth fun x => χ x • φ x := hφ'.smul hχ
  -- the Leibniz rule
  have h2 (x : M) : χ x ^ 2 * ∑ i, ‖S.covariant (fun y => (v y).fst) φ i x‖ ^ 2 ≤
      2 * ‖S'.plus.gradient (fun y => χ y • φ y) x‖ ^ 2 + 2 * (‖d x‖ ^ 2 * ‖φ x‖ ^ 2) := by
    have h3 (i : Fin 4) : χ x ^ 2 * ‖S.covariant (fun y => (v y).fst) φ i x‖ ^ 2 ≤
        2 * ‖S'.plus.gradient (fun y => χ y • φ y) x i‖ ^ 2 + 2 * (‖d x i‖ ^ 2 * ‖φ x‖ ^ 2) := by
      have h4 : χ x • S.covariant (fun y => (v y).fst) φ i x =
          S'.plus.gradient (fun y => χ y • φ y) x i - d x i • φ x := by
        rw [← S.plus_deriv_twist ha, MetricBundle.gradient_apply, MetricBundle.deriv_smul
          (hχ.mdifferentiable (by simp) x) (hφ'.isDiffAt x), MetricBundle.gradient_apply,
          MetricBundle.deriv_trivial, add_sub_cancel_left]
      rw [← sq_abs, ← Real.norm_eq_abs, ← mul_pow, ← norm_smul, h4, ← mul_pow, ← norm_smul,
        ← mul_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h3 i
  have hi {g : M → ℝ} (hg : Continuous g) (h0 : ∀ x ∉ tsupport χ, g x = 0) :
      Integrable g T.volume := hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h0)
  have hd0 (x : M) (hx : x ∉ tsupport χ) : d x = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport hx
  obtain ⟨he1, he2⟩ := MetricBundle.isSmooth_prod.1 (S.isSmooth_equation hv)
  have c1 := he1.continuous_norm
  have c2 := he2.continuous_norm
  have c3 := hφ.continuous_norm
  have c4 := hχ.continuous
  have i1 : Integrable (fun x => ‖S'.plus.gradient (fun y => χ y • φ y) x‖ ^ 2) T.volume :=
    hi ((MetricBundle.isSmooth_gradient hf).continuous_norm.pow 2) fun x hx => by
      rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport fun h =>
        hx (tsupport_smul_subset_left χ φ h), norm_zero, zero_pow two_ne_zero]
  have i2 : Integrable (fun x => ‖d x‖ ^ 2 * ‖φ x‖ ^ 2) T.volume :=
    hi (by fun_prop) fun x hx => by simp [hd0 x hx]
  have i3 : Integrable (fun x => 2 * (χ x ^ 2 * ‖(S.equation v x).snd‖ ^ 2) +
      2 * (‖d x‖ ^ 2 * ‖φ x‖ ^ 2) + χ x ^ 2 * ((32 * C + 2 * ‖(S.equation v x).fst‖) * ‖φ x‖ ^ 2 -
        ‖φ x‖ ^ 4) / 2) T.volume :=
    hi (by fun_prop) fun x hx => by simp [hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ h2)).trans ?_
  refine (integral_add (i1.const_mul 2) (i2.const_mul 2)).trans_le ?_
  rw [integral_const_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h1 zero_le_two) _).trans ?_
  rw [← integral_const_mul, ← integral_add (i3.const_mul 2) (i2.const_mul 2),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun x hx => by
      simp [hd0 x hx, image_eq_zero_of_notMem_tsupport hx], ← integral_const_mul]
  refine setIntegral_mono_on ((i3.const_mul 2).add (i2.const_mul 2)).integrableOn
    (((continuous_density hv).const_mul _).continuousOn.integrableOn_compact hc)
      (isClosed_tsupport χ).measurableSet fun x hx => ?_
  obtain ⟨hχB, hdB⟩ := hB' x hx
  have h5 : 0 ≤ S.energyDensity (fun y => (v y).fst) x :=
    Finset.sum_nonneg fun i _ => by positivity
  have h6 : ‖S.equation v x‖ ^ 2 = _ := WithLp.prod_norm_sq_eq_of_L2 _
  have h7 : ‖φ x‖ ^ 2 ≤ 1 + ‖φ x‖ ^ 4 := by nlinarith [sq_nonneg (‖φ x‖ ^ 2 - 1)]
  calc _ = 4 * (χ x ^ 2 * ‖(S.equation v x).snd‖ ^ 2) + 6 * (‖d x‖ ^ 2 * ‖φ x‖ ^ 2) +
        χ x ^ 2 * (32 * C * ‖φ x‖ ^ 2 + ‖(S.equation v x).fst‖ ^ 2 -
          (‖(S.equation v x).fst‖ - ‖φ x‖ ^ 2) ^ 2) := by ring
    _ ≤ 4 * (χ x ^ 2 * ‖(S.equation v x).snd‖ ^ 2) + 6 * (‖d x‖ ^ 2 * (1 + ‖φ x‖ ^ 4)) +
        χ x ^ 2 * (32 * C * (1 + ‖φ x‖ ^ 4) + ‖(S.equation v x).fst‖ ^ 2) := by
      gcongr
      have h8 := mul_le_mul_of_nonneg_left h7 hC0
      have h9 := sq_nonneg (‖(S.equation v x).fst‖ - ‖φ x‖ ^ 2)
      linarith
    _ ≤ 4 * (B ^ 2 * ‖(S.equation v x).snd‖ ^ 2) + 6 * (B ^ 2 * (1 + ‖φ x‖ ^ 4)) +
        B ^ 2 * (32 * C * (1 + ‖φ x‖ ^ 4) + ‖(S.equation v x).fst‖ ^ 2) := by gcongr
    _ ≤ _ := by
      rw [h6, ← sub_nonneg]
      have h8 : 0 ≤ B ^ 2 * (5 * (1 + ‖φ x‖ ^ 4) + (10 + 32 * C) * ‖(S.equation v x).fst‖ ^ 2 +
          (7 + 32 * C) * ‖(S.equation v x).snd‖ ^ 2 +
            (11 + 32 * C) * S.energyDensity (fun y => (v y).fst) x) := by positivity
      refine h8.trans_eq ?_
      ring

/-- **The speed on a neck** is bounded by the energy. -/
theorem Neck.exists_integral_gaugeVelocity_le (N : S.Neck) {a b a' b' : ℝ}
    (hN : Icc a b ⊆ N.times) (ha : a < a') (hb : b' < b) : ∃ C, ∀ v, S.pairs.IsSmooth v → ∫ t in a'..b', fieldNorm N.datum.frame 0
        (gaugeVelocity N.datum.isLocalFrameOn N.datum.field (fun t y => 2 * N.time v t y)
          (N.slice v) t) ^ 2 ≤
      C * ∫ x in N.map '' (Icc a b ×ˢ univ), (1 + ‖S.equation v x‖ ^ 2 +
        S.energyDensity (fun y => (v y).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume := by
  have h1 {s : Set ℝ} (hs : s ⊆ Icc a b) : s ×ˢ univ ⊆ N.map.source := by
    rw [N.source_map]
    exact prod_mono (hs.trans hN) subset_rfl
  have h2 : Icc a' b' ⊆ Ioo a b := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have h3 {c d : ℝ} (h : Icc c d ⊆ Icc a b) : IsCompact (N.map '' (Icc c d ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono (h1 h))
  set Q := N.map '' (Icc a b ×ˢ univ)
  have hQ : IsCompact Q := h3 subset_rfl
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (h3 (h2.trans Ioo_subset_Icc_self)).isClosed ((image_mono (prod_mono h2 subset_rfl)).trans
      (interior_maximal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
        (N.map.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
          (h1 Ioo_subset_Icc_self))))
  have hc : HasCompactSupport χ := HasCompactSupport.intro hQ hχ0
  have hsQ : tsupport χ ⊆ Q := closure_minimal (fun x hx => not_imp_comm.1 (hχ0 x) hx) hQ.isClosed
  obtain ⟨C, hC⟩ := S.exists_integral_covariant_le χ.contMDiff hc
  refine ⟨|C| + 4, fun v hv => ?_⟩
  obtain ⟨hv1, hv2⟩ := MetricBundle.isSmooth_prod.1 hv
  set D : M → ℝ := fun x => ∑ i, ‖S.covariant (fun y => (v y).fst) (fun y => (v y).snd) i x‖ ^ 2
  set F := S.energyDensity fun y => (v y).fst
  set f : ℝ → ℝ := fun t => fieldNorm N.datum.frame 0 (gaugeVelocity N.datum.isLocalFrameOn
    N.datum.field (fun t y => 2 * N.time v t y) (N.slice v) t) ^ 2
  have hD : Continuous D := by
    refine (congrArg Continuous (funext fun x => ?_)).mp ((MetricBundle.isSmooth_gradient
      (F := (S.twist hv1).plus) hv2).continuous_norm.pow 2)
    exact (PiLp.norm_sq_eq_of_L2 _ _).trans
      (Finset.sum_congr rfl fun i _ => congrArg (‖·‖ ^ 2) (S.plus_deriv_twist hv1 i))
  have hF : Continuous F := continuous_energyDensity hv1
  have hF0 (x : M) : 0 ≤ F x := Finset.sum_nonneg fun i _ => by positivity
  set G : M → ℝ := fun x => χ x ^ 2 * D x + 4 * (χ x ^ 2 * F x)
  have hG0 (x : M) : 0 ≤ G x := by
    have := hF0 x
    positivity
  have hGc : Continuous G := by
    have := χ.contMDiff.continuous
    fun_prop
  have hi {g : M → ℝ} (hg : Continuous g) : Integrable (fun x => χ x ^ 2 * g x) T.volume :=
    ((χ.contMDiff.continuous.pow 2).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hQ fun x hx => by simp [hχ0 x hx])
  have i1 := hi hD
  have i2 := hi hF
  have i3 : Integrable G T.volume := i1.add (i2.const_mul 4)
  obtain ⟨i4, h4⟩ := N.setIntegral_target i3
  have h5 : Ioc a' b' ⊆ N.times :=
    Ioc_subset_Icc_self.trans (h2.trans (Ioo_subset_Icc_self.trans hN))
  have h6 (t : ℝ) (ht : t ∈ Ioc a' b') :
      f t ≤ ∫ y, G (N.map (t, y)) ∂frameVolume N.datum.frame := by
    simp only [f, fieldNorm_zero_sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      (integrable_frameVolume N.datum.isLocalFrameOn ?_) (ae_of_all _ fun y => ?_)
    · exact hGc.comp (N.map.continuousOn.comp_continuous (Continuous.prodMk_right t) fun y =>
        N.source_map ▸ ⟨h5 ht, mem_univ y⟩)
    · obtain ⟨h7, h8⟩ := N.gaugeVelocity_apply hv (h5 ht) y
      have h9 : χ (N.map (t, y)) = 1 := hχ1.self_of_nhdsSet _
        (mem_image_of_mem N.map ⟨Ioc_subset_Icc_self ht, mem_univ y⟩)
      have h10 := Finset.single_le_sum (f := fun i => ‖S.covariant (fun y => (v y).fst)
        (fun y => (v y).snd) i (N.map (t, y))‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
      simp only [h7, h8, G, h9, one_pow, one_mul]
      refine add_le_add h10 (Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)) zero_le_four))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  calc ∫ t in a'..b', f t ≤ ∫ t in Ioc a' b', f t := by
        rw [intervalIntegral]
        exact sub_le_self _ (integral_nonneg fun t => sq_nonneg _)
    _ ≤ ∫ t in Ioc a' b', ∫ y, G (N.map (t, y)) ∂frameVolume N.datum.frame :=
      integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) (i4.mono_set h5)
        (ae_restrict_of_forall_mem measurableSet_Ioc h6)
    _ ≤ ∫ t in N.times, ∫ y, G (N.map (t, y)) ∂frameVolume N.datum.frame :=
      setIntegral_mono_set i4 (ae_of_all _ fun t => integral_nonneg fun y => hG0 _) h5.eventuallyLE
    _ = ∫ x in N.map.target, G x ∂T.volume := h4
    _ ≤ ∫ x, G x ∂T.volume := setIntegral_le_integral i3 (ae_of_all _ hG0)
    _ = ∫ x, χ x ^ 2 * D x ∂T.volume + 4 * ∫ x, χ x ^ 2 * F x ∂T.volume := by
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 4)]
    _ ≤ _ := by
      set h : M → ℝ := fun x => 1 + ‖S.equation v x‖ ^ 2 + F x + ‖(v x).snd‖ ^ 4
      have hh : Continuous h := continuous_density hv
      have hh0 (x : M) : 0 ≤ h x := by
        have := hF0 x
        positivity
      have i5 : IntegrableOn h Q T.volume := hh.continuousOn.integrableOn_compact hQ
      have h7 : ∫ x in tsupport χ, h x ∂T.volume ≤ ∫ x in Q, h x ∂T.volume :=
        setIntegral_mono_set i5 (ae_of_all _ hh0) hsQ.eventuallyLE
      have h8 : 0 ≤ ∫ x in tsupport χ, h x ∂T.volume := integral_nonneg hh0
      have h9 : ∫ x, χ x ^ 2 * F x ∂T.volume ≤ ∫ x in Q, h x ∂T.volume := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
          simp [hχ0 x hx]]
        refine setIntegral_mono_on i2.integrableOn i5 hQ.measurableSet fun x _ => ?_
        refine (mul_le_of_le_one_left (hF0 x) (pow_le_one₀ (hχ x).1 (hχ x).2)).trans ?_
        have : 0 ≤ ‖S.equation v x‖ ^ 2 + ‖(v x).snd‖ ^ 4 := by positivity
        simp only [h]
        linarith
      have h10 := (hC v hv).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h8).trans
        (mul_le_mul_of_nonneg_left h7 (abs_nonneg C)))
      rw [add_mul]
      exact add_le_add h10 (mul_le_mul_of_nonneg_left h9 zero_le_four)

end SpincBundle

end FurtherProofs.MonopoleKnot
