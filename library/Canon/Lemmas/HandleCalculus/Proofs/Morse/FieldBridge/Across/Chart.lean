/-
The down map next to a normalised crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Charts at a normalised crossing

Just below the end of a crossing the side of its box, read along the arc of directions up to three
radians, is a chart of a piece of the level.  Its points off the circle rise above the upper level;
they come from below the lower one unless they are next to the crossing and fall on the axis of
the start.  In coordinates stretched by a large factor in the direction which falls on that axis,
and scaled down, the transition to the box of the start tends to the identity.

## Main definitions

* `HandleCalculus.Cerf.crossingChart σ ν M δ`: the stretched coordinates.

## Main results

* `HandleCalculus.Cerf.IsCrossing.exists_radius_side`: the chart of the level;
* `HandleCalculus.Cerf.IsCrossing.eventually_side_limits`: where its points go;
* `HandleCalculus.Cerf.IsCrossing.exists_normalised`: the transition in stretched coordinates.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- Stretched coordinates at a crossing, scaled by `δ`. -/
def crossingChart (σ ν M δ : ℝ) (q : ℂ × ℝ) : ℝ × ℂ :=
  (δ * (q.1.re + σ * M * q.2), δ * ((q.1.im : ℂ) + ν * M * q.2 * Complex.I))

/-- Under dilations a map with a derivative at the origin, which it fixes, tends with its
derivatives to the composite of that derivative and a linear map, on compact sets. -/
theorem eventually_rescale_close {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z) (hf0 : f 0 = 0) {A : F →L[ℝ] G}
    (hA : HasFDerivAt f A 0) (L : E →L[ℝ] F) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ K,
      ContDiffAt ℝ ∞ (fun q => d⁻¹ • f (d • L q)) q ∧
      ‖d⁻¹ • f (d • L q) - A (L q)‖ ≤ ε ∧
      ‖fderiv ℝ (fun q => d⁻¹ • f (d • L q)) q - A.comp L‖ ≤ ε := by
  obtain ⟨R, hR, hKR⟩ := (hK.image L.continuous).isBounded.exists_pos_norm_le
  have h1 : ∀ᶠ z in 𝓝 (0 : F), ‖f z - A z‖ ≤ ε / R * ‖z‖ :=
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hA).def (div_pos hε hR)).mono fun z hz => by
      simpa [hf0] using hz
  have hc : ContinuousAt (fderiv ℝ f) 0 :=
    (hf.self_of_nhds.fderiv_right (m := ∞) le_rfl).continuousAt
  have h2 : ∀ᶠ z in 𝓝 (0 : F), ‖fderiv ℝ f z - A‖ ≤ ε / (‖L‖ + 1) := by
    refine (hc.sub continuousAt_const).norm.eventually (eventually_le_nhds ?_)
    show ‖fderiv ℝ f 0 - A‖ < _
    rw [hA.fderiv, sub_self, norm_zero]
    positivity
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hf.and (h1.and h2))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hR)] with d ⟨hd, hdR⟩ q hq
  have hz : dist (d • L q) 0 < η := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (hKR _ (mem_image_of_mem L hq)) hd.le).trans_lt
      ((lt_div_iff₀ hR).1 hdR)
  obtain ⟨hs, hv, hdv⟩ := h hz
  have hin : HasFDerivAt (fun q => d • L q) (d • L) q := L.hasFDerivAt.const_smul d
  have hD : HasFDerivAt (fun q => d⁻¹ • f (d • L q))
      (d⁻¹ • (fderiv ℝ f (d • L q)).comp (d • L)) q :=
    ((hs.differentiableAt (by simp)).hasFDerivAt.comp q hin).const_smul d⁻¹
  refine ⟨(hs.comp q (L.contDiff.const_smul d).contDiffAt).const_smul d⁻¹, ?_, ?_⟩
  · rw [show d⁻¹ • f (d • L q) - A (L q) = d⁻¹ • (f (d • L q) - A (d • L q)) by
      rw [map_smul, smul_sub, inv_smul_smul₀ hd.ne'], norm_smul, norm_inv,
      Real.norm_of_nonneg hd.le]
    calc d⁻¹ * ‖f (d • L q) - A (d • L q)‖ ≤ d⁻¹ * (ε / R * ‖d • L q‖) :=
          mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hd.le)
      _ = ε / R * ‖L q‖ := by
          rw [norm_smul, Real.norm_of_nonneg hd.le]; field_simp
      _ ≤ ε / R * R := mul_le_mul_of_nonneg_left (hKR _ (mem_image_of_mem L hq)) (by positivity)
      _ = ε := by field_simp
  · rw [hD.fderiv, ContinuousLinearMap.comp_smul, inv_smul_smul₀ hd.ne',
      ← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖fderiv ℝ f (d • L q) - A‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε / (‖L‖ + 1) * ‖L‖ := mul_le_mul_of_nonneg_right hdv (norm_nonneg _)
      _ ≤ ε / (‖L‖ + 1) * (‖L‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε := by field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M}
  {u₀ : ℝ} {l k : Fin m} {v v' : ℝ} {G : ℝ × ℂ → ℝ × ℂ}

namespace IsCrossing

variable (C : IsCrossing g a b W ψ c u₀ l k v v' G)
include C

omit [T2Space M] [CompactSpace M] in
/-- The lower end of the band is a cut. -/
theorem isFlowCut : IsFlowCut (W u₀) fun x => g x - v :=
  isFlowCut_sub_const C.family.isMorse.1 (C.family.pseudo u₀) fun p hp e =>
    C.regular p hp ⟨e.ge, e.trans_lt (C.lt'.trans C.lt_centre)⟩

omit [CompactSpace M] in
/-- The connection joins two centres. -/
theorem ne : l ≠ k := fun e =>
  absurd (C.family.lt_of_isConnection C.connection) (e ▸ lt_irrefl (g (c k 0)))

/-- The first circle of the end crosses the lower end of the band. -/
theorem circle_mem_crossed {e : ℂ} (he : ‖e‖ = 1) :
    c k (e, 0) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - v := by
  have F := C.family
  obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse (F.pseudo u₀) (F.isFlow u₀) (c k (e, 0))
  have htop := box_tendsto_center (F.isFlowBox u₀ k) (he.trans_lt one_lt_two)
  refine (mem_crossed_sub_iff C.isFlowCut (F.isFlow u₀) hp
    ((F.pseudo u₀).eq_zero_iff.2 (F.critical k)) hbot htop).2 ⟨?_, C.lt'.trans C.lt_centre⟩
  have hx : ¬IsCriticalPoint (𝓡 4) g (c k (e, 0)) := fun hc => by
    have e' : c k (e, 0) = c k 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => ((F.pseudo u₀).flow_eq_self (F.isFlow u₀) hc t).symm) htop
    have h1 := congrArg Prod.fst ((F.isFlowBox u₀ k).injOn
      (show (e, (0 : ℂ)) ∈ boxDomain from ⟨he.trans_lt one_lt_two, by simp⟩) (by simp [boxDomain])
      e')
    simp only [Prod.fst_zero] at h1
    simp [h1] at he
  have hlt := (lt_of_tendsto_atBot F.isMorse.1 (F.pseudo u₀) (F.isFlow u₀) hx hbot).trans
    (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo u₀) (F.isFlow u₀) hx htop)
  exact lt_of_not_ge fun hge =>
    C.regular p ((F.pseudo u₀).eq_zero_iff.1 hp) ⟨hge, hlt⟩

/-- **The chart of the level**: the narrow side of the end, over an arc of directions, carried
down to the lower end of the band. -/
theorem exists_radius_side : ∃ r > 0, r ≤ 1 ∧
    (∀ q : ℝ × ℂ, ‖q.2‖ < r →
      c k ((Circle.exp q.1 : ℂ), q.2) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - v) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞
      (fun q : ℝ × ℂ => crossPoint (ψ u₀) (fun x => g x - v) (c k ((Circle.exp q.1 : ℂ), q.2)))
      {q | |q.1| < 3 ∧ ‖q.2‖ < r} ∧
    InjOn (fun q : ℝ × ℂ => crossPoint (ψ u₀) (fun x => g x - v) (c k ((Circle.exp q.1 : ℂ), q.2)))
      {q | q.1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖q.2‖ < r} ∧
    ∀ q : ℝ × ℂ, |q.1| < 3 → ‖q.2‖ < r → Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4)
      (fun q : ℝ × ℂ => crossPoint (ψ u₀) (fun x => g x - v) (c k ((Circle.exp q.1 : ℂ), q.2)))
      q) := by
  have F := C.family
  have hh := C.isFlowCut
  obtain ⟨δ, hδ, hδ1, hcr, honce⟩ := exists_good_scale hh (F.isFlow u₀)
    (c := fun _ : Fin 1 => c k) (fun _ => F.isFlowBox u₀ k)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ u hu => C.circle_mem_crossed hu
  have hsm : ∀ {w : ℂ}, ‖w‖ < 1 → ‖δ • w‖ < δ := fun hw => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hw
  have hT := isTubeSystem_sideTube hh (F.isFlow u₀)
    (c := fun _ : Fin 1 => fun p => c k (p.1, δ • p.2))
    (fun _ => isFlowBox_scale (F.isFlowBox u₀ k) hδ hδ1)
    (fun i q h1 h2 => hcr i (q.1, δ • q.2) h1 (hsm h2)) fun i j q q' h1 h2 h1' h2' t ht => by
      obtain ⟨hij, e⟩ := honce i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hsm h2) h1' (hsm h2') t ht
      simp only [Prod.mk.injEq] at e
      exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  set T := sideTube (ψ u₀) (fun x => g x - v) fun p : ℂ × ℂ => c k (p.1, δ • p.2)
  set Λ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, unsquash (δ⁻¹ • q.2))
  set e := fun q : ℝ × ℂ =>
    crossPoint (ψ u₀) (fun x => g x - v) (c k ((Circle.exp q.1 : ℂ), q.2))
  have hlt : ∀ {w : ℂ}, ‖w‖ < δ → ‖δ⁻¹ • w‖ < 1 := fun hw => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_lt_iff₀ hδ, mul_one]
    exact hw
  have heq : ∀ q : ℝ × ℂ, ‖q.2‖ < δ → e q = T (Λ q) := fun q hq => by
    simp only [e, T, sideTube, boxSide, Λ, squash_unsquash (hlt hq), smul_inv_smul₀ hδ.ne']
  have hΛ : ∀ q : ℝ × ℂ, ‖q.2‖ < δ → ContDiffAt ℝ ∞ Λ q := fun q hq =>
    contDiffAt_fst.prodMk ((contDiffAt_unsquash (hlt hq)).comp q (contDiffAt_snd.const_smul δ⁻¹))
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hT.contMDiff 0
  have hev : ∀ q : ℝ × ℂ, ‖q.2‖ < δ → e =ᶠ[𝓝 q] T ∘ Λ := fun q hq =>
    ((continuous_snd.norm.continuousAt (x := q)).eventually (eventually_lt_nhds hq)).mono
      fun q' hq' => heq q' hq'
  refine ⟨δ, hδ, hδ1, fun q hq => hcr 0 _ (Circle.norm_coe _) hq, fun q hq => ?_, ?_, ?_⟩
  · exact ((hTs.contMDiffAt.comp q (hΛ q hq.2).contMDiffAt).congr_of_eventuallyEq
      (hev q hq.2)).contMDiffWithinAt
  · rintro q ⟨hq1, hq⟩ q' ⟨hq1', hq'⟩ he
    have he' : T (Λ q) = T (Λ q') := (heq q hq).symm.trans (he.trans (heq q' hq'))
    obtain ⟨-, h2, n, hn⟩ := hT.injective 0 0 _ _ _ _ he'
    have hn0 : n = 0 := by
      have hb : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, ← hn, abs_lt]
        constructor <;> linarith [hq1.1, hq1.2, hq1'.1, hq1'.2]
      by_contra hne
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [mul_le_mul_of_nonneg_right this Real.two_pi_pos.le]
    refine Prod.ext (by simpa [hn0, sub_eq_zero] using hn) ?_
    have h3 := congrArg squash h2
    rw [squash_unsquash (hlt hq), squash_unsquash (hlt hq')] at h3
    exact smul_right_injective ℂ (inv_ne_zero hδ.ne') h3
  · intro q _ hq
    rw [(hev q hq).mfderiv_eq, mfderiv_comp q (hTs.mdifferentiableAt (by simp))
      ((hΛ q hq).contMDiffAt.mdifferentiableAt (by simp))]
    have h := hT.mfderiv_injective 0 (Λ q)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    refine h.comp (f := mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Λ q) ?_
    rw [mfderiv_eq_fderiv]
    refine injective_fderiv_of_leftInverse (K := fun p : ℝ × ℂ => (p.1, δ • squash p.2))
      ((contDiff_fst.prodMk (contDiff_squash.comp contDiff_snd |>.const_smul δ)).differentiable
        (by simp) _) ((hΛ q hq).differentiableAt (by simp)) ?_
    filter_upwards [(continuous_snd.norm.continuousAt (x := q)).eventually
      (eventually_lt_nhds hq)] with q' hq'
    show (q'.1, δ • squash (unsquash (δ⁻¹ • q'.2))) = q'
    rw [squash_unsquash (hlt hq'), smul_inv_smul₀ hδ.ne']

/-- The points of the narrow side off the circle rise above the upper level; they come from below
the lower one, unless they are next to the crossing and fall on the axis of the start. -/
theorem eventually_side_limits {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q : ℝ × ℂ, |q.1| ≤ Real.pi → ‖q.2‖ < r →
      (q.2 ≠ 0 → ∃ t, b < g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2)))) ∧
      ((∃ t, g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2))) < a) ∨ ‖q‖ < ρ ∧ (G q).2 = 0) := by
  have F := C.family
  obtain ⟨re, hre, hev⟩ := F.exists_radius_exit (u₀ := u₀) (k := k) fun k' e h =>
    C.ne (C.only _ _ _ h).1.symm
  have hexit := hev.self_of_nhds
  obtain ⟨rl, hrl, hev'⟩ := F.exists_radius_enter (u₀ := u₀) (l := l) fun l' e h =>
    C.ne (C.only _ _ _ h).2.1
  have henter := hev'.self_of_nhds
  set Q := fun q : ℝ × ℂ =>
    (∃ t, g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2))) < a) ∨ ‖q‖ < ρ ∧ (G q).2 = 0
  have hloc : ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ᶠ q in 𝓝 (s, (0 : ℂ)), Q q := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · have hG : ContinuousAt G 0 := C.smooth.self_of_nhds.continuousAt
      have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℂ), ‖(G q).2‖ < min rl 1 :=
        hG.snd.norm.eventually (eventually_lt_nhds (by simp [C.map_zero, hrl]))
      have h2 : ∀ᶠ q in 𝓝 (0 : ℝ × ℂ), ‖q‖ < ρ :=
        continuous_norm.continuousAt.eventually (eventually_lt_nhds (by simpa using hρ))
      rw [show ((0 : ℝ), (0 : ℂ)) = 0 from rfl]
      filter_upwards [h1, h2, C.orbit] with q hq1 hq2 ⟨t₀, ht₀⟩
      rcases eq_or_ne (G q).2 0 with e | e
      · exact .inr ⟨hq2, e⟩
      obtain ⟨t, ht⟩ := henter ((G q).2, (Circle.exp (G q).1 : ℂ))
        ⟨(hq1.trans_le (min_le_right _ _)).trans one_lt_two, by simp⟩ e
        (by simpa using hq1.trans_le (min_le_left _ _))
      exact .inl ⟨t + t₀, by rwa [(F.isFlow u₀).map_add, ht₀]⟩
    · have he : ‖(Circle.exp s : ℂ)‖ = 1 := Circle.norm_coe _
      have hin : c k ((Circle.exp s : ℂ), 0) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - a := by
        by_contra h
        obtain ⟨l', e, t, hl, ht⟩ := F.exists_connection_of_notMem he h
        obtain ⟨rfl, -, rfl⟩ := C.only _ _ _ hl
        obtain ⟨t₀, γ, D, -, hγ, hev, -⟩ := C.coord
        have h0 := hev.self_of_nhds
        rw [hγ, Circle.exp_zero, Circle.coe_one] at h0
        have hflow : ψ u₀ (t - t₀) (c k (1, 0)) = c k ((Circle.exp s : ℂ), 0) := by
          rw [h0, ← (F.isFlow u₀).map_add, sub_add_cancel, ht]
        obtain ⟨-, e'⟩ := box_core_eq (F.isFlow u₀) (F.isFlowBox u₀ k) norm_one he hflow
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
          (show Circle.exp 0 = Circle.exp s by rw [Circle.exp_zero]; exact Subtype.ext e')
        have hn0 : n = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |(n : ℝ)| * (2 * Real.pi) = |s| := by
            rw [← abs_of_pos Real.two_pi_pos, ← abs_mul]
            rw [show (n : ℝ) * (2 * Real.pi) = -s by linarith, abs_neg]
          nlinarith [Real.pi_gt_three, abs_le.2 hs,
            mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le]
        exact hs0 (by simpa [hn0] using hn.symm)
      obtain ⟨⟨p, hp, hbot⟩, -⟩ :=
        exists_limits F.isMorse (F.pseudo u₀) (F.isFlow u₀) (c k ((Circle.exp s : ℂ), 0))
      have hlow := ((mem_crossed_sub_iff (F.isFlowCut u₀) (F.isFlow u₀) hp
        ((F.pseudo u₀).eq_zero_iff.2 (F.critical k)) hbot
        (box_tendsto_center (F.isFlowBox u₀ k) (he.trans_lt one_lt_two))).1 hin).1
      obtain ⟨t, ht⟩ := (((F.isMorse.1.continuous.tendsto p).comp hbot).eventually
        (eventually_lt_nhds hlow)).exists
      have hc : ContinuousAt (fun q : ℝ × ℂ => g (ψ u₀ t (c k ((Circle.exp q.1 : ℂ), q.2))))
          (s, 0) :=
        (F.isMorse.1.continuous.comp ((F.isFlow u₀).continuous.comp
          (continuous_const.prodMk continuous_id))).continuousAt.comp
          (ContinuousAt.comp (g := c k) (f := fun q : ℝ × ℂ => ((Circle.exp q.1 : ℂ), q.2))
            ((F.isFlowBox u₀ k).isLocalDiffeomorphAt _
              ⟨he.trans_lt one_lt_two, by simp⟩).contMDiffAt.continuousAt (by fun_prop))
      exact (hc.eventually (eventually_lt_nhds ht)).mono fun q hq => .inl ⟨t, hq⟩
  have hall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (-Real.pi) Real.pi, Q (s, w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun w s => Q (s, w)) fun s hs => ?_
    exact (continuous_snd.prodMk continuous_fst).tendsto ((0 : ℂ), s) (hloc s hs)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ (lt_min hre one_pos))] with r ⟨_, hr⟩ q hq1 hq2
  simp only [lt_min_iff] at hr
  refine ⟨fun hne => hexit _ ⟨by simp, (hq2.trans hr.2.2).trans one_lt_two⟩ hne
    (by simpa using hq2.trans hr.2.1), ?_⟩
  exact hball q.2 (mem_ball_zero_iff.2 (hq2.trans hr.1)) q.1 (abs_le.1 hq1)

omit [T2Space M] [CompactSpace M] in
/-- **The transition in stretched coordinates** tends to the identity with its derivatives. -/
theorem exists_normalised : ∃ (D : ℝ × ℂ →L[ℝ] ℝ × ℂ) (σ ν κ : ℝ), HasFDerivAt G D 0 ∧ 0 < ν ∧
    0 < κ ∧ (D (1, 0)).2 = κ ∧ (D (0, 1)).2 = κ * Complex.I ∧ D (σ, ν * Complex.I) = (1, 0) ∧
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ K : Set (ℂ × ℝ), IsCompact K → ∀ ε > 0, ∃ M₀ > 0, ∀ M ≥ M₀,
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ K,
        ContDiffAt ℝ ∞ (fun q => ((δ * κ / r)⁻¹ • unsquash (r⁻¹ • (G (crossingChart σ ν M δ q)).2),
          (G (crossingChart σ ν M δ q)).1 / (δ * M))) q ∧
        ‖((δ * κ / r)⁻¹ • unsquash (r⁻¹ • (G (crossingChart σ ν M δ q)).2),
          (G (crossingChart σ ν M δ q)).1 / (δ * M)) - q‖ ≤ ε ∧
        ‖fderiv ℝ (fun q => ((δ * κ / r)⁻¹ • unsquash (r⁻¹ • (G (crossingChart σ ν M δ q)).2),
          (G (crossingChart σ ν M δ q)).1 / (δ * M))) q -
            ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ ε := by
  obtain ⟨D, σ, ν, κ, hD, hν, hκ, h1, h2, h3⟩ := C.frame
  refine ⟨D, σ, ν, κ, hD, hν, hκ, h1, h2, h3, fun r ⟨hr, _⟩ K hK ε hε => ?_⟩
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  set α := (D (1, 0)).1
  set β := (D (0, 1)).1
  refine ⟨2 * (|α| + |β| + 1) * (R + 1) / ε, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  -- the transition in the coordinates of the box
  set f : ℝ × ℂ → ℂ × ℝ := fun z => ((κ / r)⁻¹ • unsquash (r⁻¹ • (G z).2), (G z).1 / N) with hfdef
  have hf0 : f 0 = 0 := by simp [hfdef, C.map_zero, unsquash]
  have hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z := by
    have hG0 : ContinuousAt G 0 := C.smooth.self_of_nhds.continuousAt
    have h4 : ∀ᶠ z in 𝓝 0, ‖r⁻¹ • (G z).2‖ < 1 :=
      (hG0.snd.const_smul r⁻¹).norm.eventually (eventually_lt_nhds (by simp [C.map_zero]))
    filter_upwards [C.smooth, h4] with z hz hlt
    exact (((contDiffAt_unsquash hlt).comp z (hz.snd.const_smul r⁻¹)).const_smul (κ / r)⁻¹).prodMk
      (hz.fst.div_const N)
  have hu : HasFDerivAt unsquash (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
    have hs : HasFDerivAt (fun w : ℂ => (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹)
        (fderiv ℝ (fun w : ℂ => (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) 0) 0 :=
      ((((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by simp)).inv
        (by simp) : ContDiffAt ℝ ∞ _ (0 : ℂ)).differentiableAt (by simp)).hasFDerivAt
    refine (hs.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
    ext w
    simp
  set A : ℝ × ℂ →L[ℝ] ℂ × ℝ :=
    (κ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℂ).comp D).prod
      (N⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℂ).comp D)
  have hA : HasFDerivAt f A 0 := by
    have h5 : HasFDerivAt (fun z => unsquash (r⁻¹ • (G z).2))
        (r⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℂ).comp D) 0 := by
      have := HasFDerivAt.comp (g := unsquash) (f := fun z => r⁻¹ • (G z).2) (0 : ℝ × ℂ)
        (by rw [C.map_zero]; simpa using hu) (hD.snd.const_smul r⁻¹)
      rwa [ContinuousLinearMap.id_comp] at this
    have h6 : HasFDerivAt (fun z => (G z).1 / N) (N⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℂ).comp D)
        0 := by
      exact (hD.fst.const_smul N⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [div_eq_inv_mul])
    refine ((h5.const_smul (κ / r)⁻¹).congr_fderiv ?_).prodMk h6
    rw [smul_smul]
    congr 1
    field_simp
  set L : ℂ × ℝ →L[ℝ] ℝ × ℂ :=
    ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        (σ * N) • ContinuousLinearMap.snd ℝ ℂ ℝ).prod
      (Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (((ν * N : ℝ) : ℂ) * Complex.I))
  have hL : ∀ δ q, crossingChart σ ν N δ q = δ • L q := fun δ q => by
    refine Prod.ext (by simp [crossingChart, L]) ?_
    simp [crossingChart, L]
    ring
  have hAL : ∀ q : ℂ × ℝ, A (L q) = q + ((0 : ℂ), N⁻¹ * (q.1.re * α + q.1.im * β)) := fun q => by
    have e : L q = q.1.re • ((1, 0) : ℝ × ℂ) + q.1.im • ((0, 1) : ℝ × ℂ) +
        (N * q.2) • ((σ, ν * Complex.I) : ℝ × ℂ) := by
      refine Prod.ext (by simp [L]; ring) ?_
      simp [L]
      ring
    have e2 : (D (L q)).2 = κ • q.1 := by
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, h3]
      simp only [Prod.snd_add, Prod.smul_snd, h1, h2, smul_zero, add_zero, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im q.1]
      ring
    have e1 : (D (L q)).1 = q.1.re * α + q.1.im * β + N * q.2 := by
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, h3]
      simp [α, β]
    refine Prod.ext ?_ ?_
    · simp [A, e2, Complex.real_smul, hκ.ne']
    · simp [A, e1]
      field_simp
      ring
  have hfar : ∀ q ∈ K, ‖A (L q) - q‖ ≤ ε / 2 ∧ ∀ w : ℂ × ℝ, ‖A (L w) - w‖ ≤ ε / 2 * ‖w‖ := by
    intro q hq
    have hb : ∀ w : ℂ × ℝ, ‖A (L w) - w‖ ≤ (|α| + |β|) / N * ‖w‖ := fun w => by
      rw [hAL, add_sub_cancel_left, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hN0, inv_mul_le_iff₀ hN0]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h7 := (Complex.abs_re_le_norm w.1).trans (norm_fst_le w)
      have h8 := (Complex.abs_im_le_norm w.1).trans (norm_fst_le w)
      rw [← mul_assoc, mul_div_cancel₀ _ hN0.ne']
      nlinarith [abs_nonneg α, abs_nonneg β]
    have hm : (|α| + |β|) / N * (R + 1) ≤ ε / 2 := by
      rw [ge_iff_le, div_le_iff₀ hε] at hN
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      nlinarith [norm_nonneg q]
    refine ⟨(hb q).trans ((mul_le_mul_of_nonneg_left ((hKR q hq).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)).trans hm), fun w => ?_⟩
    refine (hb w).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hm) (norm_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hR.le)
  filter_upwards [eventually_rescale_close hf hf0 hA L hK (half_pos hε),
    self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) q hq
  obtain ⟨hs, hv, hd⟩ := hδ q hq
  have e : (fun q => ((δ * κ / r)⁻¹ • unsquash (r⁻¹ • (G (crossingChart σ ν N δ q)).2),
      (G (crossingChart σ ν N δ q)).1 / (δ * N))) = fun q => δ⁻¹ • f (δ • L q) := funext fun q => by
    simp only [hfdef, hL, Prod.smul_mk, smul_smul, smul_eq_mul, mul_div_assoc, mul_inv]
    refine Prod.ext rfl ?_
    field_simp
  obtain ⟨h4, h5⟩ := hfar q hq
  rw [e]
  refine ⟨hs, ?_, ?_⟩
  · rw [congrFun e q]
    have := norm_sub_le_norm_sub_add_norm_sub (δ⁻¹ • f (δ • L q)) (A (L q)) q
    linarith
  · have h6 : ‖A.comp L - ContinuousLinearMap.id ℝ (ℂ × ℝ)‖ ≤ ε / 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => h5 w
    have := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fun q => δ⁻¹ • f (δ • L q)) q) (A.comp L)
      (ContinuousLinearMap.id ℝ (ℂ × ℝ))
    linarith

end IsCrossing

end HandleCalculus.Cerf

end
