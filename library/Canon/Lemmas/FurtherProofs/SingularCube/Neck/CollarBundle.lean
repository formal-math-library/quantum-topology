/-
The bundle of the slice of a neck is that of its surroundings.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.JoinNear
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.BallBundle
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Moving
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Parts
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TorusBundle

/-!
# The bundle near a neck

Near the solid torus the bundle of the slice is that of the core, and near the ball both bundles are
that of the functions and one-forms.  The two isomorphisms are joined in a spherical shell.

## Main results

* `FurtherProofs.SingularCube.IsNeckCollar.exists_eq`: the middle of the collar.
* `FurtherProofs.SingularCube.IsNeckCollar.exists_isCovered`: the bundle near the neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Module Set
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {f : ℝ × (Circle × ℂ) → ℝ}
  {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)}

/-- The middle of the collar is the neck, which is changed in the ball only. -/
theorem IsNeckCollar.exists_eq (h : IsNeckCollar ε j f c) (hj : IsNeckMap K ε j f)
    (u : Circle × S2) : ∃ v, c (0, u) = j v ∧
      (v = poleTurn u ∨ (∃ x, IsNeckPoint ε x v ∧ ‖x‖ < 5) ∧
        ∃ x, IsNeckPoint ε x (poleTurn u) ∧ ‖x‖ < 5) := by
  have h1 : c (0, u) ∈ range j := by
    rw [← hj.preimage_zero, ← h.range_eq]
    exact mem_range_self u
  obtain ⟨v, hv⟩ := h1
  refine ⟨v, hv.symm, ?_⟩
  by_cases hu : ∀ x, IsNeckPoint ε x (poleTurn u) → 5 ≤ ‖x‖
  · exact .inl (hj.injective (hv.trans (h.apply_zero u hu)))
  push Not at hu
  by_cases hv' : ∀ x, IsNeckPoint ε x v → 5 ≤ ‖x‖
  · obtain ⟨w, rfl⟩ := poleTurn.surjective v
    have h2 := h.injOn (x₁ := (0, w)) (x₂ := (0, u)) ⟨by norm_num, trivial⟩ ⟨by norm_num, trivial⟩
      ((h.apply_zero w hv').trans hv)
    exact .inl (congrArg (fun p : ℝ × (Circle × S2) => poleTurn p.2) h2)
  · push Not at hv'
    exact .inr ⟨hv', hu⟩

/-- The small circles lie in the ball. -/
private theorem exists_isNeckPoint {A : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ} (hε : 0 < ε)
    (hg : IsRowBump A r R g)
    (hA : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    {u : Circle × S2} (h1 : 0 < u.2.1 1) (h2 : u.2.1 2 = 0)
    (h3 : 1 ≤ g (Complex.arg u.1, u.2.1 0)) : ∃ x, IsNeckPoint ε x (poleTurn u) ∧ ‖x‖ < 4 := by
  have h4 : Complex.arg u.1 ^ 2 + u.2.1 0 ^ 2 < (4 * ε) ^ 2 := by
    have h4 : Complex.arg u.1 ∈ Icc (-Real.pi) Real.pi := abs_le.1 (Complex.abs_arg_le_pi _)
    rcases h3.eq_or_lt with h3 | h3
    · exact hA _ h4 _ h3.symm
    obtain ⟨s, hs, h5⟩ := mem_iUnion₂.1 ((hg.one_lt_iff _).1 h3)
    replace h5 : (Complex.arg u.1 - s) ^ 2 + u.2.1 0 ^ 2 < r ^ 2 := h5
    have h6 := Real.sq_sqrt (show 0 ≤ r ^ 2 - (Complex.arg u.1 - s) ^ 2 by
      linarith [sq_nonneg (u.2.1 0)])
    have h7 := hA _ h4 √(r ^ 2 - (Complex.arg u.1 - s) ^ 2)
      ((hg.eq_one_iff _).2 ⟨s, hs, by rw [h6]; ring⟩)
    linarith
  let x : EuclideanSpace ℝ (Fin 3) := !₂[u.2.1 0 / ε, Complex.arg u.1 / ε, 0]
  refine ⟨x, ⟨?_, ?_, u.2.1 1, h1, ?_⟩, ?_⟩
  · show u.1 = Circle.exp (ε * (Complex.arg u.1 / ε))
    rw [mul_div_cancel₀ _ hε.ne', Circle.exp_arg]
  · exact (mul_div_cancel₀ _ hε.ne').symm
  · rw [(poleTurn_apply u).2]
    refine Complex.ext ?_ ?_ <;> simp [x, h2]
  · refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    show (u.2.1 0 / ε) ^ 2 + (Complex.arg u.1 / ε) ^ 2 + 0 ^ 2 < 4 ^ 2
    rw [div_pow, div_pow, ← add_div, zero_pow two_ne_zero, add_zero, div_lt_iff₀ (by positivity)]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Z : Type*}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [T2Space Z] [CompactSpace Z]
  [OrbifoldSpace I Z] {T : MetricFrame I Z 3} {F : QuaternionBundle T} {A : Set ℝ} {r R : ℝ}
  {g : ℝ × ℝ → ℝ} {U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {o : Manifold.Orientation I Z}
  [OrbifoldSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)]
  {T' : MetricFrame ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) 3} {F' : QuaternionBundle T'}
  {U' : Circle × ℂ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {o' : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I' M] {S : MetricFrame I' M 4} {G : QuaternionBundle S}

/-- **The bundle along the neck.** -/
theorem IsNeckCollar.exists_isCovered (h : IsNeckCollar ε j f c) (hj : IsNeckMap K ε j f)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hK : 0 < K) (hK' : K ≤ 1) (hKε : 32 * ε ≤ K)
    (hg : IsRowBump A r R g) (hR : R < 1)
    (hA : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    (hconf : ∀ u : Circle × S2, |u.2.1 0| = 1 → IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
      (fun p => (c p).2.2) (fun p => (poleMap g p.2).1) (0, u))
    (a : Z ≃ₘ^∞⟮I, (𝓡 1).prod (𝓡 2)⟯ (Circle × S2))
    (hF : F.IsHopfOver o (fun z => poleMap g (a z)) U) (hZ : IsLocallyDouble I Z)
    (hF' : F'.IsHopfOver o' (fun x => (x.2, x.1)) U')
    {c₁ : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)} (hc : ∀ p, (c₁ p).2 = (c p).2)
    (hc₁ : ∀ p : ℝ × Z, p.1 ∈ Ioo (-1 : ℝ) 1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
        (fun p => c₁ (p.1, a p.2)) p ∧
      (realLine.prod o).PreservesAt (realLine.prod o') (fun p => c₁ (p.1, a p.2)) p)
    {c' : OpenPartialHomeomorph (ℝ × Z) M} (hc' : T.cylinder.IsPositive S c')
    (h0 : ∀ z, (0, z) ∈ c'.source) {μ : ℝ × (Circle × ℂ) → M}
    (hμ : ∀ p ∈ c'.source, c' p = μ (c₁ (p.1, a p.2)))
    {V : ℝ × (Circle × ℂ) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hVμ : ∀ u, ‖(c (0, u)).2.2‖ ≤ 1 →
      F'.cylinder.toMetricBundle.IsCoveredAt G.toMetricBundle μ V (c₁ (0, u)))
    {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : ∀ x p q, W x (p * q) = W x p * W x q)
    (hWμ : ∀ u p, (c (0, u)).2 = tonguePoint ε p → -(1 / ε) ≤ p 1 →
      p 0 ^ 2 + p 2 ^ 2 + K * p 1 ≤ 9 + K ^ 2 / 8 →
        S.selfDualAlgebra.toMetricBundle.IsCoveredAt G.toMetricBundle id W (μ (c₁ (0, u)))) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) δ ×ˢ univ ⊆ c'.source ∧ ∃ n : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, n x (p * q) = n x p * n x q) ∧ F.cylinder.IsCovered G.toMetricBundle
        (c'.restrOpen (Ioo (-δ) δ ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)) n := by
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = 9 + K / (2 * ε) + K ^ 2 / 16 :=
    ⟨√(9 + K / (2 * ε) + K ^ 2 / 16), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = 9 + K / (2 * ε) + K ^ 2 / 8 :=
    ⟨√(9 + K / (2 * ε) + K ^ 2 / 8), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have hρσ : ρ < σ := by
    refine (sq_lt_sq₀ hρ0.le hσ0.le).1 ?_
    rw [hρ, hσ]
    nlinarith [sq_pos_of_pos hK]
  have hKε2 : 16 ≤ K / (2 * ε) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hρ5 : 5 < ρ := by
    refine (sq_lt_sq₀ (by norm_num) hρ0.le).1 ?_
    rw [hρ]
    nlinarith [sq_pos_of_pos hK]
  have hεσ : ε * σ ≤ 1 / 2 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).1 ?_
    have h1 : ε ^ 2 * (K / (2 * ε)) = ε * K / 2 := by field_simp
    have h2 : ε * K ≤ 1 / 100 * 1 := mul_le_mul hε' hK' hK.le (by norm_num)
    have h3 := pow_le_pow_left₀ (mul_pos hε hK).le h2 2
    have h4 := pow_le_pow_left₀ hε.le hε' 2
    rw [mul_pow] at h3
    rw [mul_pow, hσ, mul_add, mul_add, h1]
    linarith
  obtain ⟨χ, hχ, hχs, hχ1, hχ0⟩ := exists_shell hε hρ0 hρσ hεσ
  -- the shell in the slice
  let χ' (z : Z) : ℝ := χ (poleTurn (a z))
  have hχ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ' := hχ.comp (poleTurn.contMDiff.comp a.contMDiff)
  have : SimplyConnectedSpace {z | 0 < χ' z ∧ χ' z < 1} :=
    ((a.trans poleTurn).toHomeomorph.sets (s := {z | 0 < χ' z ∧ χ' z < 1})
      (t := {u | 0 < χ u ∧ χ u < 1}) rfl).toHomotopyEquiv.simplyConnectedSpace
  have hχ's : Disjoint {z | 0 < χ' z ∧ χ' z < 1} (singularSet I Z) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : (lift z : Cover I Z) ∈ regular := by
      rw [hF.isHopfSpace.mem_regular_iff, proj_lift]
      refine ⟨fun h1 => ?_, (a z).1.coe_ne_zero⟩
      rcases (poleMap_fst_eq_zero_iff hg).1 h1 with h1 | ⟨h1, h2, h3⟩
      · obtain ⟨x, hx, hxσ⟩ := hχ1 _ hz.2.le
        have h2 : |ε * x 0| = 1 := by rw [← hx.2.1]; exact h1
        have h3 := mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x 0).trans hxσ) hε.le
        rw [abs_mul, abs_of_pos hε] at h2
        rw [Real.norm_eq_abs] at h3
        linarith
      · obtain ⟨x, hx, hx4⟩ := exists_isNeckPoint hε hg hA h1 h2 h3.ge
        linarith [hχ0 _ hz.1.le x hx]
    obtain ⟨O, hO, hzO, -, hi⟩ := exists_injOn_proj h1
    exact hz' O (hO.mem_nhds hzO) hi
  -- the solid torus
  obtain ⟨V₁, hV₁, hV₁'⟩ : ∃ V₁ : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, V₁ x (p * q) = V₁ x p * V₁ x q) ∧ ∀ᶠ p in 𝓝ˢ ({0} ×ˢ {z | 0 ≤ χ' z}),
        F.cylinder.toMetricBundle.IsCoveredAt G.toMetricBundle c' V₁ p := by
    have hB : IsClosed {u | 0 ≤ χ (poleTurn u)} :=
      isClosed_le continuous_const (hχ.continuous.comp poleTurn.continuous)
    have hfar {u : Circle × S2} (hu : ∀ x, IsNeckPoint ε x (poleTurn u) → 5 ≤ ‖x‖) :
        c (0, u) = j (poleTurn u) := h.apply_zero u hu
    have hN : IsOpen {u : Circle × S2 | ∀ x, IsNeckPoint ε x (poleTurn u) → 5 < ‖x‖} := by
      have h1 {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 5) : |ε * x 0| < 1 := by
        have h2 := mul_le_mul hε' ((PiLp.norm_apply_le x 0).trans hx) (norm_nonneg _) (by norm_num)
        rw [abs_mul, abs_of_pos hε]
        exact h2.trans_lt (by norm_num)
      have h2 : IsClosed (poleTurn ⁻¹' (neckPoint ε '' closedBall 0 5)) := by
        refine (((isCompact_closedBall _ _).image_of_continuousOn fun x hx => ?_).isClosed).preimage
          poleTurn.continuous
        exact (contMDiffAt_neckPoint (h1 (mem_closedBall_zero_iff.1 hx))).continuousAt
          |>.continuousWithinAt
      convert h2.isOpen_compl using 1
      ext u
      refine ⟨?_, fun hu x hx => ?_⟩
      · rintro hu ⟨x, hx, hxu⟩
        rw [mem_closedBall_zero_iff] at hx
        exact (hu x (hxu ▸ isNeckPoint_neckPoint (h1 hx))).not_ge hx
      · by_contra hx5
        exact hu ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hx5), hx.eq_neckPoint.2.symm⟩
    obtain ⟨V₀, hV₀, hV₀'⟩ := exists_isCoveredAt_torus hg hR a.contMDiff hF hF' hc₁ hB
      (by
        filter_upwards [hN.mem_nhdsSet.2 fun u hu x hx => hρ5.trans_le (hχ0 _ hu x hx)] with u hu
        obtain ⟨-, h1, κ, hκ, h2, -⟩ := hj.apply (poleTurn u)
        rw [hc, hfar fun x hx => (hu x hx).le]
        refine ⟨h1, κ, hκ, h2.trans ?_⟩
        rw [(poleTurn_apply u).2]
        refine Complex.ext ?_ ?_ <;> simp)
      (fun u hu h1 h2 => by
        by_contra h3
        obtain ⟨x, hx, hx4⟩ := exists_isNeckPoint hε hg hA h1 h2 (not_lt.1 h3)
        linarith [hχ0 _ hu x hx])
      (fun u _ hu => by simpa only [hc] using hconf u hu)
    refine ⟨fun p => (V₀ p).trans (V (c₁ (p.1, a p.2))), fun x p q => by simp [hV₀, hV], ?_⟩
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain rfl : t = 0 := ht
    have h1 : ‖(c (0, a z)).2.2‖ ≤ 1 := by
      rw [hfar fun x hx => hρ5.le.trans (hχ0 _ hz x hx)]
      exact hj.norm_snd_le_one hε hρ0.le (by rw [hρ]; linarith [sq_nonneg K]) hK (hχ0 _ hz)
    have h2 := hV₀'.filter_mono (nhds_le_nhdsSet (mk_mem_prod (mem_singleton (0 : ℝ)) hz))
    have h3 : ContinuousAt (fun p : ℝ × Z => c₁ (p.1, a p.2)) (0, z) :=
      (hc₁ (0, z) (by norm_num)).1.contMDiffAt.continuousAt
    filter_upwards [h2, h3.eventually (hVμ _ h1).eventually, c'.open_source.mem_nhds (h0 z)] with
      p hp hp' hps
    exact (hp'.trans hp rfl).congr (eventually_of_mem (c'.open_source.mem_nhds hps) hμ)
  -- the ball
  obtain ⟨V₂, hV₂, hV₂'⟩ : ∃ V₂ : ℝ × Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, V₂ x (p * q) = V₂ x p * V₂ x q) ∧ ∀ᶠ p in 𝓝ˢ ({0} ×ˢ {z | χ' z ≤ 1}),
        F.cylinder.toMetricBundle.IsCoveredAt G.toMetricBundle c' V₂ p := by
    obtain ⟨A', hA', V', hVA', hV', hFV'⟩ := exists_isCovered_formAlgebra a hF.toIsHopfBy
      hF.isHopfMap hF.isHopfSpace hF.isOver hZ
    obtain ⟨U₁, hU₁, hU₁', -⟩ := hc'.exists_isCovered_selfDualAlgebra
    refine ⟨fun p => ((V' p.2).trans (U₁ p)).trans (W (c' p)), fun x p q => ?_, ?_⟩
    · simp [hV', hU₁, hW]
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain rfl : t = 0 := ht
    obtain ⟨x, hx, hxσ⟩ := hχ1 _ hz
    have h1 : z ∈ A' := by
      refine hVA' z ?_
      have h1 : ‖ε • x‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact (mul_le_mul_of_nonneg_left hxσ hε.le).trans hεσ
      rwa [hx.neckCoord_eq (by linarith)]
    have h2 : S.selfDualAlgebra.toMetricBundle.IsCoveredAt G.toMetricBundle id W (c' (0, z)) := by
      obtain ⟨v, hv, hv'⟩ := h.exists_eq hj (a z)
      obtain ⟨y, hy, hyσ⟩ : ∃ y, IsNeckPoint ε y v ∧ ‖y‖ ≤ σ := by
        rcases hv' with rfl | ⟨⟨y, hy, hy5⟩, -⟩
        exacts [⟨x, hx, hxσ⟩, ⟨y, hy, by linarith⟩]
      obtain ⟨p, hp, hp1, hp2⟩ := hj.exists_tonguePoint hε hε' hK hK' hεσ hy hyσ
      rw [hμ _ (h0 z)]
      refine hWμ _ p (hv ▸ hp) hp1 (hp2.trans (max_le (by nlinarith) ?_))
      rw [hσ]
      linarith
    filter_upwards [c'.open_source.mem_nhds (h0 z),
      (c'.continuousAt (h0 z)).eventually h2.eventually,
      continuous_snd.continuousAt.eventually (hA'.mem_nhds h1)] with p hp hp' hpA using
        QuaternionBundle.isCoveredAt_of_forms hFV' hc' hU₁' hp hpA hp'
  exact QuaternionBundle.exists_isCovered_near hZ h0
    (hχ'.comp hF.isHopfSpace.contMDiff_proj) hχ's hV₂ hV₁ hV₂' hV₁'

end FurtherProofs.SingularCube
