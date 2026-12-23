/-
The bounds on the low triangles of long necks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsBump
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckTriangle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The bounds on the triangles of long necks

For small discs about the marked points and small parameters all low triangles of a long neck are
bounded: in terms of a bound on the domains of the triple they have bounded multiplicities and area,
a lift of the sum with Dirichlet integral at most `3 / 4`, and off boundedly many squares of given
size they are split, with the sum near the cross.

## Main definitions

* `FurtherProofs.NeckTriangles.NeckTriangle.IsBounded`: the bounds.

## Main results

* `FurtherProofs.NeckTriangles.eventually_isBounded`: all low triangles are bounded.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The bounds on a low triangle of a long neck of neck multiplicity `k`. -/
structure NeckTriangle.IsBounded {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
    {y : D.Generator 1 2} {v : D.Generator 0 2} (X : NeckTriangle S B C O ρ t x y v) (k M : ℕ)
    (δ : ℝ) : Prop where
  /-- The class comes from one of the triple and is `k` at the neck. -/
  exists_class : ∃ (g : ModelSurface X.c → ℤ) (ψ : D.TriClass x y v) (f : D.Surface → ℤ) (μ m : ℤ),
    HS.IsTriangleMultiplicities (X.model.curve 0) (X.model.curve 1) (X.model.curve 2) X.ψ' g ∧
    HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2) ψ f ∧
    IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) ψ μ ∧
    X.index = μ + 2 * m + T.triangleIndex (X.corner 0) (X.corner 1) (X.corner 2) ∧
    (∀ p ∈ (oldMap X.c).source, p ∉ circleUnion D → g (oldMap X.c p) = f p + m) ∧
    f (X.c.point 0) + m = k
  /-- The area. -/
  area_le : ∫⁻ z in ball (0 : ℂ) 1,
    ENNReal.ofReal (areaDensity X.data.metric (diskExtension X.u) z) ≤ C * M
  /-- The lift. -/
  exists_lift : ∃ F : ℂ → ℂ,
    IsTorusLift (ENNReal.ofReal (3 / 4)) (ENNReal.ofReal (3 / 4)) X.sum F
  /-- The squares. -/
  exists_squares : ∀ q : ℂ, q = 1 ∨ q = -Complex.I → ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ,
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z δ →
      X.IsSplitAt (discChart q (z.1 + z.2 * Complex.I))

/-- **The bounds of long necks.** -/
theorem eventually_isBounded (S : TripleSetup Δ J K V T) (hk : D.k = 1) {N : ℕ}
    (hN : HasLowTriangleBound D V N) {b : ℕ → ℕ} (hb : T.HasOldTriangles b) (hT : T.IsThin) (B : ℝ)
    (C : ℝ≥0) (O : Set (SymmetricProductSpace D.Surface D.d)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2,
      ∀ X : NeckTriangle S B C O p.1 p.2 x y v, ∃ k ≤ N, X.IsBounded k (N + b N) δ := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨C₁, hC₁, hbump₁⟩ := exists_neck_bump (X := D.Surface)
  obtain ⟨C₂, hC₂, hbump₂⟩ := exists_torusDisc_bump (X := D.Surface)
  set M : ℕ := N + b N with hM
  set R : ℝ := min T.radius 1 with hR
  have hR0 : 0 < R := lt_min T.radius_pos one_pos
  set r : ℝ := min δ 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set m : ℝ := 4 * (2 * M : ℕ) + 5 with hm
  have hm0 : 0 < m := by positivity
  set δ' : ℝ := r / m with hδ'
  have hδ'0 : 0 < δ' := div_pos hr0 hm0
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_trans (by norm_num) Real.pi_gt_three.le :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    exact sub_pos.2 this
  set bound : ℝ := min (1 / 4) (r * (1 - Real.cos (1 / 4)) ^ 8 / 2 ^ 18) with hbound
  have hbound0 : 0 < bound := by positivity
  have hsmall : ∀ (C' : ℝ) {f : ℝ → ℝ}, Tendsto f (𝓝[>] 0) atTop →
      ∀ᶠ t : ℝ in 𝓝[>] 0, 16 * ((D.d + 1 : ℕ) * M * (C' / f t)) < δ' := fun C' f hf => by
    have := (((tendsto_const_nhds (x := C')).div_atTop hf).const_mul
      ((D.d + 1 : ℕ) * M : ℝ)).const_mul 16
    rw [mul_zero, mul_zero] at this
    exact this.eventually_lt_const hδ'0
  have hsmallE : ∀ᶠ t : ℝ in 𝓝[>] 0, (C : ℝ) * t * (C * M) < bound := by
    have h : Continuous fun t : ℝ => (C : ℝ) * t * (C * M) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [mul_zero, zero_mul] at this
    exact this.eventually_lt_const hbound0
  have hlog : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlogR : Tendsto (fun t : ℝ => Real.log (R / t)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hR0)
  filter_upwards [((hsmall C₂ hlogR).and (Ioo_mem_nhdsGT hR0)).prod_mk
      (hsmallE.and (hsmall C₁ hlog))] with ⟨ρ, t⟩ ⟨⟨hρI, hρ, hρR⟩, hEt, htI⟩ x hx y hy v hv X
  dsimp only at X hρI hρ hρR hEt htI
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  have : ConnectedSpace X.model.Surface := X.model.isOfType.connectedSpace
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities X.ψ'
  obtain ⟨ψ, f, μ, m', k, hf, hμ, hμeq, hold, hk', hkN, hgM⟩ := hb.exists_class hk hN Δ hfam hx hy
    hv X.x'_eq X.y'_eq X.v'_eq ⟨_, X.mem⟩ X.isTriangleIndex X.index_le hg
  have hgM' : ∀ p ∉ circleUnion X.model, g p ≤ M := fun p hp => by exact_mod_cast hgM p hp
  refine ⟨k, hkN, ⟨g, ψ, f, μ, m', hg, hf, hμ, hμeq, hold, hk'⟩, X.area_le hg hgM', ?_,
    fun q hq => ?_⟩
  · obtain ⟨F, hF⟩ := X.exists_lift hg hgM' hT.hasSmallLifts
    have hE := hEt.trans_le (min_le_left _ _)
    exact ⟨F, hF.continuousOn, hF.proj_eq, hF.differentiableAt,
      fun q hq => (hF.dirichlet_le q hq).trans (ENNReal.ofReal_le_ofReal
          (le_sub_iff_add_le.1 (hE.le.trans (by norm_num)))),
      fun q hq => (hF.dirichlet_off_le q hq).trans (ENNReal.ofReal_le_ofReal
          (hE.le.trans (by norm_num)))⟩
  have hI₁ : 0 ≤ C₁ / -Real.log t := div_nonneg hC₁ (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le))
  have hRπ : R ≤ Real.pi := (min_le_right _ _).trans (le_trans (by norm_num) Real.pi_gt_three.le)
  refine X.exists_squares hg hgM' hT (I := max (C₁ / -Real.log t) (C₂ / Real.log (R / ρ)))
    (le_max_of_le_left hI₁) (fun n hn => ?_) (min_le_left _ _) hRπ hρ hρR (fun i => ?_) hr0
    ((div_le_one₀ zero_lt_two).2 ((min_le_right δ (1 : ℝ)).trans one_le_two)) hδ'0
        (by rw [← hm, hδ', mul_div_cancel₀ _ hm0.ne'])
    (by linarith [min_le_left δ (1 : ℝ)]) ?_ (hEt.trans_le ((min_le_left _ _).trans (by norm_num)))
    ?_ hq
  · obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hbump₁ X.c S.coord _ hC.shrunk t ht ht1 n (by omega)
      (by linarith [hC.four_mul_le_pow (m := n + 1) (by omega), pow_pos ht 20])
    exact ⟨ψ, a1, a2, a3, a4, a5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  · obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hbump₂ X.c X.target (T.mark i) ρ R hρ hρR hRπ fun w hw =>
      crossNbhd_mono (by norm_num) (T.markDiscs_subset ⟨w, mem_iUnion.2 ⟨i, ball_subset_closedBall
        (ball_subset_ball (by linarith [min_le_left T.radius 1, T.radius_pos]) hw)⟩, rfl⟩)
    exact ⟨ψ, a1, a2, a3, a4, a5.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · rcases max_choice (C₁ / -Real.log t) (C₂ / Real.log (R / ρ)) with h | h <;> rw [h]
    exacts [htI, hρI]
  · have := (lt_div_iff₀ (by norm_num)).1 (hEt.trans_le (min_le_right _ _))
    linarith

end FurtherProofs.NeckTriangles

end
