/-
The bounds on the low discs of long necks.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckBigon
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleBounds

/-!
# The bounds on the discs of long necks

For small discs about the marked points and small parameters all low discs of a long neck are
bounded: in terms of a bound on the domains of the pairs they have bounded multiplicities and area,
and off boundedly many squares of given size they are split, with the sum near the cross.  The sum
has a lift to the plane with Dirichlet integral less than `π / 4`, and as small as we please if the
index of the torus at the corners is not one.

## Main definitions

* `FurtherProofs.NeckTriangles.NeckBigon.IsBounded`: the bounds.

## Main results

* `FurtherProofs.NeckTriangles.eventually_isBounded_bigon`: all low discs are bounded.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The bounds on a low disc of a long neck of neck multiplicity `k`. -/
structure NeckBigon.IsBounded {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {i j : Fin 3} {x y : D.Generator i j}
    (X : NeckBigon S B C O ρ t x y) (k M : ℕ) (δ : ℝ) : Prop where
  /-- The class comes from one of the pair and is `k` at the neck. -/
  exists_class : ∃ (g : ModelSurface X.c → ℤ) (φ : D.DiscClass x y) (f : D.Surface → ℤ) (μ m : ℤ),
    IsDomain (range ∘ X.model.curve i) (range ∘ X.model.curve j) X.φ' g ∧
    IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f ∧
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ ∧
    X.index = μ + 2 * m + T.discIndex i j (X.corner 0) (X.corner 1) ∧
    (∀ p ∈ (oldMap X.c).source, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j) →
      g (oldMap X.c p) = f p + m) ∧
    f (X.c.point 0) + m = k
  /-- The area. -/
  area_le : ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
    (areaDensity X.data.metric (stripForm X.u ∘ Complex.equivRealProdCLM) z) ≤ C * M
  /-- The lift. -/
  exists_lift : ∃ L : C(closedBall (0 : ℂ) 1, ℂ),
    (∀ z, AngleTorus.proj (L z) =
      torusSum (pinchMap X.c (neckFunction S.coord X.β (t ^ 20))) (X.u z)) ∧
    ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (stripForm L) z) <
      ENNReal.ofReal (Real.pi / 4) ∧
    (T.discIndex i j (X.corner 0) (X.corner 1) ≤ 0 →
      ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (stripForm L) z) ≤ ENNReal.ofReal δ)
  /-- The squares. -/
  exists_squares : ∃ Z : Fin ((2 + T.size) * M) → ℝ × ℝ,
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z δ → X.IsSplitAt z

/-- **The bounds of long necks.** -/
theorem eventually_isBounded_bigon (S : TripleSetup Δ J K V T) (hk : D.k = 1) {N : ℕ}
    (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N) {b' : ℕ → ℕ}
    (hb' : T.HasOldDiscs b') (hT : T.IsThin) {b : ℝ} (hb : 0 < b) (hTb : T.HasSmallBigons b)
    (hb4 : 2 * b ≤ (1 - Real.cos (1 / 4)) / 2) (B : ℝ) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace D.Surface D.d)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ i j, ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ X : NeckBigon S B C O p.1 p.2 x y, ∃ k ≤ N, X.IsBounded k (N + b' N) δ := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨C₁, hC₁, hbump₁⟩ := exists_neck_bump (X := D.Surface)
  obtain ⟨C₂, hC₂, hbump₂⟩ := exists_torusDisc_bump (X := D.Surface)
  set M : ℕ := N + b' N with hM
  set R : ℝ := min T.radius 1 with hR
  have hR0 : 0 < R := lt_min T.radius_pos one_pos
  set r : ℝ := min δ 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set m : ℝ := 4 * (2 * M : ℕ) + 5 with hm
  have hm0 : 0 < m := by positivity
  set δ' : ℝ := r / m with hδ'
  have hδ'0 : 0 < δ' := div_pos hr0 hm0
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three] :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  set bound : ℝ := min (min (1 / 8) δ) (r * (1 - Real.cos (1 / 4)) ^ 8 / 2 ^ 18) with hbound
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
      (hsmallE.and (hsmall C₁ hlog))] with ⟨ρ, t⟩ ⟨⟨hρI, hρ, hρR⟩, hEt, htI⟩ i j x hx y hy X
  dsimp only at X hρI hρ hρR hEt htI
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  have hE := hEt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have : ConnectedSpace X.model.Surface := X.model.isOfType.connectedSpace
  obtain ⟨g, hg⟩ := exists_isDomain X.φ'
  obtain ⟨φ, f, μ, m', k, hf, hμ, hμeq, hold, hk', hkN, hgM⟩ := hb'.exists_class hk X.lt
    (hN i j X.lt) hx hy X.x'_eq X.y'_eq X.isMaslovIndex X.index_le hg
    (X.isNeckTriple.path i j X.lt) X.mem
  have hgM' : ∀ p ∈ offCurves (range ∘ X.model.curve i) (range ∘ X.model.curve j), g p ≤ M :=
    fun p hp => by exact_mod_cast hgM p hp
  refine ⟨k, hkN, ⟨g, φ, f, μ, m', hg, hf, hμ, hμeq, hold, hk'⟩,
    X.isNeckTriple.disc_area_le X.lt X.mem hg hgM', ?_, ?_⟩
  · obtain ⟨L, hL, -, hdir, -⟩ :=
      X.isNeckTriple.exists_disc_lift X.lt X.mem hg hgM' hb hTb X.x'_eq X.y'_eq
    refine ⟨L, hL, hdir.trans_lt ?_, fun h0 => hdir.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have hcos1 : 1 - Real.cos (1 / 4) ≤ 1 := by
        linarith [Real.cos_nonneg_of_mem_Icc (x := 1 / 4) ⟨by linarith [Real.pi_gt_three],
          by linarith [Real.pi_gt_three]⟩]
      split_ifs <;> linarith [Real.pi_gt_three]
    · rw [if_pos h0, add_zero]
      exact hEt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hI₁ : 0 ≤ C₁ / -Real.log t := div_nonneg hC₁ (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le))
  have hRπ : R ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_gt_three])
  refine X.exists_squares hg hgM' hT hb hTb hb4
    (I := max (C₁ / -Real.log t) (C₂ / Real.log (R / ρ))) (le_max_of_le_left hI₁)
    (fun n hn => ?_) (min_le_left _ _) hRπ hρ hρR (fun i => ?_) hr0
    (by linarith [min_le_right δ (1 : ℝ)]) hδ'0 (by rw [← hm, hδ', mul_div_cancel₀ _ hm0.ne'])
    (by linarith [min_le_left δ (1 : ℝ)]) ?_ (hE.trans (by norm_num)) ?_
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
