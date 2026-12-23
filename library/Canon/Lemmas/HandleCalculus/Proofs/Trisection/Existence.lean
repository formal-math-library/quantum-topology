/-
Trisections exist.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Upper
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.BoxesExist
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Model
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Side
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.SoftCuts
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.TubeSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.SoftPieces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.CutSublevel
import Canon.Manifold.OrientedManifold

/-!
# Trisections exist

A closed connected oriented four-manifold has a Morse function in normal form about the zeros of
index two.  Its level below them is a connected three-manifold with the tubes of these zeros, and a
good side of the tubes in normal form near their cores gives walls whose pieces are models and
whose faces are handlebodies.  The pieces are those of tubes of a node of the field.

## Main results

* `HandleCalculus.Trisect.exists_isTubedTriple_isTrisection`: a node with a triple which is a
  trisection.
* `HandleCalculus.Trisect.exists_isTrisection_oriented`: trisections exist.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- **A node with a triple which is a trisection.** -/
theorem exists_isTubedTriple_isTrisection (o : ManifoldOrientation (𝓡 4) M) :
    ∃ (f : M → ℝ) (X : M → E4) (φ : ℝ → M → M) (Nd : Node M) (T : Fin 3 → Set M) (g : ℕ)
      (k : Fin 3 → ℕ), IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f X ∧ IsFieldNode X φ Nd ∧
        IsTubedTriple X φ Nd.cut Nd.tube T ∧ IsTrisection g k T := by
  obtain ⟨f, X, φ, m, C, a, hD, hlin, hh, hv₀, hneg, hcen, hno⟩ := exists_isBoxData o
  have ha := hD.pos
  have ha4 := hD.lt_quarter
  have hX := hD.pseudoGradient
  have hφ := hD.isFlow
  set h : M → ℝ := fun x => f x + a
  have hlow : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1) := fun p i hp => (hneg p i hp).1
  obtain ⟨N, κ, hN, hκ⟩ := exists_connected_levelCopy o hD.morse hX hlin hh hlow
  -- boxes whose sides cross the level
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt a) hsa.ne')).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  set c₁ : Fin m → ℂ × ℂ → M := fun i q => C i (Real.sqrt a • q.1, q.2)
  have hL : ∀ p ∈ boxDomain,
      ((Real.sqrt a • p.1, p.2) : ℂ × ℂ) ∈ (boxDomain : Set (ℂ × ℂ)) := fun p hp => ⟨by
    rw [norm_smul, Real.norm_of_nonneg hsa.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hsa1).trans_lt hp.1, hp.2⟩
  have hc₁ : ∀ i, IsFlowBox φ (c₁ i) := fun i => isFlowBox_precomp (hD.box i) L hL fun t p => by
    show boxFlow t (Real.sqrt a • p.1, p.2) =
      (Real.sqrt a • (boxFlow t p).1, (boxFlow t p).2)
    simp only [boxFlow_apply, smul_comm (Real.sqrt a)]
  have hdis₁ : Pairwise fun i j => Disjoint (c₁ i '' boxDomain) (c₁ j '' boxDomain) :=
    fun i j hij => (hD.disjoint hij).mono (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hL q hq, rfl⟩)
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hL q hq, rfl⟩)
  have hcore : ∀ i u, ‖u‖ = 1 → c₁ i (u, 0) ∈ IsFlowCut.crossed φ h := fun i u hu => by
    refine ⟨0, ?_⟩
    show f (φ 0 (C i (Real.sqrt a • u, 0))) + a = 0
    rw [hφ.map_zero, hD.apply_box i _ (hL (u, 0) ⟨by rw [hu]; norm_num, by simp⟩)]
    simp [hu, Real.sq_sqrt ha.le]
  obtain ⟨δ₀, hδ₀, hδ₁, hcr, honce⟩ := exists_good_scale hh hφ hc₁ hdis₁ hcore
  set c : Fin m → ℂ × ℂ → M := fun i q => c₁ i (q.1, δ₀ • q.2)
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ₀ • q.2‖ < δ₀ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ₀.le]
    exact mul_lt_of_lt_one_right hδ₀ hq
  have hc : ∀ i, IsFlowBox φ (c i) := fun i => isFlowBox_scale (hc₁ i) hδ₀ hδ₁
  have hcs : ∀ i, IsCrossedSide φ h (c i) := fun i q h1 h2 => hcr i (q.1, δ₀ • q.2) h1 (hlt q h2)
  have htubes := isTubeSystem_sideTube hh hφ hc hcs fun i j q q' h1 h2 h1' h2' t ht => by
    obtain ⟨hij, e⟩ :=
      honce i j (q.1, δ₀ • q.2) (q'.1, δ₀ • q'.2) h1 (hlt q h2) h1' (hlt q' h2') t ht
    simp only [Prod.mk.injEq] at e
    exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ₀.ne' e.2)⟩
  have hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain) :=
    fun i j hij => by
    refine (hdis₁ hij).mono ?_ ?_ <;>
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(q.1, δ₀ • q.2), ⟨hq.1, ?_⟩, rfl⟩
      show ‖δ₀ • q.2‖ < 2
      rw [norm_smul, Real.norm_of_nonneg hδ₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hδ₁).trans_lt hq.2
  have hcen' : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p := fun p => by
    simpa [c, c₁, Prod.mk_zero_zero] using hcen p
  set Nd : Node M := ⟨h, m, fun i => sideTube φ h (c i)⟩
  have hNd : IsFieldNode X φ Nd := ⟨hX.contMDiff_field, hφ, hlin, hh, hlow, hno, htubes,
    c, hc, hdis, hcen', fun i s w => ⟨_, rfl⟩⟩
  -- the tubes in the copy and the side
  obtain ⟨hS, hSt⟩ := hκ.exists_isTubes hh htubes
  set S := fun i p => invFun κ (sideTube φ h (c i) p)
  have hside : ∀ i s w, ∃ t, φ t (c i (boxSide (s, w))) = κ (S i (s, w)) := fun i s w =>
    ⟨_, (hSt i (s, w)).symm⟩
  obtain ⟨gT, hgT⟩ := exists_isTubeFun hS (ρ := 3 / 4) (by norm_num)
  obtain ⟨A, u, K, hA, hu, hgood, hureg, hgerm, hulow, hK, hKc, hKu, hKS, hKcrit⟩ :=
    exists_tubedSide hS hgT one_pos
  obtain ⟨ν, τ, κ₀, B, hTS, hνκ⟩ := exists_isTubeSide (S := S) hD hh hκ hδ₀ hside hu hA
    hureg (fun i s w hw => by rw [hgerm i s w hw, one_mul]) hulow hK hKc hKu hKS hKcrit
  -- a long push
  obtain ⟨s₀, hmodel⟩ := hTS.exists_model_image_middleCorner hD o
  obtain ⟨S₁, hS₁⟩ := hD.exists_forall_mem_box
  have hexp : Tendsto (fun s : ℝ => Real.exp (-(2 * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  obtain ⟨s, hs, hsS, hsτ, hsA⟩ := ((eventually_ge_atTop s₀).and ((eventually_ge_atTop S₁).and
    (((hexp.const_mul (2 * a)).eventually
        (eventually_le_nhds (by rw [mul_zero]; exact hTS.width_pos))).and
      ((hexp.const_mul (4 * a ^ 2 * B)).eventually
        (eventually_lt_nhds (by rw [mul_zero]; exact hA)))))).exists
  set v : M → ℝ := fun x => f (φ s x) - a
  have hvs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ v :=
    (hD.morse.1.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).sub contMDiff_const
  have hv : IsFlowCut X v := ⟨hvs, fun x hx => by
    have h1 := hφ.hasDerivAt_comp (hv₀.contMDiff.mdifferentiable (by simp)) x s
    have h2 : HasDerivAt (fun t => v (φ t x))
        (differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => f y - a) (φ s x) (X (φ s x))) 0 := by
      have h3 := HasDerivAt.comp_of_eq (h₂ := fun r => f (φ r x) - a) (0 : ℝ) h1
        ((hasDerivAt_id (0 : ℝ)).const_add s) (by simp)
      simpa [v, comp_def, ← hφ.map_add] using h3
    rw [hφ.differential_eq_of_hasDerivAt hvs h2]
    exact hv₀.pos _ hx⟩
  have hvneg : ∀ p i, IsLinearZero X p i → (v p < 0 ↔ i ≤ 2) := fun p i hp => by
    show f (φ s p) - a < 0 ↔ i ≤ 2
    rw [hφ.eq_self_of_field_eq_zero hX.contMDiff_field hp.field_eq_zero]
    exact (hneg p i hp).2
  have hA' : (Corner.mk h ν v).IsOf X φ :=
    { flow := fun _ => isConvergentFlow_of_isPseudoGradient hD.morse hX hφ hlin
      cut_level := isCutFamily_const hX.contMDiff_field hh
      rated_side := isRatedFamily_const hX.contMDiff_field hTS.contMDiff
      cut_top := isCutFamily_const hX.contMDiff_field hv
      level_neg_iff := fun _ => hlow
      top_neg_iff := fun _ => hvneg
      indep := fun _ x hx hx0 => hκ.linearIndependent_extension hh hTS.contMDiff hνκ
        (fun q hq e => hureg q ⟨hu.mdifferentiableAt (by simp), e⟩ hq) hx hx0
      top_pos := fun _ x (hx : f x + a = 0) hx0 => by
        by_contra! hle
        have hle' : f (φ s x) - a ≤ 0 := hle
        obtain ⟨i, z, rfl, hz1, hz2, hz⟩ := hS₁ s hsS x (by linarith) (by linarith)
        have he : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hY : ‖z.2‖ ^ 2 ≤ 2 * a * Real.exp (-(2 * s)) := by
          calc ‖z.2‖ ^ 2 = ‖z.2‖ ^ 2 * Real.exp (2 * s) * Real.exp (-(2 * s)) := by
                rw [mul_assoc, he, mul_one]
            _ ≤ _ := by gcongr
        change 0 ≤ ν (C i z) at hx0
        rw [hTS.apply_box i z (mem_boxDomain_of_sq (by linarith) (by linarith))
          (by rw [hx, abs_zero]; exact hTS.depth_pos) (hY.trans hsτ), boxTube] at hx0
        have := mul_le_mul_of_nonneg_left (mul_le_mul hz1.le hY (sq_nonneg _) (by linarith))
          hTS.factor_pos.le
        nlinarith }
  -- scale, radius and straight walls
  obtain ⟨δt, hδt, hthin⟩ := IsCornerFamily.exists_isThinScale hA'
  obtain ⟨δ, hmodel', hδ⟩ := ((hmodel s hs).and (Ioc_mem_nhdsGT hδt)).exists
  obtain ⟨η₀, hη₀, hsubη⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (IsCornerFamily.eventually_isWallSystem hA' (δ := fun _ => δ) continuous_const
      (hthin δ hδ))
  obtain ⟨η, hmodel'', hη⟩ := (hmodel'.and (Ioc_mem_nhdsGT hη₀)).exists
  set A₀ : Corner M := ⟨h, ν, v⟩
  have hscale : IsScale X φ A₀ δ η := ⟨hη.1, hδ.1,
    fun δ' h' => hthin δ' ⟨h'.1, h'.2.trans hδ.2⟩ (),
    fun η' h' => hsubη ⟨h'.1, h'.2.trans hη.2⟩ ()⟩
  have hW₀ : IsWallSystem X φ (A₀.walls δ η) := hscale.walls η ⟨hη.1, le_rfl⟩
  obtain ⟨W, hW, hWs, hWp, hWr, hWt, hWsign⟩ := hW₀.exists_isStraight
  have hleft : {q | W.left (κ q) < 0} = {q | u q < 0} := by
    ext q
    show W.left (κ q) < 0 ↔ u q < 0
    have e : (A₀.walls δ η).left (κ q) = δ * u q := by
      show h (κ q) + δ * ν (κ q) = δ * u q
      rw [hνκ, show h (κ q) = 0 from hκ.apply_eq_zero q, zero_add]
    rw [← not_le, (hWsign _).2, e, not_le]
    exact ⟨fun hlt => neg_of_mul_neg_right hlt hδ.1.le, fun hlt => mul_neg_of_pos_of_neg hδ.1 hlt⟩
  obtain ⟨g, hfaces⟩ := hW.exists_faces_of_isGoodSide o hκ.contMDiff hκ.injective
    hκ.mfderiv_injective (hWr ▸ hκ.range_eq) hS hc hcen' hside (ρ := 3 / 4) (by norm_num) hgT
    (hleft ▸ hgood)
  -- the softened pieces
  obtain ⟨k, -, hT⟩ := hW.isRegular.exists_isTrisection (fun _ => hW.left_eq_zero) hWs
    (K := fun _ => univ) hfaces fun cc => by
      have h0 := eventually_isFlowCut_softMax hφ hX.contMDiff_field hW.cut_left hW.cut_right
        (σ := 1) (Or.inl rfl)
      have h2 := eventually_isFlowCut_softMax hφ hX.contMDiff_field hW.cut_top hW.cut_left
        (σ := -1) (Or.inr rfl)
      fin_cases cc
      · refine (h0.mono fun ε ⟨hcut, hz⟩ => ?_).frequently
        obtain ⟨k, G, hG, hGi, hGs⟩ := exists_model_image_of_isFlowCut o hD.morse hX hlin hcut
          fun p i hp => by
            have := hz p hp.field_eq_zero
            simp only [one_mul] at this ⊢
            rw [this, hW.left_neg_iff p i hp, hW.right_neg_iff p i hp, and_self]
        refine ⟨k, trivial, G, hG, hGi, hGs.trans ?_⟩
        ext x
        simp [WallTriple.softPiece, WallTriple.pieceForm]
      · refine (hmodel''.mono fun ε ⟨k, G, hG, hGi, hGs⟩ =>
          ⟨k, trivial, G, hG, hGi, hGs.trans ?_⟩).frequently
        ext x
        simp [WallTriple.softPiece, WallTriple.pieceForm, hWr, hWt, middleCorner, Corner.walls,
          builtWalls, A₀, h, v]
      · refine (h2.mono fun ε ⟨hcut, hz⟩ => ?_).frequently
        obtain ⟨k, G, hG, hGi, hGs⟩ := exists_model_image_superlevel o hD.morse hX hlin hcut
          fun p i hp => by
            have hne := hcut.ne_zero_of_field_eq_zero hp.field_eq_zero
            have h' := hz p hp.field_eq_zero
            have ht := hW.cut_top.ne_zero_of_field_eq_zero hp.field_eq_zero
            have hl := hW.cut_left.ne_zero_of_field_eq_zero hp.field_eq_zero
            have h1 := hW.left_neg_iff p i hp
            have h2' := hW.top_neg_iff p i hp
            simp only [neg_mul, one_mul] at hne h' ⊢
            rw [neg_lt_zero]
            constructor
            · intro hpos
              by_contra hi
              refine hpos.not_gt (h'.2 ⟨?_, ?_⟩) <;> rw [neg_lt_zero]
              · exact ht.lt_or_gt.resolve_left fun e => hi (h2'.1 e)
              · exact hl.lt_or_gt.resolve_left fun e => hi ((h1.1 e).trans one_le_two)
            · intro hi
              refine lt_of_le_of_ne (not_lt.1 fun e => ?_) fun e => hne (by rw [← e, neg_zero])
              exact (h'.1 e).1.not_ge (neg_nonneg.2 (h2'.2 hi).le)
        refine ⟨k, trivial, G, hG, hGi, hGs.trans ?_⟩
        ext x
        simp [WallTriple.softPiece, WallTriple.pieceForm]
  refine ⟨f, X, φ, Nd, (A₀.walls δ η).piece, g, k, hD.morse, hX, hNd, ⟨?_, N, κ, S, gT,
    {q | u q < 0}, ν, v, hN, hκ, hS, hSt, hgT, hgood, ⟨hA', δ, η, hscale, rfl⟩,
    fun q => by rw [hνκ]; rfl⟩, hWp ▸ hT⟩
  exact (twoSet_subset_core hNd).trans (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
    (singleton_subset_iff.2 (mem_ball_self (by norm_num)))))

/-- **Trisections exist**: the first part of the theorem of Gay and Kirby. -/
theorem exists_isTrisection_oriented (X : Manifold.OrientedManifold.{0} (𝓡 4))
    [CompactSpace X.carrier] [ConnectedSpace X.carrier] :
    ∃ (g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set X.carrier), IsTrisection g k T :=
  let ⟨_, _, _, _, T, g, k, _, _, _, _, hT⟩ :=
    exists_isTubedTriple_isTrisection X.orientation.toOther
  ⟨g, k, T, hT⟩

end HandleCalculus.Trisect

end
