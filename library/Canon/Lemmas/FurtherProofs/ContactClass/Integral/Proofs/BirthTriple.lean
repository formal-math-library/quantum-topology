/-
Lemmas only: signed triples of small fingers on a diagram.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.GuardedFinger
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedTriple
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusIsotopy

/-!
# Small fingers make signed triples

On a diagram with one basepoint the two waves of a small finger at a tangency of guarded cores make
with the first family a signed triple, for sets of generators that triangles between the waves
respect (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Proposition 2.2, Theorem 7.3 and Proposition 9.8).

## Main results

* `FurtherProofs.ContactClass.exists_class_of_waves`: the top of two waves has the highest degree.
* `FurtherProofs.ContactClass.exists_isSignedTriple_of_birth`: the triple of one finger.
* `FurtherProofs.ContactClass.eventually_isSignedTriple_waves`: the triples of small fingers.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Degeneration FloerTheory FloerTheory.Differences
open FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve wave topPoint topPoint_mem
  withCircles)
open FarFloer.Signs (IsTangencyAt IsBirthCrossing IsGraphLens openGraphLens HasWaveRegion
  moveTriple)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The top of two waves has the highest degree**: classes of index at least zero off the
basepoints lead from it to every generator. -/
theorem exists_class_of_waves {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) {θ : D.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) (y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧ 0 ≤ μ := by
  obtain ⟨G', h, htop⟩ := Isotopy.exists_isBandPair_wave hG hv hv' hne hl hu
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  obtain rfl : θ = R.generator fun _ => true := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun i => ((hR (i, true)).1.trans (htop i)).symm)))
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective y
  set val : Fin D.d × Bool → ℤ :=
    fun c => if c.2 then Isotopy.choiceDiff (fun _ => true) b c.1 else 0
  have hval : ∀ i, Isotopy.pairValue val i = Isotopy.choiceDiff (fun _ => true) b i := fun i => by
    simp [val, Isotopy.pairValue]
  obtain ⟨φ, hφ⟩ := h.exists_isDomain_spread hR (fun _ => true) b hval fun i => Or.inr rfl
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  refine ⟨φ, μ, hμ, (hφ.isWFree_iff D.w_notMem).2 (R.spread_w val), ?_⟩
  rw [R.index_eq hφ hμ]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [hval]
  unfold Isotopy.choiceDiff
  cases b i <;> simp

variable {D : PointedDiagram} {a : Fin D.d → Circle → D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {Q : Set D.Surface}

/-- **One finger makes a signed triple**: opposite waves with sets of generators that triangles
respect, the second one guarded, a birth of crossings with small regions, a lens off the guard and
points that tell the generators apart. -/
theorem exists_isSignedTriple_of_birth [Fact (1 ≤ (3 : ℝ≥0∞))] (hD : D.k = 1) (m : Fin D.k)
    {P : Set D.Surface} {k ε : ℝ} (hk : k ≠ 0) (hk1 : |k| < 1) (hε : 0 < ε)
    (hG : IsBandFamily (range D.w ∪ Q ∪ P) G) (hQa : Disjoint Q (circleSet a))
    (hPa : Disjoint P (circleSet a)) (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a)
    (ha : IsDiagramFamily D a) {b b' : Fin D.d → Circle → D.Surface} (eb : b = bandCurve G (-k, 0))
    (eb' : b' = bandCurve G (k, 0)) (hb : IsDiagramFamily D b) (hb' : IsDiagramFamily D b')
    (hab : Crosses a b) (hac : Crosses a b') {S : Set (withCircles ha hb hab).Generator}
    {S' : Set (withCircles ha hb' hac).Generator}
    (hlabel : ∀ x y, Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ b')) x.1 (SymmetricProductSpace.mk (topPoint G (-k, 0) (k, 0))) y.1) →
      (x ∈ S ↔ y ∈ S'))
    (hS : FlavourLevels.IsClassClosed (withCircles ha hb hab) S)
    (hS' : FlavourLevels.IsClassClosed (withCircles ha hb' hac) S')
    (hS₁ : FlavourLevels.HasDomainAntichain (withCircles ha hb hab) S)
    (hS₂ : HasLoopGuard (withCircles ha hb' hac) (range D.w) Q S')
    {i₀ k₀ : Fin D.d} {T : D.Surface → D.Surface} {q h : ℝ → ℝ} {lo ua ub hi ρ : ℝ}
    (L : IsGraphLens q h lo ua ub hi ρ)
    (hbox : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G i₀ (u, y) ∈ circleSet a ↔ y = q u) ∧
      (G i₀ (u, y) ∈ circleSet b' ↔ y = h u))
    (hlens : Disjoint (range D.w ∪ Q ∪ P) (G i₀ '' openGraphLens q h ua ub))
    (hcr : ∀ p p', p ≠ p' → ({p, p'} : Set D.Surface) = {G i₀ (ua, q ua), G i₀ (ub, q ub)} →
      IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ b') k₀ i₀ T p p')
    (hreg : ∀ j i, ∀ x ∈ range (a j) ∩ range (b i), HasWaveRegion G a ε (-k, 0) (k, 0) j i x (T x))
    (hsep : ∀ y y' : SymmetricProductSpace D.Surface D.d,
      y ∈ torus (range ∘ a) ∩ torus (range ∘ b') → y' ∈ torus (range ∘ a) ∩ torus (range ∘ b') →
      ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b')) y y') (g : D.Surface → ℤ),
        IsDomain (range ∘ a) (range ∘ b') φ g → (∀ v ∈ P, g v = 0) →
        ∀ z ∈ ({G i₀ (ua, q ua), G i₀ (ub, q ub)} : Set D.Surface),
        z ∉ SymmetricProductSpace.points y → z ∉ SymmetricProductSpace.points y' → y = y') :
    ∃ (hbc : Crosses b b') (h3 : circleSet a ∩ circleSet b ∩ circleSet b' = ∅),
      ∀ Δ : MultiAnalyticData (moveTriple ha hb hb' hab hbc hac h3),
        IsSignedTriple Δ m S S' (range D.w ∪ Q ∪ P) := by
  classical
  subst eb eb'
  set v : ℝ × ℝ := (-k, 0)
  set v' : ℝ × ℝ := (k, 0)
  have hvv : |v.1| + |v.2| < 1 ∧ |v'.1| + |v'.2| < 1 := by
    simpa only [v, v', abs_neg, abs_zero, add_zero, and_self] using hk1
  have hne : v ≠ v' := fun e => hk (self_eq_neg.1 (show -k = k from congrArg Prod.fst e).symm)
  have hGw : IsBandFamily (range D.w) G := ⟨hG.isBand, hG.eq_of_apply_eq,
    fun i p hp h => hG.notMem i p hp (.inl (.inl h))⟩
  -- the triple
  have hbc : Crosses (bandCurve G v) (bandCurve G v') :=
    (hG.isTransverse_waveGraph hvv.1 hvv.2 hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hvv.1) (hG.isCircleSystem_waveGraph hvv.2)
  have h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅ := by
    refine FarFloer.Based.Isotopy.inter_waves_eq_empty hG hvv.1 hvv.2 fun i t ht => ?_
    have hsin : Real.sin t = 0 := by
      simp only [wave, v, v', Prod.fst_sub, Prod.snd_sub] at ht
      have h2 : k * Real.sin t = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hk
    have h0 : wave v' t = 0 := by simp [wave, v', hsin]
    rw [h0]
    exact hoff i t hsin
  let N := moveTriple ha hb hb' hab hbc hac h3
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let θ : N.Generator 1 2 := ⟨SymmetricProductSpace.mk (topPoint G v v'),
    ⟨_, fun i => (topPoint_mem hG v v' i).1, rfl⟩, ⟨_, fun i => (topPoint_mem hG v v' i).2, rfl⟩⟩
  -- the points
  set Z : Set D.Surface := range D.w ∪ Q ∪ P
  have hwZ : range D.w ⊆ Z := subset_union_left.trans subset_union_left
  have hQZ : Q ⊆ Z := subset_union_right.trans subset_union_left
  have hband : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → ∀ p ∈ Z, p ∉ circleSet (bandCurve G u) := by
    intro u hu p hp hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [hG.range_bandCurve] at hi
    obtain ⟨t, rfl⟩ := hi
    exact hG.notMem i (t, wave u t) ((Isotopy.abs_wave_le _ t).trans_lt hu) hp
  have hZa : ∀ p ∈ Z, p ∉ circleSet a := by
    rintro p ((⟨m, rfl⟩ | hp) | hp)
    exacts [ha.w_notMem m, disjoint_left.1 hQa hp, disjoint_left.1 hPa hp]
  have hZoff : ∀ p ∈ Z, ∀ (r : Fin 3) (j : Fin D.d), p ∉ range (N.curve r j) := by
    intro p hp r j hm
    fin_cases r
    · exact hZa p hp (mem_iUnion.2 ⟨j, hm⟩)
    · exact hband v hvv.1 p hp (mem_iUnion.2 ⟨j, hm⟩)
    · exact hband v' hvv.2 p hp (mem_iUnion.2 ⟨j, hm⟩)
  -- the lens, the partners
  obtain ⟨p, p', hpp, hpair, hclass, hunit⟩ :=
    exists_lens_isUnit_weightCount_zero (D := withCircles ha hb' hac) hS₂
      (subset_offCurves_of_disjoint (D := withCircles ha hb' hac) (disjoint_union_right.2
        ⟨hQa, disjoint_left.2 fun z hz => hband v' hvv.2 z (hQZ hz)⟩)) subset_rfl hD m
      L (hG.isBand i₀) (fun u hu y hy => (hbox u hu y hy).1) (fun u hu y hy => (hbox u hu y hy).2)
      (fun i => disjoint_left.1 hlens (hwZ (mem_range_self i)))
      (fun z hz => disjoint_left.1 hlens (hQZ hz))
  obtain ⟨E, hEfin, e, hold, hpts, havoid⟩ :=
    Finger.exists_partners hG hk1 ha hb hb' hab hac hbc h3 hlabel hS' (hcr p p' hpp hpair)
      hreg fun x y R hx hy => ⟨(hclass x y R hx hy).choose⟩
  have hanti : ∀ (x : N.Generator 0 1) (θ' : N.Generator 1 2), ∀ y ∈ S',
      TriangleLevels.HasTriangleAntichain (TriangleLevels.topZone G ε v v') x θ' y :=
    fun x θ' y hy => TriangleLevels.hasTriangleAntichain_topZone_of_loopGuard (D := N) h01 h12 h02
      (fun r => by fin_cases r <;> simp) hG hvv.1 hvv.2 hne rfl rfl hwZ hε hS₂ subset_rfl hQZ
      (fun z hz => hZa z (hQZ hz)) x θ' hy
  have hsmall : ∀ x : ↥S,
      TriangleLevels.HasSmallTriangles (D := N) (i := 0) (j := 1) (l := 2) x.1 θ (e (.inl x)).1 ∧
      ∃ (ψ : TriangleClass (torus (range ∘ N.curve 0)) (torus (range ∘ N.curve 1))
          (torus (range ∘ N.curve 2)) x.1.1 θ.1 (e (.inl x)).1.1) (g : D.Surface → ℤ),
        IsTriangleIndex (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) ψ 0 ∧
          HS.IsTriangleMultiplicities (N.curve 0) (N.curve 1) (N.curve 2) ψ g ∧
          ∀ z ∈ Z, g z = 0 := by
    intro x
    obtain ⟨τ, r, hx, hy, hr⟩ := hold x
    exact ⟨TriangleLevels.hasSmallTriangles_of_waveRegions (D := N) hG hwZ hvv.1 hvv.2 rfl rfl
        rfl τ hx hy hr (hanti _ θ _ (e (.inl x)).2),
      exists_class_of_waveRegions (D := N) hG hvv.1 hvv.2 rfl rfl subset_rfl rfl hZoff τ hx hy hr⟩
  have hadm : (N.pair 1 2 h12).IsAdmissible := by
    obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := N.pair 1 2 h12) hGw hvv.1 hvv.2
      hne (fun _ => rfl) fun _ => rfl
    obtain ⟨R, -⟩ := hG'.exists_pairRealisation
    exact INV.isAdmissible_of_pairRealisation R
  refine ⟨hbc, h3, fun Δ => ?_⟩
  have hcont₁ := fun j => (hb.isSmoothEmbedding j).isEmbedding.continuous
  have hcont₂ := fun j => (hb'.isSmoothEmbedding j).isEmbedding.continuous
  refine ⟨FarFloer.Signs.exists_sum_degree_bandCurve hG hcont₁ hcont₂,
    FarFloer.Signs.exists_sum_degree_bandCurve hG hcont₂ hcont₁, θ, E, hEfin, e, ?_,
    exists_class_of_waves (D := N.pair 1 2 h12) hGw hvv.1 hvv.2 hne (fun _ => rfl) (fun _ => rfl)
      rfl,
    Theta.exists_system_signedDiscs_eq_zero_of_waves (D := N) (p := 3) Δ
      hD m h12 (by norm_num) (by norm_num) hGw hvv.1 hvv.2 hne (fun _ => rfl)
      (fun _ => rfl) (θ := θ) rfl⟩
  exact {
    notMem := hZoff
    basepoint_mem := hwZ (mem_range_self m)
    isClassClosed := hS
    isClassClosed' := hS'
    antichain := hS₁
    antichain_middle := FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ
    antichain_triangles := fun x _ θ' y hy => (hanti x θ' y hy).mono (empty_subset _)
    guard := hS₂.mono subset_rfl hQZ
    small := fun x => (hsmall x).1
    small_class := fun x => (hsmall x).2
    unit := fun q => by
      obtain ⟨R, h₁, h₂⟩ := hpts q
      filter_upwards [hunit (Δ.pairData 0 2 h02)] with K hK hreg õ
      exact hK hreg _ (fun _ hP => FarFloer.Signs.isTamedPath_of_isPath hP) õ _ _ R
        (e (.inr (.inl q))).2 h₁ h₂
    lens := fun q => by
      obtain ⟨R, h₁, h₂⟩ := hpts q
      obtain ⟨φ, F, hμ, hF, h0⟩ := hclass _ _ R h₁ h₂
      exact ⟨φ, F, hμ, hF, fun z hz => h0 z (disjoint_left.1 hlens hz)⟩
    loops := exists_loop_of_waves (D := N) hG hvv.1 hvv.2 rfl rfl subset_rfl hne θ
    eq_of_domain := fun y y' φ g hg h0 =>
      Sum.map_injective.2 ⟨injective_id, Sum.inr_injective⟩ <| e.injective <| Subtype.ext <|
        Subtype.ext <| hsep _ _ (e (Sum.map id Sum.inr y)).1.2 (e (Sum.map id Sum.inr y')).1.2 φ g
          hg (fun z hz => h0 z (Or.inr hz)) p (hpair ▸ mem_insert p _) (havoid y) (havoid y') }

/-- **Small fingers make signed triples** for sets of tuples that short steps respect, closed under
classes of discs and guarded. -/
theorem eventually_isSignedTriple_waves [Fact (1 ≤ (3 : ℝ≥0∞))] (hD : D.k = 1) (m : Fin D.k)
    {r : ℝ} {i₀ : Fin D.d} {u₀ : ℝ} {q : ℝ → ℝ} {ρ : ℝ} (ha : IsDiagramFamily D a) (hQf : Q.Finite)
    (hQa : Disjoint Q (circleSet a)) (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => r * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hb : IsDiagramFamily D (bandCurve G (-(c * r), 0)))
      (hb' : IsDiagramFamily D (bandCurve G (c * r, 0)))
      (hab : Crosses a (bandCurve G (-(c * r), 0))) (hac : Crosses a (bandCurve G (c * r, 0)))
      (V V' : Set (SymmetricProductSpace D.Surface D.d)),
      FlavourLevels.RespectsSteps D a (bandCurve G (-(c * r), 0)) (bandCurve G (c * r, 0)) V V' →
      FlavourLevels.IsClassClosed (withCircles ha hb hab) (Subtype.val ⁻¹' V) →
      FlavourLevels.IsClassClosed (withCircles ha hb' hac) (Subtype.val ⁻¹' V') →
      HasLoopGuard (withCircles ha hb hab) (range D.w) Q (Subtype.val ⁻¹' V) →
      HasLoopGuard (withCircles ha hb' hac) (range D.w) Q (Subtype.val ⁻¹' V') →
      ∃ (hbc : Crosses (bandCurve G (-(c * r), 0)) (bandCurve G (c * r, 0)))
        (h3 : circleSet a ∩ circleSet (bandCurve G (-(c * r), 0)) ∩
          circleSet (bandCurve G (c * r, 0)) = ∅) (Q' : Set D.Surface), Q ⊆ Q' ∧
        ∀ Δ : MultiAnalyticData (moveTriple ha hb hb' hab hbc hac h3),
          IsSignedTriple Δ m (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' V') Q' := by
  have haf := D.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a j (Circle.exp t) := fun j =>
    (ha.isSmoothEmbedding j).contMDiff.comp contMDiff_circleExp
  have hbf : IsCurveFamily (bandCurve G 0) := hG.isCurveFamily_bandCurve (by simp)
  have hGb : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    rw [hG.bandCurve_exp (by simp)]
    simp [wave]
  by_contra hgoal
  obtain ⟨τ, hτ, G', q', P, hPf, hP, hG', W', hscale, hwave, hsep⟩ :=
    Finger.exists_thin_bands_separating hG W haf hsm hbf hGb
  have hcore : bandCurve G' 0 = bandCurve G 0 := by rw [hwave, smul_zero]
  have hwoff : range D.w ∪ Q ∪ P ⊆ univ \ (circleSet a ∪ circleSet (bandCurve G' 0)) := by
    rw [hcore]
    refine union_subset (fun p hp => ⟨mem_univ p, ?_⟩) hP
    rintro (hm | hm)
    · rcases hp with ⟨j, rfl⟩ | hp
      exacts [ha.w_notMem j hm, disjoint_left.1 hQa hp hm]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rw [hG.range_bandCurve] at hi
      obtain ⟨t, rfl⟩ := hi
      exact hG.notMem i _ (by simp [wave]) hp
  obtain ⟨ε, hε, hbirth⟩ := Finger.eventually_birth hG' W' haf
    (FarFloer.Signs.isCircleSystem_curve haf hsm) (hcore ▸ hbf)
    (((finite_range D.w).union hQf).union hPf) hwoff
  have hr : r ≠ 0 := fun h => by simpa [h] using W.birth
  have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), 9 * |k * r| < 1 := nhdsWithin_le_nhds
    ((Continuous.tendsto' (by fun_prop : Continuous fun k : ℝ => 9 * |k * r|) 0 0
      (by simp)).eventually_lt_const one_pos)
  have hdiv : Tendsto (fun c : ℝ => c / τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with c (hc : (0 : ℝ) < c) using div_pos hc hτ.1
  have hscale' : ∀ x : ℝ, bandCurve G (x, 0) = bandCurve G' (x / τ, 0) := fun x => by
    rw [hwave, Prod.smul_mk, smul_eq_mul, smul_zero, mul_div_cancel₀ _ hτ.1.ne']
  refine hgoal ?_
  filter_upwards [hdiv.eventually hsep, hdiv.eventually hbirth, hdiv.eventually hsmall,
    hdiv.eventually self_mem_nhdsWithin] with c hsepk hbk hk1 (hk0 : (0 : ℝ) < c / τ)
  set k := c / τ
  have e₁ : bandCurve G (-(c * r), 0) = bandCurve G' (-(k * r), 0) := by
    rw [hscale', neg_div, ← div_mul_eq_mul_div]
  have e₂ : bandCurve G (c * r, 0) = bandCurve G' (k * r, 0) := by
    rw [hscale', ← div_mul_eq_mul_div]
  rw [e₁, e₂]
  intro hb hb' hab hac V V' hV hS hS' hS₁ hS₂
  have hbf' := D.isCurveFamily_of_isSmoothEmbedding hb'.1 hb'.2
  obtain ⟨ua, hua, ub, hub, hqa, hqb, hno, hlens, ⟨lo, hi, L, hbox⟩, k₀, T, hcr, hreg⟩ :=
    hbk (D.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2) hbf' hab
  have hk' : |k * r| < 1 := (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)).trans_lt hk1
  have hoff : ∀ i t, Real.sin t = 0 → G' i (t, 0) ∉ circleSet a := fun i t ht hm => by
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
    exact W'.ne_of_eq_zero i j σ t (by simp [ht]) hz
  obtain ⟨hbc, h3, h⟩ := exists_isSignedTriple_of_birth hD m (mul_ne_zero hk0.ne' hr) hk' hε hG' hQa
    (disjoint_left.2 fun p hp h => (hP hp).2 (.inl h)) hoff ha rfl rfl hb hb' hab hac
    (fun x y hT => Finger.mem_iff_of_waves hV hG'
      (subset_union_left.trans subset_union_left) (mul_ne_zero hk0.ne' hr) hk1 hoff x.2 y.2 hT)
    hS hS' (hS₁.hasDomainAntichain (subset_offCurves_of_disjoint (D := withCircles ha hb hab)
      (disjoint_union_right.2 ⟨hQa, disjoint_left.2 fun z hz hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        rw [hG'.range_bandCurve] at hi
        obtain ⟨t, rfl⟩ := hi
        exact hG'.notMem i _ ((Isotopy.abs_wave_le _ t).trans_lt
          (by simpa only [abs_neg, abs_zero, add_zero] using hk')) (.inl (.inr hz))⟩))) hS₂ L hbox
    hlens hcr hreg
    (hsepk _ hbf' (Finger.range_bandCurve_eq_bandGraph hG' k) ua hua ub hub hqa hqb hno)
  exact ⟨hbc, h3, _, subset_union_right.trans subset_union_left, h⟩

end FurtherProofs.ContactClass

end
