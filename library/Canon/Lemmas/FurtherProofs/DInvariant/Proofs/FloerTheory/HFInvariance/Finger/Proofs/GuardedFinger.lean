import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.Birth
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.Separation
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.GuardAntichain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Finger.Proofs.Partners
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.GuardedMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.StageTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Proofs.LensUnit
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Theta.Proofs.BandTop

/-!
# Stages across a guarded finger

Across a small finger at a tangency of guarded cores the generators of one `Spinᶜ` class are the
partners of those before along small triangles and pairs along the lens.  Points beside the
crossings tell them apart, so that with the guard no chain of other rigid triangles and discs
closes up, and the triangle map of the two waves is an isomorphism in every flavour and for every
pair of related systems (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Proposition 2.2, Theorem 7.3 and Proposition 9.8).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Finger.stageMatched_of_birth`: one finger.
* `FurtherProofs.DInvariant.FloerTheory.isGuardedFingerInvariant_stageMatched`: stages across small
  guarded fingers.
-/

open Set Function Filter Topology Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer
  HeegaardFloer.CurveFamily Manifold3

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open _root_.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis _root_.FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV FloerAnalysis.Degeneration

open _root_.FloerAnalysis.Isotopy (IsBandFamily IsDiagramFamily bandCurve wave topPoint topPoint_mem
  isDiagramFamily_lower isDiagramFamily_upper)

open _root_.FarFloer.Signs (IsTangencyAt IsBirthCrossing IsGraphLens openGraphLens HasWaveRegion)

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a : Fin A.diagram.d → Circle → A.diagram.Surface}
  {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface} {Q P : Set A.diagram.Surface}

namespace Finger

/-- **One finger.**  Two admitted pairs of opposite waves with one guard, a birth of crossings with
small regions, a lens off the guard and points that tell the generators apart are matched. -/
theorem stageMatched_of_birth (hA : IsSide A.side) {k ε : ℝ} (hk : k ≠ 0) (hk1 : 9 * |k| < 1)
    (hε : 0 < ε) (hG : IsBandFamily (range A.diagram.w ∪ Q ∪ P) G) (hQf : Q.Finite)
    (hPf : P.Finite) (hPa : Disjoint P (circleSet a))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a)
    (g₁ : A.IsSystemPair a (bandCurve G (-k, 0))) (g₂ : A.IsSystemPair a (bandCurve G (k, 0)))
    (hQ₁ : IsGuard o f s A a (bandCurve G (-k, 0)) Q)
    (hQ₂ : IsGuard o f s A a (bandCurve G (k, 0)) Q)
    {i₀ k₀ : Fin A.diagram.d} {T : A.diagram.Surface → A.diagram.Surface} {q h : ℝ → ℝ}
    {lo ua ub hi ρ : ℝ} (L : IsGraphLens q h lo ua ub hi ρ)
    (hbox : ∀ u ∈ Ioo lo hi, ∀ y, |y| < ρ → (G i₀ (u, y) ∈ circleSet a ↔ y = q u) ∧
      (G i₀ (u, y) ∈ circleSet (bandCurve G (k, 0)) ↔ y = h u))
    (hlens : Disjoint (range A.diagram.w ∪ Q ∪ P) (G i₀ '' openGraphLens q h ua ub))
    (hcr : ∀ p p', p ≠ p' →
      ({p, p'} : Set A.diagram.Surface) = {G i₀ (ua, q ua), G i₀ (ub, q ub)} →
      IsBirthCrossing (range ∘ a) (range ∘ bandCurve G (-k, 0)) (range ∘ bandCurve G (k, 0))
        k₀ i₀ T p p')
    (hreg : ∀ j i, ∀ x ∈ range (a j) ∩ range (bandCurve G (-k, 0) i),
      HasWaveRegion G a ε (-k, 0) (k, 0) j i x (T x))
    (hsep : ∀ y y' : SymmetricProductSpace A.diagram.Surface A.diagram.d,
      y ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G (k, 0)) →
      y' ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G (k, 0)) →
      ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G (k, 0))) y y')
        (g : A.diagram.Surface → ℤ), IsDomain (range ∘ a) (range ∘ bandCurve G (k, 0)) φ g →
        (∀ v ∈ P, g v = 0) → ∀ z ∈ ({G i₀ (ua, q ua), G i₀ (ub, q ub)} : Set A.diagram.Surface),
        z ∉ SymmetricProductSpace.points y → z ∉ SymmetricProductSpace.points y' → y = y') :
    StageMatched f s g₁.stage g₂.stage := by
  classical
  set v : ℝ × ℝ := (-k, 0)
  set v' : ℝ × ℝ := (k, 0)
  have hvv : |v.1| + |v.2| < 1 ∧ |v'.1| + |v'.2| < 1 := by
    simp only [v, v', abs_neg, abs_zero, add_zero]
    constructor <;> linarith [abs_nonneg k]
  have hne : v ≠ v' := fun e => hk (by linarith [show -k = k from congrArg Prod.fst e])
  have hmono : ∀ {K : Set A.diagram.Surface}, K ⊆ range A.diagram.w ∪ Q ∪ P → IsBandFamily K G :=
    fun hK => ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (hK h)⟩
  have hGw : IsBandFamily (range A.diagram.w) G :=
    hmono (subset_union_left.trans subset_union_left)
  have hg₁ : g₁.stage.IsAdmissibleFor o f s := hQ₁.isAdmissibleFor g₁ hA
  have hg₂ : g₂.stage.IsAdmissibleFor o f s := hQ₂.isAdmissibleFor g₂ hA
  -- the triple
  set D := g₁.diagram
  have hc : IsDiagramFamily D (bandCurve G v') :=
    ⟨g₂.upper.isSmoothEmbedding, g₂.upper.disjoint, fun m h => g₂.diagram.w_notMem m (.inr h),
      g₂.diagram.upper_component⟩
  have hbc : Crosses D.upper (bandCurve G v') :=
    (hG.isTransverse_waveGraph hvv.1 hvv.2 hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hvv.1) (hG.isCircleSystem_waveGraph hvv.2)
  have h3 : circleSet D.lower ∩ circleSet D.upper ∩ circleSet (bandCurve G v') = ∅ := by
    refine FarFloer.Based.Isotopy.inter_waves_eq_empty hG hvv.1 hvv.2 fun i t ht => ?_
    have hsin : Real.sin t = 0 := by
      simp only [wave, v, v', Prod.fst_sub, Prod.snd_sub] at ht
      have h2 : k * Real.sin t = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hk
    have h0 : wave v' t = 0 := by simp [wave, v', hsin]
    rw [h0]
    exact hoff i t hsin
  set N := Differences.upperTriple hc hbc g₂.crosses h3
  obtain ⟨Δ⟩ := N.nonempty_multiAnalyticData
  have : Fact ((1 : ENNReal) ≤ 3) := ⟨by norm_num⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  set θ : N.Generator 1 2 := ⟨SymmetricProductSpace.mk (topPoint G v v'),
    ⟨_, fun i => (topPoint_mem hG v v' i).1, rfl⟩, ⟨_, fun i => (topPoint_mem hG v v' i).2, rfl⟩⟩
  -- the points
  set Z : Set A.diagram.Surface := range A.diagram.w ∪ Q ∪ P
  have hwZ : range A.diagram.w ⊆ Z := subset_union_left.trans subset_union_left
  have hQZ : Q ⊆ Z := subset_union_right.trans subset_union_left
  have hband : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → ∀ p ∈ Z, p ∉ circleSet (bandCurve G u) := by
    intro u hu p hp hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [hG.range_bandCurve] at hi
    obtain ⟨t, rfl⟩ := hi
    exact hG.notMem i (t, wave u t) ((Isotopy.abs_wave_le _ t).trans_lt hu) hp
  have hZa : ∀ p ∈ Z, p ∉ circleSet a := by
    rintro p ((⟨m, rfl⟩ | hp) | hp)
    · exact fun h => g₁.diagram.w_notMem m (.inl h)
    · exact fun h => disjoint_left.1 hQ₁.1 hp (.inl h)
    · exact disjoint_left.1 hPa hp
  have hZoff : ∀ p ∈ Z, ∀ (r : Fin 3) (j : Fin A.diagram.d), p ∉ range (N.curve r j) := by
    intro p hp r j hm
    fin_cases r
    · exact hZa p hp (mem_iUnion.2 ⟨j, hm⟩)
    · exact hband v hvv.1 p hp (mem_iUnion.2 ⟨j, hm⟩)
    · exact hband v' hvv.2 p hp (mem_iUnion.2 ⟨j, hm⟩)
  -- the guards
  have hS₁ := hQ₁.hasLoopGuard (A := g₁.stage) hA
  have hS₂ := hQ₂.hasLoopGuard (A := g₂.stage) hA
  have hQc₂ : Q ⊆ offCurves (range ∘ g₂.diagram.lower) (range ∘ g₂.diagram.upper) :=
    subset_offCurves_of_disjoint (D := g₂.diagram) hQ₂.1
  -- the lens, the partners
  set m : Fin g₁.diagram.k := Fin.cast g₁.stage.k_eq_one.symm 0
  obtain ⟨p, p', hpp, hpair, hclass, hunit⟩ :=
    exists_lens_isUnit_weightCount_zero (D := g₂.diagram) hS₂ hQc₂ subset_rfl g₂.stage.k_eq_one m
      L (hG.isBand i₀) (fun u hu y hy => (hbox u hu y hy).1) (fun u hu y hy => (hbox u hu y hy).2)
      (fun i => disjoint_left.1 hlens (hwZ (mem_range_self i)))
      (fun z hz => disjoint_left.1 hlens (hQZ hz))
  obtain ⟨E, hEfin, e, hold, hpts, havoid⟩ :=
    exists_fingerPartners (s := s) hA hG hwZ hk hk1 hoff g₁ g₂ hbc h3 (hcr p p' hpp hpair) hreg
      fun x y R hx hy => ⟨(hclass x y R hx hy).choose⟩
  have hanti : ∀ (x : N.Generator 0 1) (θ' : N.Generator 1 2), ∀ y ∈ g₂.stage.spinSet s,
      TriangleLevels.HasTriangleAntichain (TriangleLevels.topZone G ε v v') x θ' y :=
    fun x θ' y hy => TriangleLevels.hasTriangleAntichain_topZone_of_loopGuard (D := N) h01 h12 h02
      (fun r => by fin_cases r <;> simp) hG hvv.1 hvv.2 hne rfl rfl hwZ hε hS₂ subset_rfl hQZ
      (fun z hz => hZa z (hQZ hz)) x θ' hy
  have hsmall : ∀ x : ↥(g₁.stage.spinSet s),
      TriangleLevels.HasSmallTriangles (D := N) (i := 0) (j := 1) (l := 2) x.1 θ (e (.inl x)).1 ∧
      ∃ (ψ : TriangleClass (torus (range ∘ N.curve 0)) (torus (range ∘ N.curve 1))
          (torus (range ∘ N.curve 2)) x.1.1 θ.1 (e (.inl x)).1.1) (g : A.diagram.Surface → ℤ),
        IsTriangleIndex (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) ψ 0 ∧
          HS.IsTriangleMultiplicities (N.curve 0) (N.curve 1) (N.curve 2) ψ g ∧
          ∀ z ∈ Z, g z = 0 := by
    intro x
    obtain ⟨τ, r, hx, hy, hr⟩ := hold x
    exact ⟨TriangleLevels.hasSmallTriangles_of_waveRegions (D := N) hG hwZ hvv.1 hvv.2 rfl rfl
        rfl τ hx hy hr (hanti _ θ _ (e (.inl x)).2),
      exists_class_of_waveRegions (D := N) hG hvv.1 hvv.2 rfl rfl subset_rfl rfl hZoff τ hx hy hr⟩
  have hpairs : ∀ q : E, ∃ (β : WhitneyClass (torus (range ∘ N.curve 0))
      (torus (range ∘ N.curve 2)) (e (.inr (.inl q))).1.1 (e (.inr (.inr q))).1.1)
      (g : A.diagram.Surface → ℤ),
      IsMaslovIndex (range ∘ N.curve 0) (range ∘ N.curve 2) β 1 ∧
        IsDomain (range ∘ N.curve 0) (range ∘ N.curve 2) β g ∧ ∀ z ∈ Z, g z = 0 := fun q => by
    obtain ⟨R, h₁, h₂⟩ := hpts q
    obtain ⟨φ, F, hμ, hF, h0⟩ := hclass _ _ R h₁ h₂
    exact ⟨φ, F, hμ, hF, fun z hz => h0 z (disjoint_left.1 hlens hz)⟩
  have hloops : ∀ n : Fin A.diagram.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ N.curve 1))
      (torus (range ∘ N.curve 2)) θ.1 θ.1) (g : A.diagram.Surface → ℤ),
      IsDomain (range ∘ N.curve 1) (range ∘ N.curve 2) φ g ∧
      IsMaslovIndex (range ∘ N.curve 1) (range ∘ N.curve 2) φ 0 ∧ (∀ z ∈ Z, g z = 0) ∧
      ∀ j t, (∀ i, N.curve 1 j (Circle.exp t) ∉ range (N.curve 2 i)) →
        HasJump g (N.curve 1 j) t (n j) :=
    exists_loop_of_waves (D := N) hG hvv.1 hvv.2 rfl rfl subset_rfl hne θ
  have htell : ∀ (y y' : ↥(g₁.stage.spinSet s) ⊕ E)
      (φ : WhitneyClass (torus (range ∘ N.curve 0)) (torus (range ∘ N.curve 2))
        (e (Sum.map id Sum.inr y)).1.1 (e (Sum.map id Sum.inr y')).1.1)
      (g : A.diagram.Surface → ℤ), IsDomain (range ∘ N.curve 0) (range ∘ N.curve 2) φ g →
      (∀ z ∈ Z, g z = 0) → y = y' := fun y y' φ g hg h0 =>
    Sum.map_injective.2 ⟨injective_id, Sum.inr_injective⟩ <| e.injective <| Subtype.ext <|
      Subtype.ext <| hsep _ _ (e (Sum.map id Sum.inr y)).1.2 (e (Sum.map id Sum.inr y')).1.2 φ g hg
        (fun z hz => h0 z (Or.inr hz)) p (hpair ▸ mem_insert p _) (havoid y) (havoid y')
  have hadm : (N.pair 1 2 h12).IsAdmissible := by
    obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := N.pair 1 2 h12) hGw hvv.1 hvv.2
      hne (fun _ => rfl) fun _ => rfl
    obtain ⟨R, -⟩ := hG'.exists_pairRealisation
    exact INV.isAdmissible_of_pairRealisation R
  have htop := Theta.exists_system_signedDiscs_eq_zero_of_waves (D := N) (p := 3) Δ
    g₁.stage.k_eq_one m h12 (by norm_num) (by norm_num) hGw hvv.1 hvv.2 hne (fun _ => rfl)
    (fun _ => rfl) (θ := θ) rfl
  have hspan := FarFloer.Signs.exists_sum_degree_bandCurve hG
    (fun j => (g₁.upper.isSmoothEmbedding j).isEmbedding.continuous)
    (fun j => (g₂.upper.isSmoothEmbedding j).isEmbedding.continuous)
  have hjoined : ∀ y y' : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ bandCurve G v')),
      Nonempty (WhitneyClass (torus (range ∘ D.upper)) (torus (range ∘ bandCurve G v'))
        y.1 y'.1) := fun y y' =>
    FarFloer.Signs.nonempty_whitneyClass_bandCurve hG hvv.1 hvv.2 y.2.1 y.2.2 y'.2.1 y'.2.2
  obtain ⟨obcd, hcyc⟩ := htop
  have hflav : (BddBelow f.levels ∧
      HasLoopGuard g₂.diagram (range g₁.diagram.w) Z (g₂.stage.spinSet s)) ∨
      (FlavourLevels.HasStrongDomainAntichain g₁.diagram (g₁.stage.spinSet s) ∧
        HasLoopGuard g₂.diagram ∅ Z (g₂.stage.spinSet s)) := by
    by_cases hf : (-1 : ℤ) ∈ f.levels
    · exact .inr ⟨(hQ₁.hasStrongLoopGuard (A := g₁.stage) hA hf).hasStrongDomainAntichain
          (union_subset (subset_offCurves_of_disjoint (D := g₁.diagram) hQ₁.1)
            (range_subset_iff.2 g₁.diagram.w_notMem)),
        (hQ₂.hasStrongLoopGuard (A := g₂.stage) hA hf).mono subset_rfl (union_subset hQZ hwZ)⟩
    · exact .inl ⟨bddBelow_levels_of_neg_one_notMem hf, hS₂.mono subset_rfl hQZ⟩
  obtain ⟨o₀, obc, q₀, hone⟩ := Differences.exists_systems_forall_isMatching
    (D := D) g₁.stage.k_eq_one m hc hbc g₂.crosses h3 hspan hjoined Δ
    (S := g₁.stage.spinSet s) (Gbc := univ) (S' := g₂.stage.spinSet s)
    (hS₁.hasDomainAntichain (subset_offCurves_of_disjoint (D := g₁.diagram) hQ₁.1))
    (Stage.isClassClosed_spinSet (A := g₁.stage) hA s)
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ)
    (fun _ _ _ => iff_of_true trivial trivial)
    (Stage.isClassClosed_spinSet (A := g₂.stage) hA s)
    (fun x _ θ' _ y hy => (hanti x θ' y hy).mono (empty_subset _))
    (θ := θ) trivial hcyc e (fun x => (hsmall x).1)
    (fun q => by
      obtain ⟨R, h₁, h₂⟩ := hpts q
      filter_upwards [hunit (Δ.pairData 0 2 h02)] with K hK hreg õ
      exact hK hreg _ (fun _ hP => FarFloer.Signs.isTamedPath_of_isPath hP) õ _ _ R
        (e (.inr (.inl q))).2 h₁ h₂)
    (Q := Z) (((finite_range A.diagram.w).union hQf).union hPf)
    (fun z hz j => ⟨hZoff z hz 0 j, hZoff z hz 1 j, hZoff z hz 2 j⟩) (hwZ (mem_range_self m))
    hloops (fun x => (hsmall x).2) hpairs htell hflav
  have : Finite g₁.diagram.Generator := g₁.diagram.finite_generator
  refine stageMatched_of_triangles g₁ g₂ hg₁ hg₂ o₀ obc q₀ fun õ q hrel => ?_
  obtain ⟨B, B', J, J', hJ, hJ', f', hm⟩ := hone õ q hrel
  exact ⟨B, B', J, J', m, m, hJ, hJ', hm.nonempty_linearEquiv,
    (hm.mapped (Int.castRingHom (ZMod 2))).nonempty_linearEquiv⟩

end Finger

/-- **Stages across small guarded fingers are matched**, in every flavour. -/
theorem isGuardedFingerInvariant_stageMatched (hA : IsSide A.side) :
    IsGuardedFingerInvariant o f s A fun a b a' b' =>
      ∀ (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
        StageMatched f s g.stage g'.stage := by
  intro a Q G r i₀ u₀ q ρ hQf hQ hG W
  by_cases hsys : IsSystem (range A.diagram.w) a
  swap
  · exact Eventually.of_forall fun c g₁ => absurd g₁.lower hsys
  have ha : IsCurveFamily a := isCurveFamily_of_isSystem hsys
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a j (Circle.exp t) := fun j =>
    (hsys.isSmoothEmbedding j).contMDiff.comp contMDiff_circleExp
  have hb : IsCurveFamily (bandCurve G 0) := hG.isCurveFamily_bandCurve (by simp)
  have hGb : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    rw [hG.bandCurve_exp (by simp)]
    simp [wave]
  obtain ⟨τ, hτ, G', q', P, hPf, hP, hG', W', hscale, hwave, hsep⟩ :=
    Finger.exists_thin_bands_separating hG W ha hsm hb hGb
  have hcore : bandCurve G' 0 = bandCurve G 0 := by rw [hwave, smul_zero]
  have hwoff : range A.diagram.w ∪ Q ∪ P ⊆ univ \ (circleSet a ∪ circleSet (bandCurve G' 0)) := by
    rw [hcore]
    refine union_subset (fun p hp => ⟨mem_univ p, ?_⟩) hP
    rintro (hm | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    · rcases hp with hp | hp
      · exact disjoint_left.1 (hsys.disjoint_avoid i) hi hp
      · exact disjoint_left.1 hQ.1 hp (.inl hm)
    · rw [hG.range_bandCurve] at hi
      obtain ⟨t, rfl⟩ := hi
      exact hG.notMem i _ (by simp [wave]) hp
  obtain ⟨ε, hε, hbirth⟩ := Finger.eventually_birth hG' W' ha
    (FarFloer.Signs.isCircleSystem_curve ha hsm) (hcore ▸ hb)
    (((finite_range A.diagram.w).union hQf).union hPf) hwoff
  have hr : r ≠ 0 := fun h => by simpa [h] using W.birth
  have hsmall : ∀ᶠ k in 𝓝[>] (0 : ℝ), 9 * |k * r| < 1 := nhdsWithin_le_nhds
    ((Continuous.tendsto' (by fun_prop : Continuous fun k : ℝ => 9 * |k * r|) 0 0
      (by simp)).eventually_lt_const one_pos)
  have key : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ (g₁ : A.IsSystemPair a (bandCurve G' (-(k * r), 0)))
      (g₂ : A.IsSystemPair a (bandCurve G' (k * r, 0))),
      StageMatched f s g₁.stage g₂.stage := by
    filter_upwards [hsep, hbirth, hsmall, self_mem_nhdsWithin]
      with k hsepk hbk hk1 (hk0 : (0 : ℝ) < k) g₁ g₂
    obtain ⟨ua, hua, ub, hub, hqa, hqb, hno, hlens, ⟨lo, hi, L, hbox⟩, k₀, T, hcr, hreg⟩ :=
      hbk (isCurveFamily_of_isSystem g₁.upper) (isCurveFamily_of_isSystem g₂.upper) g₁.crosses
    have hk' : |k * r| < 1 := by linarith [abs_nonneg (k * r)]
    have hmove : ∀ u : ℝ, |u| < 1 → IsGuard o f s A a (bandCurve G' (u, 0)) Q := fun u hu =>
      (hcore ▸ hQ).move hQf <| (show IsBandFamily (range A.diagram.w ∪ Q) G' from
        ⟨hG'.isBand, hG'.eq_of_apply_eq, fun i p hp h => hG'.notMem i p hp (Or.inl h)⟩)
          |>.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hu)
    exact Finger.stageMatched_of_birth hA (mul_ne_zero hk0.ne' hr) hk1 hε hG' hQf hPf
      (disjoint_left.2 fun p hp h => (hP hp).2 (.inl h))
      (fun i t ht hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        obtain ⟨z, hz⟩ := hj
        obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
        exact W'.ne_of_eq_zero i j σ t (by simp [ht]) hz)
      g₁ g₂ (hmove _ (by rwa [abs_neg])) (hmove _ hk') L hbox hlens hcr hreg
      (hsepk _ (isCurveFamily_of_isSystem g₂.upper)
        (Finger.range_bandCurve_eq_bandGraph hG' k) ua hua ub hub hqa hqb hno)
  have hdiv : Tendsto (fun c : ℝ => c / τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with c (hc : (0 : ℝ) < c) using div_pos hc hτ.1
  filter_upwards [hdiv.eventually key] with c hc _ _
  have hscale' : ∀ x : ℝ, bandCurve G (x, 0) = bandCurve G' (x / τ, 0) := fun x => by
    rw [hwave, Prod.smul_mk, smul_eq_mul, smul_zero, mul_div_cancel₀ _ hτ.1.ne']
  rw [hscale', hscale', neg_div, ← div_mul_eq_mul_div]
  exact hc

end FurtherProofs.DInvariant.FloerTheory

end
