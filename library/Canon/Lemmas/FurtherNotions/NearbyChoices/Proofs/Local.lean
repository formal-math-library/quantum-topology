/-
Choices near a regular choice are regular and joined to it.
-/
import Canon.Lemmas.FurtherNotions.FibreSphere.GeneralPosition
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.ChoiceSequence
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.ReadingLimit
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.RecordChoice
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Regularity
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.SmoothCurve
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.RecordFamily

/-!
# Choices near a regular choice

Let the discs of index at most one of a choice for an embedded diagram be cut out transversally.
Then so are those of all choices close to it, and a smooth curve of such choices leads to each of
them.

## Main results

* `FurtherNotions.eventually_areJoined_of_pos`: the choices near a regular one, for positive genus.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {p p₀ : StructurePair D} {K : E.StructurePath}

/-- Pairs that read one marked surface and paths that agree over the unit interval agree. -/
theorem agreePairs_of_reads {Y : MarkedSurface D.Surface}
    {L L' : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1))}
    (h : Reads p Y L) (h' : Reads p₀ Y L') (hL : ∀ r ∈ Icc (0 : ℝ) 1, L r = L' r) :
    AgreePairs p p₀ := by
  refine ⟨funext fun x => ContinuousLinearMap.ext fun v => ?_,
    fun r hr => funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  · exact (Y.map.mfderivToContinuousLinearEquiv (by simp) x).injective
      ((h.1 x v).trans (h'.1 x v).symm)
  · refine ((isLocalDiffeomorph_tupleMap Y x).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (h.2 r x v).trans ?_
    rw [hL r hr]
    exact (h'.2 r x v).symm

/-- No sphere passes through a generator for the complex structure of a choice. -/
theorem isSphereFree_markedSurface {i : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}
    (hA : AgreeUpToStructure D E i F) : (markedSurface hA).IsSphereFree (crossingTuples D) := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  intro c hc u v hu hv huv h0
  refine sph u v hu hv huv ?_
  have h := (mem_torus_inter_torus_iff D (markedSurface hA)).2 ⟨c, hc, rfl⟩
  rw [h0]
  have hT : torus (range ∘ lo) = torus (range ∘ fun k => i ∘ D.lower k) :=
    FloerTheory.BorderedUniqueness.torus_eq_of_perm hπ
  have hU : torus (range ∘ up) = torus (range ∘ fun k => i ∘ D.upper k) :=
    FloerTheory.BorderedUniqueness.torus_eq_of_perm hρ
  rw [hT, hU]
  exact h

/-- The path of a choice, read on a marked surface that is the one of the choice. -/
theorem exists_path_of_eq (hd : 0 < D.genus + 1 - 1) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hq' : q ≠ ⊤) {i : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}
    (hA : AgreeUpToStructure D E i F) (hp : IsChoice D p E K) {Y : MarkedSurface D.Surface}
    (hY : Y = markedSurface hA) :
    ∃ L : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace Y.Carrier (D.genus + 1 - 1)),
      (recordData D hd Y).IsPath L ∧ Reads p Y L ∧
        (HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
          (Subtype.val '' E.spinGenerators s) K ↔
            IsLowRegular (D := recordDiagram D hd Y) q
              (markedGenerator (AnalyticBridge.pointed D hd) Y '' D.spinGenerators s) L) := by
  subst hY
  exact ⟨markedPath hA K, isPath_markedPath hd hA hp.1, (isChoice_iff_reads hA hp.1 p).1 hp,
    fun h => isLowRegular_markedPath hd hq hq' hA hp.1 h,
    fun h => hasRegularLowDiscs_of_markedPath hd hq hq' hA hp.1 h⟩

/-- **Choices near a regular choice**, for positive genus: they are regular, and joined to it. -/
theorem eventually_areJoined_of_pos (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.minus s) (h₀ : IsRegularChoice s p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ E K, IsChoice D p E K →
      HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
        (Subtype.val '' E.spinGenerators s) K ∧ AreJoined s p₀ p := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hq : (2 : ℝ≥0∞) < 4 := by norm_num
  have hq' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨E₀, K₀, h₀, hreg₀⟩ := h₀
  obtain ⟨hK₀, i₀, F₀, hA₀, -⟩ := id h₀
  by_contra hne
  obtain ⟨Z₁, p, E, K, i, F, hA, hZ₁, hZ0, hZi, hlim, hch⟩ := exists_curve_of_frequently hA₀ h₀
    (Q := fun p E K => ¬ (HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K ∧ AreJoined s p₀ p))
    (by simpa only [not_eventually, not_forall, exists_prop] using hne)
  have : CompactSpace D.Surface := compactSpace_surface D
  have : ConnectedSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.connectedSpace
  -- no spheres on the surfaces of the curve, after a change of the parameter
  have hfree : ∀ᶠ t in 𝓝 0, (Z₁ t).IsSphereFree (crossingTuples D) :=
    eventually_isSphereFree (S := D.Surface) (AnalyticBridge.pointed D hd).isOfType
      (finite_crossingTuples D)
      (fun c hc => injective_of_mem_crossingTuples D hc) hZ₁
      (hZ0 ▸ isSphereFree_markedSurface hA₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hfree
  obtain ⟨ε, ψ, hε, hψ, hψδ, hψε⟩ := Beltrami.Deformation.exists_smooth_clamp 0 hδ
  set Z : ℝ → MarkedSurface D.Surface := fun t => Z₁ (ψ t) with hZdef
  have hZ : IsSurfaceFamily univ fun t => (Z t).map := hZ₁.comp hψ.contDiffOn (mapsTo_univ _ _)
  have hs : ∀ t, (Z t).IsSphereFree (crossingTuples D) := fun t => hball _ (hψδ t)
  obtain ⟨T⟩ := nonempty_nearbyProducts D hd Z hZ
  -- the times of the sequence
  have hpow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually (T.time_eq.and (Metric.ball_mem_nhds 0 hε)))
  have hZa : ∀ n, Z (T.time (2⁻¹ ^ (n + N))) = markedSurface (hA (n + N)) := fun n => by
    obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left N n)
    rw [h1, hZdef]
    dsimp only
    rw [hψε _ h2, hZi]
  have hZz : Z 0 = markedSurface hA₀ := by
    rw [hZdef]
    dsimp only
    rw [hψε 0 (Metric.mem_ball_self hε), hZ0]
  have ha : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ (n + N)) atTop (𝓝 0) :=
    hpow.comp (tendsto_add_atTop_nat N)
  -- the paths on the surfaces of the curve
  obtain ⟨J₀, hJ₀, hr₀, hlow₀⟩ := exists_path_of_eq (s := s) hd hq hq' hA₀ h₀ hZz
  choose L hL hrL hlowL using fun n =>
    exists_path_of_eq (s := s) hd hq hq' (hA (n + N)) (hch (n + N)).1 (hZa n)
  have hconv := tendsto_pullbackPath T ha hL hJ₀ (hlim.comp (tendsto_add_atTop_nat N)) hrL hr₀
  obtain ⟨O, hO, hway⟩ := T.exists_nhds_way hadm hq hq' hJ₀ (hlow₀.1 hreg₀)
  obtain ⟨n, h1, h2⟩ := ((ha.eventually hway).and (hconv.eventually hO)).exists
  obtain ⟨k1, k2, k3⟩ := h1 _ h2 ((isAlmostComplexPath_iff (intertwines_pullbackPath _ _)).1
    (hL n).1) fun r hr x hx => T.pullbackPath_of_mem (hL n) hr hx
  have hend : ∀ r ∈ Icc (0 : ℝ) 1, pullbackPath (T.map (2⁻¹ ^ (n + N))).symm (transitionPath T.map 0
      J₀ (2⁻¹ ^ (n + N)) (pullbackPath (T.map (2⁻¹ ^ (n + N))) (L n)) 1) r = L n r := fun r hr =>
    (pullbackPath_congr (T.map (2⁻¹ ^ (n + N))).symm fun x => k3 r hr x).trans
      (congrFun (transport_pullbackPath (Φ := T.map (2⁻¹ ^ (n + N))) (L n)) r)
  refine (hch (n + N)).2 ⟨(hlowL n).2 ?_, ?_⟩
  · have key : ∀ b, b = 2⁻¹ ^ (n + N) → IsLowRegular (D := recordDiagram D hd (Z (T.time b))) 4
          (markedGenerator (AnalyticBridge.pointed D hd) (Z (T.time b)) '' D.spinGenerators s)
          (pullbackPath (T.map b).symm (transitionPath T.map 0 J₀ (2⁻¹ ^ (n + N))
            (pullbackPath (T.map (2⁻¹ ^ (n + N))) (L n)) 1)) →
        IsLowRegular (D := recordDiagram D hd (Z (T.time (2⁻¹ ^ (n + N))))) 4
          (markedGenerator (AnalyticBridge.pointed D hd) (Z (T.time (2⁻¹ ^ (n + N)))) ''
            D.spinGenerators s) (L n) := by
      rintro _ rfl h
      exact isLowRegular_congr hend h
    exact key _ (transitionPoint_one 0 _) (k1 1).2
  choose P hP using fun t => exists_reads (Z (T.time (transitionPoint 0 (2⁻¹ ^ (n + N)) t)))
    (T.way J₀ (2⁻¹ ^ (n + N)) (pullbackPath (T.map (2⁻¹ ^ (n + N))) (L n)) t)
  refine ⟨P, isSmoothCurve_of_reads (fun t _ => hP t) ((hZ.comp (T.contDiff_time.comp
    (contDiff_transitionPoint 0 (2⁻¹ ^ (n + N)))).contDiffOn (mapsTo_univ _ _)).dependsSmoothly.mono
      (subset_univ _) subset_rfl) (T.dependsSmoothly_way hZ (fun t => (k1 t).1) k2), ?_, ?_,
    fun t _ => ⟨record D hd _ (hs _), _, isChoice_record hd _ (k1 t).1 (hP t), ?_⟩⟩
  · have key : ∀ (Y : MarkedSurface D.Surface) (_ : Y = Z 0)
        (Φ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1) ≃ₘ^∞⟮
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯
            SymmetricProductSpace Y.Carrier (D.genus + 1 - 1)),
        (∀ c, Φ (SymmetricProductSpace.mk c) =
          SymmetricProductSpace.mk fun k => (Z 0).map.symm.trans Y.map (c k)) →
        ∀ M, (∀ r ∈ Icc (0 : ℝ) 1, M r = J₀ r) → ∀ q : StructurePair D,
          Reads q Y (pullbackPath Φ.symm M) → AgreePairs q p₀ := by
      rintro _ rfl Φ hΦ M hM q h
      obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
        obtain ⟨c, rfl⟩ := SymmetricProductSpace.mk_surjective x
        exact (hΦ c).trans (congrArg SymmetricProductSpace.mk
          (funext fun k => (Z 0).map.apply_symm_apply (c k)))
      rw [show pullbackPath (Diffeomorph.refl _ _ _).symm M = M from transport_refl M] at h
      exact agreePairs_of_reads h hr₀ hM
    have h0 : ∀ b, b = 0 → ∀ M, (∀ r ∈ Icc (0 : ℝ) 1, M r = J₀ r) → ∀ q : StructurePair D,
        Reads q (Z (T.time b)) (pullbackPath (T.map b).symm M) → AgreePairs q p₀ := by
      rintro _ rfl
      exact key _ (congrArg Z T.time_zero) _ T.isTrivialisedFamily.apply_base
    exact h0 _ (transitionPoint_zero 0 _) _ (fun r hr => funext fun x =>
      transitionPath_zero hJ₀.1 hr (T.isUnit_add_referencePath hJ₀ hr x)) _ (hP 0)
  · have key : ∀ b, b = 2⁻¹ ^ (n + N) → ∀ q : StructurePair D, Reads q (Z (T.time b))
          (pullbackPath (T.map b).symm (transitionPath T.map 0 J₀ (2⁻¹ ^ (n + N))
            (pullbackPath (T.map (2⁻¹ ^ (n + N))) (L n)) 1)) → AgreePairs q (p (n + N)) := by
      rintro _ rfl q h
      exact agreePairs_of_reads h (hrL n) hend
    exact key _ (transitionPoint_one 0 _) _ (hP 1)
  · have hr := (k1 t).2
    rw [← spinGenerators_record D hd (hs _)] at hr
    exact hr.hasRegularLowDiscs hq hq' (k1 t).1

end FurtherNotions
