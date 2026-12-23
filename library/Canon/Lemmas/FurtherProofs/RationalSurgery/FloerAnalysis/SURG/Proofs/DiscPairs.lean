/-
Pairs of systems which bound discs in one handlebody have vanishing differential.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.JoinedWaves

/-!
# Pairs in one handlebody

Let the circles of both families of a diagram with one basepoint bound discs in one handlebody of
a splitting of a three-manifold along the surface, and let them meet in two points for every
index and in no others.  Systems off a point whose circles bound discs in one handlebody are
joined off the point, so both families are joined to two waves in bands about the upper one, and
the hat differential vanishes for generic paths: every generator, in particular the top one, is a
cycle.

## Main results

* `FloerAnalysis.MOV.systemsJoined_of_isSmoothHeegaardSplitting`: the systems are joined.
* `FloerAnalysis.Surgery.isJoinedToWaves_of_boundsDiscIn`: the families are joined to waves.
* `FloerAnalysis.Surgery.holdsForGenericPath_eq_zero_of_boundsDiscIn`: the differential.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {g : ℕ}
  {H₁ H₂ : Set M.carrier}

/-- **Systems in one handlebody.**  On the surface of a splitting two systems off a point whose
circles bound discs in the first handlebody are joined off the point. -/
theorem MOV.systemsJoined_of_isSmoothHeegaardSplitting {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsSmoothHeegaardSplitting g H₁ H₂) {n : ℕ}
    (hS : Surface.IsOfType S n 0 0) {e : S → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hrange : range e = H₁ ∩ H₂) {w₀ : S}
    {γ γ' : Fin n → Circle → S} (hγ : MOV.IsSystem {w₀} γ) (hγ' : MOV.IsSystem {w₀} γ')
    (hnull : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ γ i)) (hnull' : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ γ' i)) :
    MOV.SystemsJoined {w₀} γ γ' := by
  obtain ⟨N, -, hN₁, hN₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting h
  subst hN₁ hN₂
  refine MOV.systemsJoined_of_boundsDiscIn_lowSide N hS he ?_ hγ hγ' hnull hnull'
  rw [hrange, frontier_eq_closure_inter_closure, N.middle.isOpen_lowSide.isClosed_compl.closure_eq]

namespace Surgery

open _root_.FloerAnalysis.Surgery
open _root_.FloerAnalysis.Isotopy (IsBandFamily bandCurve waveGraph wave)

/-- **Joined to waves.**  Families that meet twice for every index and no others, and whose
circles bound discs in one handlebody, are joined to two waves. -/
theorem isJoinedToWaves_of_boundsDiscIn {D : PointedDiagram} (hk : D.k = 1)
    (hs : IsSmoothHeegaardSplitting g H₁ H₂) {e : D.Surface → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hrange : range e = H₁ ∩ H₂)
    (hpair : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    (htwo : ∀ i, (range (D.lower i) ∩ range (D.upper i)).ncard = 2)
    (hl : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ D.lower i))
    (hu : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ D.upper i)) :
    IsJoinedToWaves (range D.w) D.lower D.upper := by
  classical
  have := D.isOfType.compactSpace
  have := D.isOfType.connectedSpace
  have := SmoothEmbedding.isManifold_real D.Surface
  have hd : D.d = D.genus := by have := D.d_add_one; omega
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := hd ▸ D.isOfType
  obtain ⟨m₀⟩ : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
  have hw : range D.w = {D.w m₀} := by
    have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    exact Set.ext fun x => ⟨fun ⟨m, hm⟩ => by rw [← hm, Subsingleton.elim m m₀]; rfl,
      fun hx => ⟨m₀, hx.symm⟩⟩
  have hsl : MOV.IsSystem (range D.w) D.lower :=
    (MOV.isSystem_lower hk (z := ∅) fun i => disjoint_empty _).mono subset_union_left
  have hsu : MOV.IsSystem (range D.w) D.upper :=
    (MOV.isSystem_upper hk (z := ∅) fun i => disjoint_empty _).mono subset_union_left
  -- bands about the upper circles
  have hK : IsClosed (range D.w) := (finite_range D.w).isClosed
  have hc := Isotopy.isCircleSystem_comp_exp hsu.isSmoothEmbedding hsu.disjoint hsu.disjoint_avoid
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hc.contMDiff hc.periodic
    hc.velocity_ne_zero hc.injective hc.disjoint hK fun i =>
      disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hc.notMem i θ
  have hF : IsBandFamily (range D.w) G := ⟨hG, hGd, hGK⟩
  have hcore : ∀ i, range (fun t => G i (t, 0)) = range (D.upper i) := fun i => by
    rw [show (fun t => G i (t, 0)) = D.upper i ∘ Circle.exp from funext (hG0 i),
      Circle.exp_surjective.range_comp]
  -- small waves are systems
  have hsys : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 / 4 → MOV.IsSystem (range D.w) (bandCurve G v) := by
    intro v hv
    have hv1 : |v.1| + |v.2| < 1 := hv.trans (by norm_num)
    have hcv := hF.isCircleSystem_waveGraph hv1
    have hr : ∀ i, range (bandCurve G v i) = range (waveGraph G v i) :=
      fun i => hF.range_bandCurve v i
    refine ⟨hcv.isSmoothEmbedding_circleDescent, fun i j hij => ?_, fun i => ?_, ?_⟩
    · show Disjoint (range (bandCurve G v i)) (range (bandCurve G v j))
      rw [hr, hr]
      exact hcv.disjoint hij
    · rw [hr, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hcv.notMem i θ
    · have key := isPreconnected_diff_graphs hG hGd (D := ∅) (fun _ _ _ => notMem_empty _)
        (a := 1 / 4) (by norm_num) (h := fun _ => wave v) (fun _ => Isotopy.periodic_wave v)
        (fun _ s => (Isotopy.abs_wave_le v s).trans_lt hv)
        (isPreconnected_diff_strips hG hGd (fun _ _ _ => notMem_empty _) (by norm_num) (by norm_num)
          (by simpa [hcore] using hsu.isPreconnected_compl))
      convert key using 2
      simp only [union_empty]
      exact iUnion_congr fun i => hF.range_bandCurve v i
  -- and bound discs
  have hdisc : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 / 4 → ∀ i, MOV.BoundsDiscIn H₁
      (e ∘ bandCurve G v i) := by
    intro v hv i
    set P : ℝ × Circle → D.Surface := fun q => bandCurve G (q.1 • v) i q.2
    have hP : Continuous P := by
      have hc : Continuous fun q : ℝ × ℝ => G i (q.2, wave (q.1 • v) q.2) :=
        (hG i).contMDiff.continuous.comp (continuous_snd.prodMk
          (by simp only [wave, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; fun_prop))
      refine ((IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        isLocalHomeomorph_circleExp.isOpenMap⟩).isQuotientMap.continuous_iff).2 ?_
      exact hc.congr fun q => (Manifold.circleDescent_exp (γ := waveGraph G (q.1 • v) i)
        (fun θ => by
          show G i (θ + 2 * π, wave (q.1 • v) (θ + 2 * π)) = G i (θ, wave (q.1 • v) θ)
          rw [Isotopy.periodic_wave, (hG i).periodic]) q.2).symm
    have hA : ∀ x, e x ∈ H₁ := fun x => (hrange.le (mem_range_self x)).1
    have h0 : MOV.BoundsDiscIn H₁ fun u => e (P (0, u)) := by
      refine MOV.exists_disc_of_range_eq (f := e ∘ D.upper i)
        (he.isEmbedding.comp (hsu.isSmoothEmbedding i).isEmbedding)
        (he.isEmbedding.continuous.comp (hP.comp (continuous_const.prodMk continuous_id))) ?_ (hu i)
      rw [show (fun u => e (P (0, u))) = e ∘ bandCurve G 0 i from funext fun u => by simp [P],
        range_comp, range_comp, hF.range_bandCurve_zero, hcore]
    rw [show e ∘ bandCurve G v i = fun u => e (P (1, u)) from funext fun u => by simp [P]]
    exact MOV.exists_disc_of_homotopy (G := fun q => e (P q))
      (he.isEmbedding.continuous.comp hP) (fun t _ u => hA _) h0
  -- the two waves
  set v' : ℝ × ℝ := (0, 1 / 8)
  have hv' : |v'.1| + |v'.2| < 1 / 4 := by norm_num [v']
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 / 4 := by simp
  have hne : v' ≠ (0 : ℝ × ℝ) := fun h => by simpa [v'] using congrArg Prod.snd h
  have hj : ∀ {a b : Fin D.d → Circle → D.Surface}, MOV.IsSystem (range D.w) a →
      MOV.IsSystem (range D.w) b → (∀ i, MOV.BoundsDiscIn H₁ (e ∘ a i)) →
      (∀ i, MOV.BoundsDiscIn H₁ (e ∘ b i)) → MOV.SystemsJoined (range D.w) a b := by
    rw [hw]
    exact fun ha hb hna hnb =>
      MOV.systemsJoined_of_isSmoothHeegaardSplitting hs hS he hrange ha hb hna hnb
  refine ⟨hpair, htwo, G, v', 0, bandCurve G v', bandCurve G 0, hF, hv'.trans (by norm_num),
    by simp, hne, hsys v' hv', hsys 0 h0, ?_, fun i => rfl, fun i => rfl,
    hj hsl (hsys v' hv') hl (hdisc v' hv'), hj hsu (hsys 0 h0) hu (hdisc 0 h0)⟩
  exact fun i j s t hst => (hF.isTransverse_waveGraph (hv'.trans (by norm_num)) (by simp)
    hne).velocity_circleDescent (hF.isCircleSystem_waveGraph (hv'.trans (by norm_num)))
    (hF.isCircleSystem_waveGraph (by simp)) i j s t hst

/-- **The differential vanishes.**  For generic paths the hat differential of an admissible
diagram of such families is zero. -/
theorem holdsForGenericPath_eq_zero_of_boundsDiscIn (I : BP.MoveInputs) {D : PointedDiagram}
    (hk : D.k = 1) (hD : D.IsAdmissible) (hs : IsSmoothHeegaardSplitting g H₁ H₂)
    {e : D.Surface → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hrange : range e = H₁ ∩ H₂)
    (hpair : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    (htwo : ∀ i, (range (D.lower i) ∩ range (D.upper i)).ncard = 2)
    (hl : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ D.lower i))
    (hu : ∀ i, MOV.BoundsDiscIn H₁ (e ∘ D.upper i)) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 :=
  (isJoinedToWaves_of_boundsDiscIn hk hs he hrange hpair htwo hl hu).holdsForGenericPath_eq_zero
    I hk hD A

end Surgery

end FurtherProofs.RationalSurgery.FloerAnalysis

end
