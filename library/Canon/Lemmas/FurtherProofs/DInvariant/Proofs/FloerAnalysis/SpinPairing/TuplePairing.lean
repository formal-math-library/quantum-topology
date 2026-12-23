import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.SpinPairing.PairingLifts
import Canon.Lemmas.FloerAnalysis.SpinPairing.PeriodicJumps
import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabTurns
import Canon.Lemmas.FloerAnalysis.SpinPairing.SmoothField
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleEuler
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SlabDegree

/-!
# The pairing of a tuple

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Proposition 7.5: the first Chern class of the class of a tuple pairs with a periodic domain to its
Euler measure plus twice its point measures at the tuple
(`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_hasChernPairing_tuple`). The field of
the tuple is the compatible one outside small discs on the surface; the degree of a slab dual map
against it and the Euler measure are both read from the turns of its lifts along the edges of the
bands.
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}

/-- **The pairing of a periodic domain with the class of a tuple** is its Euler measure plus twice
its point measures at the tuple. -/
theorem exists_hasChernPairing_tuple {n : ℕ} {H₁ H₂ : Set M}
    {a b : Fin (n + 1 - 1) → Circle → S} {z : S}
    (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j)
      fun _ => ι z)
    {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ q, ((he.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun q)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b j (Circle.exp θ))
    {w v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) w)
    {x : Fin (n + 1 - 1) → S} (σ : Equiv.Perm (Fin (n + 1 - 1)))
    (hxa : ∀ k, x k ∈ range (a k)) (hxb : ∀ k, x k ∈ range (b (σ k)))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v) {P : S → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) {z} P) :
    ∃ K : ℤ, HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) (extend ι P 0)
        (Manifold.VectorFieldClass.mk v hv) K ∧
      (K : ℚ) = eulerMeasure (range ∘ a) (range ∘ b) P +
        2 * ∑ k, pointMeasureAt (range ∘ a) (range ∘ b) P (x k) := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  have : T2Space S := hemb.t2Space
  have : Nonempty S := ⟨z⟩
  have hH := hD.isHeegaardSplitting.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hιl : range ι = F.level := hrange.trans hFl.symm
  have hlevel : ∀ p, ι p ∈ F.level := fun p => hιl.le (mem_range_self p)
  have : PreconnectedSpace S := by
    refine ⟨hemb.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hrange]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  have : CompactSpace S := ⟨hemb.isCompact_iff.2 (by
    rw [image_univ, hιl]; exact F.isClosed_level.isCompact)⟩
  -- the signs
  set L := frameMap he
  have hLi : ∀ q, Injective (L q) := injective_frameMap he
  have hLc := continuous_frameMap he
  have hLi₂ : ∀ q, Injective (-L q) := fun q => neg_injective.comp (hLi q)
  have hL₂ : ∀ q (u : TangentSpace (𝓡 3) q), (-L q) (-u) = L q u := fun q u => by simp
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi F.f_smooth
    (fun p => show ι p ∈ F.level from hlevel p)
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hlevel p))).ne'
  have hsign₂ : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι (fun q => -L q) (fun q => -w q) (chartAt ℂ p₀) u :=
    fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ c : ℂ, chartVel ι (fun q => -L q) (chartAt ℂ p₀) u c =
        -chartVel ι L (chartAt ℂ p₀) u c := fun c => rfl
    have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
      simp [triple]
      ring
    simp only [surfaceTriple, hneg, hL₂]
    exact congrArg _ (htn _ _ _).symm
  -- the circles
  have hFc' : ∀ i, range (fun s => ι (a i s)) = F.circle i := fun i => (hFc i).symm
  have hGc' : ∀ j, range (fun s => ι (b j s)) = G.circle j := fun j => (hGc j).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hC' : ∀ j, IsCompact (G.circle j) := fun j =>
    hGc' j ▸ isCompact_range (hemb.continuous.comp (hb.continuous j))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc' i ▸ range_nonempty _
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc' j ▸ range_nonempty _
  have hmemF : ∀ {p : S} {i}, ι p ∈ F.circle i ↔ p ∈ range (a i) := fun {p i} => by
    rw [← hFc' i]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hemb.injective hc⟩, fun ⟨c, hc⟩ => ⟨c, congrArg ι hc⟩⟩
  have hmemG : ∀ {p : S} {j}, ι p ∈ G.circle j ↔ p ∈ range (b j) := fun {p j} => by
    rw [← hGc' j]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hemb.injective hc⟩, fun ⟨c, hc⟩ => ⟨c, congrArg ι hc⟩⟩
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hcd' : Pairwise fun i j => Disjoint (G.circle i) (G.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (G.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hza : ∀ i, z ∉ range (a i) := fun i h => (hD.basepoint_mem 0).2
    (Or.inl (mem_iUnion.2 ⟨i, h.imp fun _ => congrArg ι⟩))
  have hzb : ∀ j, z ∉ range (b j) := fun j h => (hD.basepoint_mem 0).2
    (Or.inr (mem_iUnion.2 ⟨j, h.imp fun _ => congrArg ι⟩))
  -- separated bands away from the basepoint
  obtain ⟨V, hV, hCV, hVz, hVd⟩ := exists_pairwise_separated hC (isCompact_singleton (x := ι z))
    hcd fun i => disjoint_singleton_right.2 (mt hmemF.1 (hza i))
  obtain ⟨B, hBV⟩ := F.exists_bands (L := L) hLc hLi hC hne hV hCV hVd
  obtain ⟨V', hV', hCV', hVz', hVd'⟩ := exists_pairwise_separated hC'
    (isCompact_singleton (x := ι z)) hcd' fun j => disjoint_singleton_right.2 (mt hmemG.1 (hzb j))
  obtain ⟨B', hBV'⟩ := G.exists_bands (L := fun q => -L q) hLc.neg hLi₂ hC' hne' hV' hCV' hVd'
  have hBl : ∀ i, B.band i ⊆ F.level := fun i => (B.band_spec i (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  have hBc : ∀ i, IsCompact (B.band i) := fun i => (B.band_spec i (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).1
  have hBc' : ∀ j, IsCompact (B'.band j) := fun j => (B'.band_spec j (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).1
  have hBl' : ∀ j, B'.band j ⊆ F.level := fun j => hlev ▸ (B'.band_spec j (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1
  -- the jumps
  have hPc := DomainBoundary.eq_on_regions_of_isPeriodicDomain hP
  obtain ⟨A, A', hA, hA'⟩ := exists_jumps ha hb hab (x := SymmetricProductSpace.mk x)
    ⟨⟨x, hxa, rfl⟩, ⟨x ∘ σ.symm, fun j => by simpa using hxb (σ.symm j),
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by simp [comp_assoc]⟩⟩⟩ hP
  obtain ⟨Φ, ρ, hΦ⟩ := exists_band_jumps B hι hemb hdι hιl hLc hLi hτ hsign ha hb hFc' hPc hA
  obtain ⟨Φ', ρ', hΦ'⟩ := exists_band_jumps B' hι hemb hdι (hιl.trans hlev.symm) hLc.neg hLi₂ hτ
    hsign₂ hb ha hGc' (fun p hp => by rw [union_comm] at hp ⊢; exact hPc p hp) hA'
  -- the discs
  set c : Option (Fin (n + 1 - 1)) → S := fun k => k.elim z x
  have hcinj : Injective c := by
    rintro (_ | k) (_ | l) h
    · rfl
    · exact absurd ((show z = x l from h) ▸ hxa l) (hza l)
    · exact absurd ((show x k = z from h) ▸ hxa k) (hza k)
    · exact congrArg some (not_ne_iff.1 fun hne =>
        disjoint_left.1 (ha.disjoint hne) (hxa k) ((show x k = x l from h) ▸ hxa l))
  have hcB : ∀ k i, ι (c k) ∈ B.band i → k = some i ∧ ι (c k) ∈ F.circle i := by
    rintro (_ | k) i hi
    · exact absurd rfl (disjoint_left.1 (hVz i) (hBV i hi))
    · obtain rfl : i = k := not_ne_iff.1 fun hne =>
        disjoint_left.1 (hVd hne) (hBV i hi) (hCV k (hmemF.2 (hxa k)))
      exact ⟨rfl, hmemF.2 (hxa i)⟩
  have hcB' : ∀ k j, ι (c k) ∈ B'.band j → k = some (σ.symm j) ∧ ι (c k) ∈ G.circle j := by
    rintro (_ | k) j hj
    · exact absurd rfl (disjoint_left.1 (hVz' j) (hBV' j hj))
    · obtain rfl : j = σ k := not_ne_iff.1 fun hne =>
        disjoint_left.1 (hVd' hne) (hBV' j hj) (hCV' _ (hmemG.2 (hxb k)))
      exact ⟨by rw [σ.symm_apply_apply], hmemG.2 (hxb k)⟩
  obtain ⟨r₁, hr₁, hr₁t, hband, hd⟩ := exists_disc_radii hcinj fun k =>
    hemb.continuous.continuousAt.preimage_mem_nhds
      ((eventually_avoid_bands B hC hne (e := some) (hcB k)).and
        (eventually_avoid_bands B' hC' hne' (e := fun j => some (σ.symm j)) (hcB' k)))
  set J : Option (Fin (n + 1 - 1)) → ℂ → M := fun k u => ι ((chartAt ℂ (c k)).symm u)
  -- smaller discs, outside which the field is kept
  choose θx hθx using fun k => (B.mem_circle_iff_param hC hne).1 (hmemF.2 (hxa k))
  choose r' hr' hr'lt hturn using fun k => winds_factor_crossing (L := L) (i := k) hι hemb hdι hιl
    (B.isRadius k) (B.ε_le k) (B.crossing k) hLc hLi (B.ε_pos k) (B.inj k) hτ hsign (hθx k)
    (hr₁ (some k)) (hr₁t (some k))
  set r₀ : Option (Fin (n + 1 - 1)) → ℝ := fun k => k.elim (r₁ none / 2) r'
  have hr₀lt : ∀ k, r₀ k < r₁ k := by
    rintro (_ | k)
    exacts [half_lt_self (hr₁ none), hr'lt k]
  have hr₀ : ∀ k, 0 < r₀ k := by
    rintro (_ | k)
    exacts [half_pos (hr₁ none), hr' k]
  set U₀ : Set S := ⋃ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (r₀ k)
  have hU₀ : IsOpen U₀ := isOpen_iUnion fun k =>
    (chartAt ℂ (c k)).symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (hr₀lt k).le)).trans (hr₁t k))
  have hcU₀ : ∀ k, c k ∈ U₀ := fun k => mem_iUnion.2 ⟨k, chartAt ℂ (c k) (c k),
    mem_ball_self (hr₀ k), (chartAt ℂ (c k)).left_inv (mem_chart_source ℂ _)⟩
  set P₀ : Set M := ((⋃ i, B.caps i) ∪ ⋃ j, B'.caps j) ∪ ι '' U₀ᶜ
  obtain ⟨u₀, hu₀, hu₀c, hu₀w⟩ := exists_eqOn_caps hw hlev B B' hC hne hC' hne' hemb.continuous
    hemb.injective hlevel (x := x) (z := z) σ (fun k => (hxa k).imp fun _ => congrArg ι)
    (fun k => (hxb k).imp fun _ => congrArg ι) (hrange ▸ mem_range_self z)
    (fun p hp => by
      obtain ⟨k, rfl⟩ : ∃ k, c k = p := hp.elim (fun h => ⟨none, h.symm⟩) fun ⟨k, h⟩ => ⟨some k, h⟩
      exact ⟨fun i hi => (hcB k i hi).2, fun j hj => (hcB' k j hj).2⟩)
    hv hball hU₀ (hcU₀ none) fun k => hcU₀ (some k)
  -- the lifts
  set n₀ : M → ℝ × ℂ := fun q => L q (u₀ q)
  have hn₀ : ∀ q, n₀ q ≠ 0 := fun q h => hu₀.2.1 q (hLi q (h.trans (map_zero _).symm))
  have hn₀c : Continuous n₀ := continuous_frame hLc hu₀.1
  have hn₀w : ∀ q ∈ P₀, n₀ q = L q (w q) := fun q hq => congrArg (L q) (hu₀w q hq)
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below hn₀c hn₀
  have habove : ∀ q, F.c ≤ F.f q → q ∈ G.below := fun q hq => by
    rw [hGb]
    by_cases hqb : q ∈ F.below
    · exact (hFl.le (le_antisymm hqb hq : q ∈ F.level)).2
    · exact ((hH.ge (mem_univ q)).resolve_left (hFb ▸ hqb))
  obtain ⟨s₂, hs₂, hs₂p⟩ := exists_lift_above F G habove hn₀c hn₀ 3
  have hmono : ∀ q, F.f q ≤ F.f (F.Θ 3 q) := fun q => by
    by_cases hw0 : w q = 0
    · rw [F.flow_of_zero hw0]
    · simpa [F.flow_zero] using (F.strictMono_flow hw0).monotone (show (0 : ℝ) ≤ 3 by norm_num)
  have hGK : G.below ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq => by
    refine le_trans ?_ (hmono q)
    by_cases hqb : q ∈ F.below
    · exact (hFl.ge ⟨hFb ▸ hqb, hGb ▸ hq⟩ : F.f q = F.c).ge
    · exact le_of_not_ge hqb
  have hlK : F.level ⊆ {q | F.c ≤ F.f (F.Θ 3 q)} := fun q hq =>
    le_trans (le_of_eq hq.symm) (hmono q)
  have hlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  choose m hms hm using fun i => exists_edge_turns B i (hC i) (hne i) hLc hLi hn₀ hs₁ hs₁p hlK
    hs₂ hs₂p fun q hq => hn₀w q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩)))
  have hm' : ∀ j, ∀ δ : ℤ, δ = 1 ∨ δ = -1 →
      Winds (fun θ => normal (s₂ (B'.param j ((δ : ℝ) * B'.ε j, θ)))
        (G.levelVector j (fun q => -L q) (sideLoop (B'.R j) ((δ : ℝ) * B'.ε j) θ)
          (sideVel (B'.R j) θ))) (-(δ * B'.o j)) := fun j δ hδ => by
    have hsub : ∀ q ∈ B'.caps j, q ∈ G.below := fun q hq =>
      ((B'.caps_spec j (hC' j) (hne' j)).2 q hq).1
    refine winds_edge B' j hLc.neg hLi₂ (hs₂.mono fun q hq => hGK (hsub q hq)) (fun q hq => ?_) hδ
    rw [hL₂, ← hn₀w q (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hq⟩)))]
    exact hs₂p q (hGK (hsub q hq))
  -- lifts on the discs
  have hU : ∀ p ∉ U₀, n₀ (ι p) = L (ι p) (w (ι p)) := fun p hp =>
    hn₀w _ (Or.inr (mem_image_of_mem _ hp))
  have hball01 : ∀ k, (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (r₀ k) ⊆
      (chartAt ℂ (c k)).symm '' ball (chartAt ℂ (c k) (c k)) (r₁ k) := fun k =>
    image_mono (ball_subset_ball (hr₀lt k).le)
  have hJc : ∀ k, ContinuousOn (J k) (closedBall (chartAt ℂ (c k) (c k)) (r₁ k)) := fun k =>
    hemb.continuous.comp_continuousOn ((chartAt ℂ (c k)).continuousOn_symm.mono (hr₁t k))
  have hJi : ∀ k, InjOn (J k) (closedBall (chartAt ℂ (c k) (c k)) (r₁ k)) := fun k u hu v hv e =>
    (chartAt ℂ (c k)).symm.injOn (hr₁t k hu) (hr₁t k hv) (hemb.injective e)
  choose r hr hrp using fun k => exists_disc_lift (hr₁ k) (hJc k) (hJi k)
    (N := fun q => L q (w q)) (continuous_frame hLc hw.1.continuous).continuousOn
    fun q hq h => by
      obtain ⟨u, -, rfl⟩ := hq
      exact F.ne_zero_of_level (hlevel _) (hLi _ (h.trans (map_zero _).symm))
  have hout : ∀ k, ∀ u ∈ closedBall (chartAt ℂ (c k) (c k)) (r₁ k),
      u ∉ ball (chartAt ℂ (c k) (c k)) (r₀ k) → (chartAt ℂ (c k)).symm u ∉ U₀ :=
    fun k u hu hu' h => by
    obtain ⟨l, v, hv, he⟩ := mem_iUnion.1 h
    have hv' := closedBall_subset_closedBall (hr₀lt l).le (ball_subset_closedBall hv)
    rcases eq_or_ne l k with rfl | hlk
    · exact hu' ((chartAt ℂ (c l)).symm.injOn (hr₁t l hv') (hr₁t l hu) he ▸ hv)
    · exact disjoint_left.1 (hd hlk) (mem_image_of_mem _ hv') (he ▸ mem_image_of_mem _ hu)
  have hrim : ∀ k θ, chartAt ℂ (c k) (c k) + r₁ k * rim θ ∈
      closedBall (chartAt ℂ (c k) (c k)) (r₁ k) ∧
      chartAt ℂ (c k) (c k) + r₁ k * rim θ ∉ ball (chartAt ℂ (c k) (c k)) (r₀ k) := fun k θ => by
    constructor
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul_rim (hr₁ k).le]
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_rim (hr₁ k).le]
      exact (hr₀lt k).not_gt
  have hn₀rim : ∀ k θ, n₀ (J k (chartAt ℂ (c k) (c k) + r₁ k * rim θ)) =
      L _ (w (J k (chartAt ℂ (c k) (c k) + r₁ k * rim θ))) := fun k θ =>
    hU _ (hout k _ (hrim k θ).1 (hrim k θ).2)
  have hJl : ∀ k, J k '' closedBall (chartAt ℂ (c k) (c k)) (r₁ k) ⊆ F.level := fun k =>
    image_subset_iff.2 fun u _ => hlevel _
  have hsome : ∀ k : Fin (n + 1 - 1), Winds (fun θ =>
      spinorFactor (r (some k) (J (some k) (chartAt ℂ (x k) (x k) + r₁ (some k) * rim θ)))
        (s₂ (J (some k) (chartAt ℂ (x k) (x k) + r₁ (some k) * rim θ)))) τ := fun k => by
    refine winds_factor_disc (N := fun q => L q (w q)) (hr₁ _) (hJc _) (fun q _ => hn₀ q)
      (hn₀rim (some k)) (hs₁.mono ((hJl _).trans hlb))
      (fun q hq => hs₁p q (hlb (hJl _ hq))) (hs₂.mono ((hJl _).trans hlK))
      (fun q hq => hs₂p q (hlK (hJl _ hq)))
      (fun θ => hrp (some k) _ (mem_image_of_mem _ (hrim (some k) θ).1)) ?_
    set Q : Set M := (B.band k \ J (some k) '' ball (chartAt ℂ (x k) (x k)) (r' k)) ∪ B.caps k ∪
      J (some k) '' (closedBall (chartAt ℂ (x k) (x k)) (r₁ (some k)) \
        ball (chartAt ℂ (x k) (x k)) (r' k))
    have hQ : Q ⊆ P₀ := by
      refine union_subset (union_subset (fun q hq => ?_) fun q hq =>
        Or.inl (Or.inl (mem_iUnion.2 ⟨k, hq⟩))) ?_
      · obtain ⟨p, rfl⟩ := hιl.ge (hBl k hq.1)
        refine Or.inr (mem_image_of_mem _ fun h => ?_)
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        obtain ⟨u, hu, rfl⟩ := hl
        obtain rfl := (hband l (mem_image_of_mem _ (closedBall_subset_closedBall (hr₀lt l).le
          (ball_subset_closedBall hu)))).1.1 k hq.1
        exact hq.2 (mem_image_of_mem _ hu)
      · rintro _ ⟨u, hu, rfl⟩
        exact Or.inr (mem_image_of_mem _ (hout (some k) u hu.1 hu.2))
    have hQb : Q ⊆ F.below := union_subset (union_subset (sdiff_subset.trans ((hBl k).trans hlb))
      fun q hq => ((B.caps_spec k (hC k) (hne k)).2 q hq).1)
      (((image_mono sdiff_subset).trans (hJl (some k))).trans hlb)
    exact hturn k (Q := Q) (subset_union_left.trans subset_union_left)
      (fun δ hδ => (show F.capSet k (B.R k) (sideLoop (B.R k) δ) ⊆ B.caps k by
        rcases (abs_eq (B.ε_pos k).le).1 hδ with rfl | rfl
        exacts [subset_union_left, subset_union_right]).trans
          (subset_union_right.trans subset_union_left))
      subset_union_right (hs₁.mono hQb) (fun q hq => hn₀w q (hQ hq) ▸ hs₁p q (hQb hq))
      (hr (some k)) (hrp (some k))
  have hη : ∀ k, Continuous fun θ => J k (chartAt ℂ (c k) (c k) + r₁ k * rim θ) := fun k =>
    (hJc k).comp_continuous (continuous_const.add (continuous_const.mul continuous_rim))
      fun θ => (hrim k θ).1
  obtain ⟨μ₀, hμ₀⟩ := exists_winds (g := fun θ => spinorFactor
      (r none (J none (chartAt ℂ z z + r₁ none * rim θ)))
      (s₂ (J none (chartAt ℂ z z + r₁ none * rim θ))))
    ((continuousOn_spinorFactor (hr none) (hs₂.mono ((hJl none).trans hlK))
      fun q hq => (hrp none q hq).2).comp_continuous (hη none)
        fun θ => mem_image_of_mem _ (hrim none θ).1)
    (fun θ e => by
      have hq := mem_image_of_mem (J none) (hrim none θ).1
      have h2 := hs₂p _ (hlK (hJl none hq))
      rw [hn₀rim none θ] at h2
      refine h2.2 ?_
      rw [eq_spinorFactor (hn₀rim none θ ▸ hn₀ _) (hrp none _ hq).1 (hrp none _ hq).2 h2.1]
      simp only [c, Option.elim] at e ⊢
      simp [e])
    fun θ => by simp only [periodic_rim θ]
  -- the Euler measure
  have heuler := eulerMeasure_add_pointMeasures B B' hι hemb hdι hιl hlev hLc hLi hτ hsign hsign₂
    ha hb hab hsa hsb hFc' hGc' hPc hA hA' hΦ hΦ' hza hzb (hP.2.1 z rfl) σ hxa hxb (c := c) rfl
    (fun _ => rfl) hr₁ hr₁t hd
    (fun k p hp => ⟨(hband k hp).1.1, (hband k hp).2.1, (hband k hp).1.2, (hband k hp).2.2⟩)
    (hs₂.mono hlK)
    (fun p hp => hU p (fun h => hp (iUnion_mono hball01 h)) ▸ hs₂p _ (hlK (hlevel p)))
    hm hm' (r := r)
    (fun k => (hr k).comp hemb.continuous.continuousOn
      fun p ⟨u, hu, hup⟩ => hup ▸ mem_image_of_mem _ hu)
    (fun k p ⟨u, hu, hup⟩ => hup ▸ hrp k _ (mem_image_of_mem _ hu))
    (μ := fun k => k.elim μ₀ fun _ => τ) (fun _ => rfl)
    (fun k => k.rec hμ₀ hsome)
  -- the pairing
  set φ := extend ι P 0
  have hφι : ∀ p, φ (ι p) = P p := fun p => hemb.injective.extend_apply P 0 p
  have hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun j => ι ∘ b j) (range fun _ : Fin 1 => ι z) φ := by
    have h := Diag.isPeriodicDomain_image hemb (φ := φ) (h := by
      rwa [show φ ∘ ι = P from funext hφι])
    rwa [image_univ, hrange, image_iUnion, image_iUnion, image_singleton,
      ← range_const (ι := Fin 1),
      funext fun i => (range_comp ι (a i)).symm, funext fun j => (range_comp ι (b j)).symm] at h
  have hread : ∀ {q : M}, q ∈ F.level → φ q = P (invFun ι q) := fun {q} hq => by
    obtain ⟨p, rfl⟩ := hιl.ge hq
    rw [hφι, leftInverse_invFun hemb.injective p]
  have hev : ∀ {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ| ≤ e := fun he' =>
    eventually_of_mem (Ioo_mem_nhdsGT he') fun δ hδ => by rw [abs_of_pos hδ.1]; exact hδ.2.le
  obtain ⟨θ, hθ, hθ1, hdual, hθslab⟩ := exists_dual_slab hD F hFb hFl (fun i => hFc i) G hGb
    (hGl.trans (inter_comm _ _)) (fun j => hGc j) B B' hφ
    (a := fun i => τ * ρ i * B.o i * A i) (b := fun j => τ * ρ' j * B'.o j * A' j)
    (fun i θ hθ => by
      have h0 : B.param i (0, θ) ∈ F.level :=
        hBl i (mem_image_of_mem _ ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩)
      obtain ⟨p, hp⟩ := hιl.ge h0
      have hnot : invFun ι (B.param i (0, θ)) ∉ ⋃ k, range (b k) := fun h => hθ (by
        rw [← hp, leftInverse_invFun hemb.injective p] at h
        obtain ⟨k, c, hc⟩ := mem_iUnion.1 h
        exact hp ▸ mem_iUnion.2 ⟨k, c, congrArg ι hc⟩)
      filter_upwards [(hΦ i).2.2.2.2.2 θ hnot, hev (B.ε_pos i)] with δ hδ hδe
      have hl : ∀ d, |d| ≤ B.ε i → B.param i (d, θ) ∈ F.level := fun d hd =>
        hBl i (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
      rw [hread (hl δ hδe), hread (hl _ ((abs_neg δ).le.trans hδe)), hδ])
    (fun j θ hθ => by
      have h0 : B'.param j (0, θ) ∈ F.level :=
        hBl' j (mem_image_of_mem _ ⟨⟨by linarith [B'.ε_pos j], (B'.ε_pos j).le⟩, mem_univ _⟩)
      obtain ⟨p, hp⟩ := hιl.ge h0
      have hnot : invFun ι (B'.param j (0, θ)) ∉ ⋃ k, range (a k) := fun h => hθ (by
        rw [← hp, leftInverse_invFun hemb.injective p] at h
        obtain ⟨k, c, hc⟩ := mem_iUnion.1 h
        exact hp ▸ mem_iUnion.2 ⟨k, c, congrArg ι hc⟩)
      filter_upwards [(hΦ' j).2.2.2.2.2 θ hnot, hev (B'.ε_pos j)] with δ hδ hδe
      have hl : ∀ d, |d| ≤ B'.ε j → B'.param j (d, θ) ∈ F.level := fun d hd =>
        hBl' j (mem_image_of_mem _ ⟨abs_le.1 hd, mem_univ _⟩)
      rw [hread (hl δ hδe), hread (hl _ ((abs_neg δ).le.trans hδe)), hδ]) 3
  obtain ⟨u, hu, hus, huc, hud⟩ := exists_smooth_field_near he hu₀
  have hdeg := degree_eq_sum_slab B o ho hθ hθ1 le_rfl hθslab hus hu.2.1 hn₀ hud hs₁ hs₁p hs₂ hs₂p
    (fun i => hms i)
  refine ⟨-2 * ∑ i, B.o i * (τ * ρ i * B.o i * A i) * m i,
    ⟨e, he, u, hu, θ, ho, huc.trans hu₀c, hus, hθ, hθ1, hdual, ?_⟩, heuler.symm⟩
  rw [hdeg]
  simp only [Pi.neg_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
