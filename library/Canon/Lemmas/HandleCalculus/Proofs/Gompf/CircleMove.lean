/-
Surgeries of a four-manifold over another one on good circles.
-/
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CoreHomotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodExchange
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# Surgeries over a four-manifold on good circles

Let `A` be a closed four-manifold with a map to another one which is an isomorphism of fundamental
groups, and let no turn bound in `A`.  The surgery on finitely many disjoint good circle tubes is a
sum of `A` with copies of `S² × S²`.  If the map is deformed in the tubes to one which near the
cores depends on the direction only, it gives a map of the surgered manifold with the same
properties.

## Main results

* `HandleCalculus.Gompf.IsAdmissible.exists_circleMove`: the surgery on one circle.
* `HandleCalculus.Gompf.IsAdmissible.exists_circleMoves`: the surgery on several circles.
* `HandleCalculus.Gompf.isMoveOver_of_surgery`: it is a change over the part of the target where the
  deformation takes place.
-/

open Set Function Filter Topology Metric
open BordismB (IsSphereProductSum IsStabilisation)
open HandleCalculus.Wall
open FurtherTheorems.StableTheory
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {N Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- **Paths are pushed off a circle** in a connected four-manifold. -/
theorem surjectiveOnPaths_compl_circle [ConnectedSpace Z.carrier] (hT : IsCircleTube Z T) :
    SurjectiveOnPaths (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(circleCore T)ᶜ, Z.carrier)) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hp := hT.isPathConnected_compl_core
  have := isPathConnected_iff_pathConnectedSpace.1 hp
  have hmem : ∀ p, T p ∉ circleCore T ↔ p.1 ≠ 0 := fun p => not_congr hT.mem_core_iff
  have hTc := hT.isOpenEmbedding.continuous
  refine .of_surjective (x := ⟨T (parallelPoint, 1), (hmem _).2 parallelPoint_ne_zero⟩) ?_
  rw [← MonoidHom.range_eq_top]
  refine FundamentalGroup.eq_top_of_isOpen_union (V := range T) hT.isClosed_core.isOpen_compl
    hT.isOpenEmbedding.isOpen_range (eq_univ_of_forall fun z => ?_) hp (isPathConnected_range hTc)
    ?_ ⟨(hmem _).2 parallelPoint_ne_zero, mem_range_self _⟩ _
    (fun q hq => ⟨FundamentalGroup.fromPath (.mk (q.subtypeMk hq)), rfl⟩) fun q hq => ?_
  · by_cases hz : z ∈ range T
    · exact .inr hz
    · exact .inl fun hc => hz (image_subset_range _ _ hc)
  · have hI : (circleCore T)ᶜ ∩ range T = T '' ({0}ᶜ ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨hz, p, rfl⟩
        exact ⟨p, ⟨(hmem p).1 hz, trivial⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hmem p).2 hp.1, mem_range_self p⟩
    rw [hI]
    exact ((isPathConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).prod
      isPathConnected_univ).image hTc
  · choose c hc using hq
    have hcc : Continuous c := hT.isOpenEmbedding.isEmbedding.continuous_iff.2 (by
      rw [show T ∘ c = q from funext hc]
      exact q.continuous)
    have hc0 : c 0 = (parallelPoint, 1) := hT.injective ((hc 0).trans q.source)
    have hc1 : c 1 = (parallelPoint, 1) := hT.injective ((hc 1).trans q.target)
    let q' : Path (T (parallelPoint, 1)) (T (parallelPoint, 1)) :=
      ⟨⟨fun t => T (parallelPoint, (c t).2), by fun_prop⟩, by simp [hc0], by simp [hc1]⟩
    refine ⟨FundamentalGroup.fromPath (.mk (q'.subtypeMk fun t =>
      (hmem _).2 parallelPoint_ne_zero)), congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun p => T ((1 - p.1 : ℝ) • parallelPoint +
        (p.1 : ℝ) • (c p.2).1, (c p.2).2), by fun_prop⟩, fun t => ?_, fun t => ?_⟩,
        fun s t ht => ?_⟩⟩)⟩
    · show T ((1 - ((0 : unitInterval) : ℝ)) • parallelPoint +
        ((0 : unitInterval) : ℝ) • (c t).1, (c t).2) = _
      rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · show T ((1 - ((1 : unitInterval) : ℝ)) • parallelPoint +
        ((1 : unitInterval) : ℝ) • (c t).1, (c t).2) = _
      rw [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact hc t
    · have hct : c t = (parallelPoint, 1) := by
        rcases ht with rfl | rfl
        exacts [hc0, hc1]
      show T ((1 - (s : ℝ)) • parallelPoint + (s : ℝ) • (c t).1, (c t).2) =
        T (parallelPoint, (c t).2)
      rw [hct, ← add_smul, sub_add_cancel, one_smul]

/-- **The surgery over `N` on a good circle.** -/
theorem IsAdmissible.exists_circleMove {A : FourOver N.carrier} (hA : IsAdmissible A)
    {T : CircleModel → A.space.carrier} {hT : IsCircleTube A.space T} (hg : hT.IsGoodNull)
    {H : I × CircleModel → N.carrier} {ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
    (hH : IsCoreHomotopy (A.map ∘ T) H ψ) :
    ∃ (B : FourOver N.carrier) (F : SphereModel → B.space.carrier)
      (h : A.space.carrier → B.space.carrier), IsAdmissible B ∧
      IsSphereProductSum A.space B.space ∧ IsExchange A.space B.space T F h ∧
      (∀ p, p.1 ≠ 0 → B.map (h (T p)) = H (1, p)) ∧
      (∀ s w, ‖w‖ ≤ 1 / 2 → B.map (F (s, w)) = ψ s) ∧
      ∀ z, z ∉ T '' (ball 0 1 ×ˢ univ) → B.map (h z) = A.map z := by
  have := hA.connectedSpace
  obtain ⟨W, F, h, hs, e⟩ := hg.exists_exchange hA.not_turnBounds
  have := hs.connectedSpace
  obtain ⟨g, hgT, hgF, hgh, hm⟩ := exists_carriedMap e A.map hH
  refine ⟨⟨W, g⟩, F, h, ⟨this, ?_, ?_, not_turnBounds_sphereProductSum hs hA.not_turnBounds⟩, hs, e,
    hgT, hgF, hgh⟩
  · exact IsLoopStep.injectiveOnLoops (A := A) (B := ⟨W, g⟩) ⟨T, F, h, e, hm.sameOnLoops⟩
      hA.injectiveOnLoops
  · have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) W.carrier
    have : Nonempty ↥(circleCore T)ᶜ :=
      ⟨⟨T (parallelPoint, 1), fun hc => parallelPoint_ne_zero (hT.mem_core_iff.1 hc)⟩⟩
    let k : C(↥(circleCore T)ᶜ, W.carrier) :=
      ⟨fun z => h z, (continuousOn_exchange e).comp_continuous continuous_subtype_val fun z => z.2⟩
    exact .of_comp ((hA.surjectiveOnPaths.comp (surjectiveOnPaths_compl_circle hT)).of_homotopic
      (hm.homotopic (k := k) fun _ => rfl))

/-- A curve or tube apart from the circle tubes of a surgery is carried off the sphere tubes. -/
theorem disjoint_range_surgery {n : ℕ} {U : Fin n → CircleModel → Z.carrier}
    {G : Fin n → SphereModel → M.carrier} {K : Z.carrier → M.carrier}
    (hK : SimplyConnectedFour.IsSurgerySystem Z M U G K)
    (hT : ∀ i, Disjoint (range (U i)) (range T)) (i : Fin n) :
    Disjoint (range (K ∘ T)) (range (G i)) := disjoint_left.2 <| by
  have hc : ∀ p, T p ∉ SimplyConnectedFour.circleCores U := fun p hp => by
    obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (hT j) ⟨_, hθ⟩ (mem_range_self p)
  rintro _ ⟨p, rfl⟩ ⟨⟨s, w⟩, hq⟩
  by_cases hw : w = 0
  · exact hK.apply_notMem (hc p) (mem_iUnion.2 ⟨i, s, by rw [← hw]; exact hq⟩)
  · obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords (q := (s, w)) hw
    have h1 := hK.injOn (hK.notMem_circleCores i (p := (a, θ)) ha) (hc p)
      ((hK.map_tube i a ha θ).trans (haθ ▸ hq))
    exact disjoint_left.1 (hT i) (mem_range_self _) ⟨p, h1.symm⟩

/-- **The surgery over `N` on good circles.**  Closed curves off the tubes which are contractible
keep their goodness. -/
theorem IsAdmissible.exists_circleMoves {A : FourOver N.carrier} (hA : IsAdmissible A) :
    ∀ {n : ℕ} {U : Fin n → CircleModel → A.space.carrier} {hU : ∀ i, IsCircleTube A.space (U i)}
      (_ : Pairwise fun i j => Disjoint (range (U i)) (range (U j))) (_ : ∀ i, (hU i).IsGoodNull)
      {H : Fin n → I × CircleModel → N.carrier}
      {ψ : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
      (_ : ∀ i, IsCoreHomotopy (A.map ∘ U i) (H i) (ψ i)),
    ∃ (B : FourOver N.carrier) (G : Fin n → SphereModel → B.space.carrier)
      (K : A.space.carrier → B.space.carrier), IsAdmissible B ∧
      IsStabilisation n A.space B.space ∧
      SimplyConnectedFour.IsSurgerySystem A.space B.space U G K ∧
      (∀ i p, p.1 ≠ 0 → B.map (K (U i p)) = H i (1, p)) ∧
      (∀ i s w, ‖w‖ ≤ 1 / 2 → B.map (G i (s, w)) = ψ i s) ∧
      (∀ z, (∀ i, z ∉ U i '' (ball 0 1 ×ˢ univ)) → B.map (K z) = A.map z) ∧
      ∀ {T : CircleModel → A.space.carrier} (hT : IsCircleTube A.space T),
        (∀ i, Disjoint (range (U i)) (range T)) → hT.coreMap.Nullhomotopic →
        ∃ hKT : IsCircleTube B.space (K ∘ T), hKT.IsGoodNull ↔ hT.IsGoodNull
  | 0, U, hU, _, _, H, ψ, _ =>
    ⟨A, fun i => i.elim0, id, hA, BordismB.Equiv.refl _,
      { circleTube := fun i => i.elim0
        sphereTube := fun i => i.elim0
        disjoint_circles := fun i => i.elim0
        disjoint_spheres := fun i => i.elim0
        isLocalDiffeomorphAt := fun x _ =>
          (Diffeomorph.refl (𝓡∂ 4) A.space.carrier ∞).isLocalDiffeomorph x
        preservesAt := fun x _ => A.space.orientation.preservesAt_id x
        injOn := injOn_id _
        image_eq := by simp [SimplyConnectedFour.circleCores, SimplyConnectedFour.sphereCores]
        map_tube := fun i => i.elim0
        map_inEnd := fun _ => rfl
        map_outEnd := fun _ => rfl }, fun i => i.elim0, fun i => i.elim0, fun _ _ => rfl,
      fun hT _ _ => ⟨hT, Iff.rfl⟩⟩
  | n + 1, U, hU, hd, hg, H, ψ, hH => by
    obtain ⟨B', G', K', hB', hst, hK, hU', hG', hK', hgood⟩ := hA.exists_circleMoves
      (U := fun i => U i.succ) (hU := fun i => hU i.succ)
      (fun i j hij => hd fun e => hij (Fin.succ_injective _ e)) (fun i => hg i.succ)
      (H := fun i => H i.succ) (ψ := fun i => ψ i.succ) fun i => hH i.succ
    have hU0 : ∀ i : Fin n, Disjoint (range (U i.succ)) (range (U 0)) := fun i =>
      hd (Fin.succ_ne_zero i)
    obtain ⟨hT, hTg⟩ := hgood (hU 0) hU0 (hg 0).1
    have hAB : B'.map ∘ K' ∘ U 0 = A.map ∘ U 0 := funext fun p => hK' _ fun i hc =>
      disjoint_left.1 (hU0 i) (image_subset_range _ _ hc) (mem_range_self _)
    obtain ⟨B, F, h, hB, hs, e, hhT, hF, hh⟩ := hB'.exists_circleMove (hTg.2 (hg 0)) (H := H 0)
      (ψ := ψ 0) (hAB ▸ hH 0)
    have hTG := disjoint_range_surgery hK hU0
    have hcT := range_coreMap (K' ∘ U 0)
    have hcF : (range fun s => F (s, 0)) = sphereCore F := by
      ext y
      exact ⟨fun ⟨s, hs⟩ => ⟨(s, 0), rfl, hs⟩, fun ⟨⟨s, w⟩, hw, hs⟩ => ⟨s, by
        rw [← hs, show w = 0 from hw]⟩⟩
    have hoff : ∀ {y}, (∀ θ, (K' ∘ U 0) (0, θ) ≠ y) → y ∉ circleCore (K' ∘ U 0) := fun hy hc => by
      obtain ⟨θ, hθ⟩ := hcT.superset hc
      exact hy θ hθ
    obtain ⟨T', hT', hKB⟩ := hK.exists_cons (T := K' ∘ U 0) (F := F) (k := h)
      ⟨hT.1, hT.2, hT.3⟩ ⟨e.sphereTube.1, e.sphereTube.2, e.sphereTube.3⟩
      (fun y hy => ⟨e.isLocalDiffeomorphAt y (hoff hy), e.preservesAt y (hoff hy)⟩)
      (hcT ▸ e.injOn) (by rw [hcT, hcF, e.image_eq]) e.map_tube (fun a => a.elim) (fun b => b.elim)
      hTG
    have hU0c : ∀ p, U 0 p ∉ SimplyConnectedFour.circleCores fun i => U i.succ := fun p hp => by
      obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hp
      exact disjoint_left.1 (hU0 j) ⟨_, hθ⟩ (mem_range_self p)
    obtain rfl : T' = U 0 := funext fun p => hK.injOn (hT' p).1 (hU0c p) (hT' p).2
    rw [show (Fin.cons (U 0) fun i => U i.succ : Fin (n + 1) → _) = U from Fin.cons_self_tail U]
      at hKB
    refine ⟨B, _, _, hB, ⟨_, hst, hs⟩, hKB, Fin.cases hhT fun i p hp =>
      (hh _ fun ⟨q, _, hq⟩ => disjoint_left.1 (hU0 i) (mem_range_self p)
        ⟨q, hK.injOn (hU0c q) (hK.notMem_circleCores i hp) hq⟩).trans (hU' i p hp),
      Fin.cases hF fun i s w hw => (hh _ fun hc => disjoint_left.1 (hTG i)
        (image_subset_range _ _ hc) (mem_range_self _)).trans (hG' i s w hw),
      fun z hz => ?_, fun {S} hS hUS hn => ?_⟩
    · refine (hh _ fun ⟨p, hp, hpz⟩ => hz 0 ⟨p, hp, hK.injOn (hU0c p) (fun hc => ?_) hpz⟩).trans
        (hK' z fun i => hz i.succ)
      obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hc
      exact hz i.succ ⟨_, ⟨mem_ball_self one_pos, trivial⟩, hθ⟩
    · obtain ⟨hKS, hiff⟩ := hgood hS (fun i => hUS i.succ) hn
      have hSc : ∀ p, S p ∉ SimplyConnectedFour.circleCores fun i => U i.succ := fun p hp => by
        obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hp
        exact disjoint_left.1 (hUS j.succ) ⟨_, hθ⟩ (mem_range_self p)
      have hST : ∀ p, (K' ∘ S) p ∉ circleCore (K' ∘ U 0) := fun p ⟨q, _, hq⟩ =>
        disjoint_left.1 (hUS 0) (mem_range_self q)
          ⟨p, (hK.injOn (hU0c q) (hSc p) hq).symm⟩
      have := hB'.connectedSpace
      have := hB.connectedSpace
      refine ⟨hKS.comp (fun p => e.isLocalDiffeomorphAt _ (hST p))
        (fun p => e.preservesAt _ (hST p)) (e.injOn.mono (range_subset_iff.2 hST)),
        (e.isGoodNull_comp_iff (hB'.not_turnBounds ((K' ∘ S) (0, 1)))
          (hB.not_turnBounds (h ((K' ∘ S) (0, 1)))) hKS (fun θ => hST _) _
          (hB'.injectiveOnLoops _ ?_)).trans hiff⟩
      convert hn.comp_right A.map using 1
      exact ContinuousMap.ext fun θ => hK' _ fun i hc => disjoint_left.1 (hUS i.succ)
        (image_subset_range _ _ hc) (mem_range_self _)

/-- **The surgery is a change over the part of `N` where the map is deformed.** -/
theorem isMoveOver_of_surgery {A B : FourOver N.carrier} (hB : IsAdmissible B) {n : ℕ}
    (hs : IsStabilisation n A.space B.space) {U : Fin n → CircleModel → A.space.carrier}
    {G : Fin n → SphereModel → B.space.carrier} {K : A.space.carrier → B.space.carrier}
    (hK : SimplyConnectedFour.IsSurgerySystem A.space B.space U G K) {C : Set N.carrier}
    (hA : ∀ i p, ‖p.1‖ < 1 → A.map (U i p) ∈ C)
    (hU : ∀ i p, p.1 ≠ 0 → ‖p.1‖ < 1 → B.map (K (U i p)) ∈ C) (hG : ∀ i s, B.map (G i (s, 0)) ∈ C)
    (h : ∀ z, (∀ i, z ∉ U i '' (ball 0 1 ×ˢ univ)) → B.map (K z) = A.map z) :
    IsMoveOver C A B := by
  have hoff : ∀ {z}, (∀ i, z ∉ U i '' (ball 0 1 ×ˢ univ)) →
      z ∉ SimplyConnectedFour.circleCores U := fun hz hc => by
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 hc
    exact hz i ⟨_, ⟨mem_ball_self one_pos, trivial⟩, hθ⟩
  have hz : ∀ {z}, A.map z ∉ C → ∀ i, z ∉ U i '' (ball 0 1 ×ˢ univ) := by
    rintro _ hz i ⟨p, hp, rfl⟩
    exact hz (hA i p (mem_ball_zero_iff.1 hp.1))
  refine ⟨⟨n, hs⟩, ⟨K, ⟨fun z hzC => ?_, hK.injOn.mono fun z hzC => hoff (hz hzC), fun y hy => ?_⟩,
    fun z hzC => ⟨hK.isLocalDiffeomorphAt z (hoff (hz hzC)), hK.preservesAt z (hoff (hz hzC)),
      h z (hz hzC)⟩⟩, fun _ => hB⟩
  · rwa [mem_preimage, h z (hz hzC)]
  · obtain ⟨z, hzc, rfl⟩ := hK.image_eq.superset
      (show y ∈ (SimplyConnectedFour.sphereCores G)ᶜ from fun hc => by
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hc
        exact hy (hG i s))
    refine ⟨z, ?_, rfl⟩
    rw [mem_preimage, ← h z fun i hi => ?_]
    · exact hy
    · obtain ⟨p, hp, rfl⟩ := hi
      exact hy (hU i p (fun h0 => hzc (mem_iUnion.2 ⟨i, p.2, congrArg (U i)
        (Prod.ext h0.symm rfl)⟩)) (mem_ball_zero_iff.1 hp.1))

/-- **The surgery on good circles over a simply connected set.** -/
theorem IsAdmissible.exists_isMoveOver_circles {A : FourOver N.carrier} (hA : IsAdmissible A)
    {n : ℕ} {U : Fin n → CircleModel → A.space.carrier} {hU : ∀ i, IsCircleTube A.space (U i)}
    (hd : Pairwise fun i j => Disjoint (range (U i)) (range (U j))) (hg : ∀ i, (hU i).IsGoodNull)
    {V : Set N.carrier} (hV : IsSimplyConnected V) (hUV : ∀ i p, A.map (U i p) ∈ V) :
    ∃ (B : FourOver N.carrier) (G : Fin n → SphereModel → B.space.carrier)
      (K : A.space.carrier → B.space.carrier) (C : Set N.carrier), IsCompact C ∧ C ⊆ V ∧
      IsMoveOver C A B ∧ SimplyConnectedFour.IsSurgerySystem A.space B.space U G K ∧
      (∀ z, (∀ i, z ∉ U i '' (ball 0 1 ×ˢ univ)) → B.map (K z) = A.map z) ∧
      ∀ i q, ‖q.2‖ < 1 → B.map (G i q) ∈ C := by
  have hex : ∀ i, ∃ (H : C(I × CircleModel, N.carrier)) (k : N.carrier),
      IsCoreHomotopy (A.map ∘ U i) H (fun _ => k) ∧ ∀ q, H q ∈ V := fun i =>
    exists_isCoreHomotopy_of_isSimplyConnected hV
      (f := ⟨A.map ∘ U i, A.map.continuous.comp (hU i).isOpenEmbedding.continuous⟩) (hUV i)
  choose H k hH hHV using hex
  obtain ⟨B, G, K, hB, hs, hK, hBU, hBG, hBK, -⟩ := hA.exists_circleMoves hd hg
    (H := fun i => H i) (ψ := fun i _ => k i) hH
  obtain ⟨D, hD, hDm⟩ : ∃ D : Set (I × CircleModel), IsCompact D ∧ ∀ t p, ‖p.1‖ < 1 → (t, p) ∈ D :=
    ⟨(univ : Set I) ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ (univ : Set Circle)),
      isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_univ), fun t p hp =>
        ⟨trivial, mem_closedBall_zero_iff.2 hp.le, trivial⟩⟩
  have hm : ∀ i t p, ‖p.1‖ < 1 → H i (t, p) ∈ ⋃ i, H i '' D := fun i t p hp =>
    mem_iUnion.2 ⟨i, _, hDm t p hp, rfl⟩
  have hG : ∀ i q, ‖q.2‖ < 1 → B.map (G i q) ∈ ⋃ i, H i '' D := fun i q hq => by
    by_cases h0 : q.2 = 0
    · let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2)
      have ha : ‖a‖ = 1 / 2 := by simp [a]
      have h1 := hBG i q.1 q.2 (by rw [h0, norm_zero]; norm_num)
      rw [show B.map (G i q) = k i from h1, ← (hH i).apply_one a 1 (norm_ne_zero_iff.1 (by
        rw [ha]; norm_num)) ha.le]
      exact hm i 1 _ (by rw [ha]; norm_num)
    · obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords h0
      have h1 : ‖a‖ • Manifold.CircleSurgery.circleVector θ = q.2 := congrArg Prod.snd haθ
      rw [← haθ, ← hK.map_tube i a ha θ, hBU i _ ha]
      exact hm i 1 _ (by
        rwa [← h1, norm_smul, norm_norm, Manifold.CircleSurgery.norm_circleVector, mul_one] at hq)
  refine ⟨B, G, K, ⋃ i, H i '' D, isCompact_iUnion fun i => hD.image (H i).continuous,
    iUnion_subset fun i => image_subset_iff.2 fun q _ => hHV i q, isMoveOver_of_surgery hB hs hK
      (fun i p hp => mem_of_eq_of_mem ((hH i).apply_zero p).symm (hm i 0 p hp))
      (fun i p h0 hp => hBU i p h0 ▸ hm i 1 p hp)
      (fun i s => hG i _ (by simp)) hBK, hK, hBK, hG⟩

end HandleCalculus.Gompf
