/-
Some of the components of a tangle.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NarrowTangles
import Canon.Lemmas.FurtherNotions.PointAction.WideIntervals

/-!
# Parts of tangles

Some of the components of a tangle form a tangle again, whose framed points are the strands on them.
At a coloured point this needs a row of fewer strands, if one of the strands is left out.  In the
cylinder over a surface with one coloured point the vector of such a part is zero.

## Main results

* `FurtherTheorems.GraphLikeBasis.isThrough_of_subset`: some components of a tangle form one.
* `FurtherTheorems.GraphLikeBasis.exists_subRow`: some strands of a banded point form one.
* `FurtherTheorems.GraphLikeBasis.toState_throughMap_part_eq_zero`: tangles that leave out a strand at
  a coloured point vanish.
-/

open BordismB hiding cylinder
open Function Manifold Metric Set WRT
open FurtherNotions.PointAction
open FurtherNotions.QuantumAction (cylinder squeeze)
open Skein (Directed.IsRelLink band bandSet arcSet bandSet_eq_iUnion)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A connected part of a set which meets a closed part with a closed complement lies in it. -/
theorem subset_of_isClosed_sdiff {X : Type*} [TopologicalSpace X] {L K C : Set X} (hK : IsClosed K)
    (hK' : IsClosed (L \ K)) (hC : IsPreconnected C) (hCL : C ⊆ L) {x : X} (hx : x ∈ C)
    (hxK : x ∈ K) : C ⊆ K := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC K (L \ K) hK hK' (fun y hy => ?_)
    (by rw [inter_sdiff_self, inter_empty])).resolve_right fun h => (h hx).2 hxK
  exact (em (y ∈ K)).imp id fun h => ⟨hCL hy, h⟩

/-- **Some components of a relative framed link** form one.  Its framed points are those of the
given link which lie on these components. -/
theorem isRelLink_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k k' : ℕ} {ξ : Fin k → ℝ → W}
    {ξ' : Fin k' → ℝ → W} {L K : Set W} (hL : Directed.IsRelLink I N ξ L) (hKL : K ⊆ L)
    (hK : IsClosed K) (hK' : IsClosed (L \ K))
    (h₁ : ∀ i, ξ i 0 ∈ K → ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i' t = ξ i t)
    (h₂ : ∀ i', ∃ i, ξ i 0 ∈ K ∧ ξ' i' 0 = ξ i 0) : Directed.IsRelLink I N ξ' K := by
  obtain ⟨n, m, b, a, ⟨hb, hbN, has, hai, hainj, hab, haN, hends, hfr⟩, rfl⟩ := hL
  have hD : ∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → |t| ≤ 1 → (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun h0 h1 ht => ⟨⟨h0, h1⟩, abs_le.1 ht⟩
  have hRL : ∀ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ bandSet b ∪ arcSet a := by
    rintro j _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact Or.inr ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩
  have hRK : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ K →
      a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ K := fun j q hq hqK =>
    subset_of_isClosed_sdiff hK hK' ((isPreconnected_Icc.prod isPreconnected_Icc).image _
      (has j).continuousOn) (hRL j) (mem_image_of_mem _ hq) hqK
  let eb := (Finite.equivFin {i : Fin n // band b i ⊆ K}).symm
  let ea := (Finite.equivFin {j : Fin m // a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ K}).symm
  refine ⟨_, _, fun i => b (eb i), fun j => a (ea j),
    ⟨hb.reindex (σ := fun i => (eb i : Fin n)) (Subtype.val_injective.comp eb.injective),
      fun i => hbN _, fun j => has _, fun j => hai _, fun j j' q hq q' hq' h => ?_,
      fun i j => hab _ _, fun j => haN _, fun j => ?_, fun i' => ?_⟩, ?_⟩
  · have h' := hainj _ _ q hq q' hq' h
    exact ⟨ea.injective (Subtype.ext h'.1), h'.2⟩
  · obtain ⟨i, i', h⟩ := hends (ea j)
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have e₀ := (ea j).2 (mem_image_of_mem _ (hD le_rfl zero_le_one (t := 0) (by simp)))
    have e₁ := (ea j).2 (mem_image_of_mem _ (hD zero_le_one le_rfl (t := 0) (by simp)))
    rw [(h 0 h0).1, neg_zero] at e₀
    rw [(h 0 h0).2] at e₁
    obtain ⟨l, hl⟩ := h₁ i e₀
    obtain ⟨l', hl'⟩ := h₁ i' e₁
    exact ⟨l, l', fun t ht => ⟨(h t ht).1.trans (hl _ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩).symm,
      (h t ht).2.trans (hl' t ht).symm⟩⟩
  · obtain ⟨i, hiK, hi⟩ := h₂ i'
    obtain ⟨j, hj⟩ := hfr i
    have hjK := hj.elim (fun h => hRK j _ (hD le_rfl zero_le_one (t := 0) (by simp)) (h ▸ hiK))
      fun h => hRK j _ (hD zero_le_one le_rfl (t := 0) (by simp)) (h ▸ hiK)
    refine ⟨ea.symm ⟨j, hjK⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply, hi] using hj
  · ext x
    constructor
    · intro hx
      rcases hKL hx with h | ⟨j, s, t, h0, h1, ht, rfl⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (bandSet_eq_iUnion b ▸ h)
        have hiK := subset_of_isClosed_sdiff hK hK' (hb.isConnected_band i).isPreconnected
          (((subset_iUnion _ i).trans (bandSet_eq_iUnion b).ge).trans subset_union_left) hi hx
        refine Or.inl ?_
        rw [bandSet_eq_iUnion]
        refine mem_iUnion.2 ⟨eb.symm ⟨i, hiK⟩, ?_⟩
        rw [band, eb.apply_symm_apply]
        exact hi
      · have hjK := hRK j _ (hD h0 h1 ht) hx
        refine Or.inr ⟨ea.symm ⟨j, hjK⟩, s, t, h0, h1, ht, ?_⟩
        exact congrArg (fun l : {j : Fin m // _} => a l (s, t)) (ea.apply_symm_apply ⟨j, hjK⟩)
    · rintro (h | ⟨j, s, t, h0, h1, ht, rfl⟩)
      · rw [bandSet_eq_iUnion] at h
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact (eb i).2 hi
      · exact (ea j).2 (mem_image_of_mem _ (hD h0 h1 ht))

variable {S : ExtendedSurface}

/-- **Some of the strands of a banded point** are the strands of another banded point. -/
theorem exists_subRow {P : BandedPoints S} (hP : P.count = 1) (i : Fin P.count)
    {O : Set S.surface.carrier} (hO : IsOpen O) (hPO : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ O)
    (s : Set (Fin P.strandCount)) :
    ∃ Q : BandedPoints S, Q.count = 1 ∧ (∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, Q.interval j t ∈ O) ∧
      (∀ j, ∀ k ∉ s, Q.colour j < P.colour i) ∧
      (∀ k ∈ s, ∃ l, ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t) ∧
      ∀ l, ∃ k ∈ s, ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t := by
  classical
  have hall : ∀ k, k = i := fun k => Fin.ext (by omega)
  obtain ⟨E, hEl, hEi, -, -, hE⟩ := exists_intervalCharts P
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hL : ∀ t : ℝ, L t = !₂[t, 0] := fun t => by
    ext k
    fin_cases k <;> simp [L]
  have hG : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i ∘ L) := fun z =>
    (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hEl i _)
  have hGt : ∀ t ∈ Icc (-1 : ℝ) 1, (E i ∘ L) t = P.interval i t := fun t ht => by
    rw [comp_apply, hL, hE i t ht]
  have hin : ∀ t ∈ Icc (-1 : ℝ) 1, (t : ℂ) ∈ E i ∘ L ⁻¹' O := fun t ht => by
    rw [mem_preimage, hGt t ht]
    exact hPO t ht
  let s' : Finset (Fin (P.colour i)) := Finset.univ.filter fun k => finSigmaFinEquiv ⟨i, k⟩ ∈ s
  have hs' : ∀ k, k ∈ s' ↔ finSigmaFinEquiv ⟨i, k⟩ ∈ s := fun k =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))
  let r := s'.orderEmbOfFin rfl
  obtain ⟨Φ, hΦ, hΦt⟩ := FurtherNotions.FlatCrossing.exists_move_segments (D := E i ∘ L ⁻¹' O)
    (hO.preimage hG.contMDiff.continuous) (p := 0 - 1) (q := 0 + 1) (N := s'.card)
    (x := fun k => 0 + 1 * Skein.cableCentre s'.card k) (w := fun _ => 1 / (2 * s'.card))
    (x' := fun k => 0 + 1 * Skein.cableCentre (P.colour i) (r k))
    (w' := fun _ => 1 / (2 * P.colour i)) (fun t ht => hin t (by simpa using ht))
    (fun k => by have := k.pos; positivity) (fun k => by have := (r k).pos; positivity)
    (fun k l h => FurtherNotions.FlatCrossing.cablePlace_add_lt one_pos h)
    (fun k l h => FurtherNotions.FlatCrossing.cablePlace_add_lt one_pos (r.strictMono h))
    (fun k => FurtherNotions.FlatCrossing.cablePlace_mem one_pos k)
    (fun k => FurtherNotions.FlatCrossing.cablePlace_mem one_pos _)
  have hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ((E i ∘ L) ∘ Φ 1) := fun z =>
    (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => (hΦ.contDiff 1).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact hΦ.bijective_fderiv 1 z)).comp _ _ (hG _)
  let Q : BandedPoints S := segmentPoints (n := 1) (E := fun _ => (E i ∘ L) ∘ Φ 1) (fun _ => hF)
    (fun _ => ((hEi i).comp L.injective).comp (hΦ.bijective 1).1)
    (fun a b h => (h (Subsingleton.elim a b)).elim) (0 : ℂ) (v := 1) one_ne_zero fun _ => s'.card
  have hQ : ∀ j t, Q.interval j t = E i (L (Φ 1 t)) := fun j t => by
    show E i (L (Φ 1 (0 + t • 1))) = _
    simp
  have hQr : ∀ j (k : Fin s'.card), ∀ t ∈ Icc (-1 : ℝ) 1,
      Q.interval j (Skein.cableStrand s'.card k t) =
        P.cable (finSigmaFinEquiv ⟨i, r k⟩) t := fun j k t ht => by
    have h1 : P.cable (finSigmaFinEquiv ⟨i, r k⟩) t =
        P.interval i (Skein.cableStrand (P.colour i) (r k) t) := by
      unfold BandedPoints.cable
      rw [Equiv.symm_apply_apply]
    rw [h1, hQ, ← hGt _ (Skein.cableStrand_mem_Icc _ ht)]
    refine congrArg (E i ∘ L) (Eq.trans ?_ ((hΦt k t ht).trans ?_))
    · congr 2
      rw [Skein.cableStrand]
      ring
    · congr 1
      rw [Skein.cableStrand]
      ring
  refine ⟨Q, rfl, fun j t ht => ?_, fun j k hk => ?_, fun k hk => ?_, fun l => ?_⟩
  · rw [hQ]
    exact hΦ.mapsTo 1 (hin t ht)
  · obtain ⟨⟨i', k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    obtain rfl := hall i'
    exact (Finset.card_lt_univ_of_notMem fun h => hk ((hs' k).1 h)).trans_eq (Fintype.card_fin _)
  · obtain ⟨⟨i', k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    obtain rfl := hall i'
    obtain ⟨k, rfl⟩ := (Finset.range_orderEmbOfFin s' rfl).ge ((hs' k).2 hk)
    obtain ⟨l, hl⟩ := exists_cable_eq Q (0 : Fin 1) k
    exact ⟨l, fun t ht => (hl t).trans (hQr (0 : Fin 1) k t ht)⟩
  · exact ⟨finSigmaFinEquiv ⟨i, r (finSigmaFinEquiv.symm l).2⟩, (hs' _).1
      ((Finset.range_orderEmbOfFin s' rfl).le (mem_range_self _)), fun t ht => hQr _ _ t ht⟩

/-- Near the boundary some components of a tangle are the product of the strands on them. -/
theorem collar_mem_iff_of_subset {P Q : BandedPoints S} {X : Type*} [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} (hc : Continuous c) {V K : Set X}
    (hKV : K ⊆ V) (hK : IsClosed K) (hK' : IsClosed (V \ K)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ q, halfLineCoord q.1 < ε → (c q ∈ V ↔ q.2 ∈ P.cableSet))
    (h₁ : ∀ k, c (halfLineMk 0, P.cable k 0) ∈ K →
      ∃ l, ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t)
    (h₂ : ∀ l, ∃ k, c (halfLineMk 0, P.cable k 0) ∈ K ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t)
    (q : EuclideanHalfSpace 1 × S.surface.carrier) (hq : halfLineCoord q.1 < ε) :
    c q ∈ K ↔ q.2 ∈ Q.cableSet := by
  have key : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Ico 0 ε, (c (halfLineMk x, P.cable k t) ∈ K ↔
      c (halfLineMk 0, P.cable k 0) ∈ K) := by
    intro k t ht x hx
    have hC : IsPreconnected ((fun y : ℝ × ℝ => c (halfLineMk y.1, P.cable k y.2)) ''
        (Ico 0 ε ×ˢ Icc (-1) 1)) := (isPreconnected_Ico.prod isPreconnected_Icc).image _
      (hc.comp_continuousOn ((continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
        ((P.contMDiffOn_cable k).continuousOn.comp continuous_snd.continuousOn fun y hy => hy.2)))
    have hCV : (fun y : ℝ × ℝ => c (halfLineMk y.1, P.cable k y.2)) ''
        (Ico 0 ε ×ˢ Icc (-1) 1) ⊆ V := by
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact (h _ (by rw [halfLineCoord_mk_of_nonneg hx.1]; exact hx.2)).2 ⟨k, t, ht, rfl⟩
    have m₁ := mem_image_of_mem (fun y : ℝ × ℝ => c (halfLineMk y.1, P.cable k y.2))
      (show (x, t) ∈ Ico 0 ε ×ˢ Icc (-1 : ℝ) 1 from ⟨hx, ht⟩)
    have m₂ := mem_image_of_mem (fun y : ℝ × ℝ => c (halfLineMk y.1, P.cable k y.2))
      (show ((0 : ℝ), (0 : ℝ)) ∈ Ico 0 ε ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨le_rfl, hε⟩, by norm_num⟩)
    exact ⟨fun h => subset_of_isClosed_sdiff hK hK' hC hCV m₁ h m₂,
      fun h => subset_of_isClosed_sdiff hK hK' hC hCV m₂ h m₁⟩
  obtain ⟨x, y⟩ := q
  have hx : halfLineMk (halfLineCoord x) = x := halfLineMk_coord x
  have hx0 : halfLineCoord x ∈ Ico 0 ε := ⟨halfLineCoord_nonneg x, hq⟩
  constructor
  · intro hK₁
    obtain ⟨k, t, ht, rfl⟩ := (h _ hq).1 (hKV hK₁)
    obtain ⟨l, hl⟩ := h₁ k ((key k t ht _ hx0).1 (hx.symm ▸ hK₁))
    exact ⟨l, t, ht, hl t ht⟩
  · rintro ⟨l, t, ht, rfl⟩
    obtain ⟨k, hk, hl⟩ := h₂ l
    rw [hl t ht, ← hx]
    exact (key k t ht _ hx0).2 hk

/-- **Some components of a tangle that runs through** form one, between the strands on them. -/
theorem isThrough_of_subset {R : ExtendedSurface} {P Q : BandedPoints R} {P' Q' : BandedPoints S}
    {W : BordismB R.surface S.surface} {V K : Set W.carrier} (hV : IsThrough P P' W V) (hKV : K ⊆ V)
    (hK : IsClosed K) (hK' : IsClosed (V \ K))
    (h₁ : ∀ k, W.inCollar (halfLineMk 0, P.cable k 0) ∈ K →
      ∃ l, ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t)
    (h₂ : ∀ l, ∃ k, W.inCollar (halfLineMk 0, P.cable k 0) ∈ K ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Q.cable l t = P.cable k t)
    (h₁' : ∀ k, W.outCollar (halfLineMk 0, P'.cable k 0) ∈ K →
      ∃ l, ∀ t ∈ Icc (-1 : ℝ) 1, Q'.cable l t = P'.cable k t)
    (h₂' : ∀ l, ∃ k, W.outCollar (halfLineMk 0, P'.cable k 0) ∈ K ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, Q'.cable l t = P'.cable k t) : IsThrough Q Q' W K := by
  obtain ⟨ε, hε, hi⟩ := hV.exists_inCollar
  obtain ⟨δ, hδ, ho⟩ := hV.exists_outCollar
  refine ⟨isRelLink_of_subset hV.isRelLink hKV hK hK' (fun i => ?_) (fun i => ?_),
    ⟨ε, hε, fun q hq => collar_mem_iff_of_subset W.isLocalDiffeomorph_inCollar.contMDiff.continuous
      hKV hK hK' hε hi h₁ h₂ q hq⟩,
    δ, hδ, fun q hq => collar_mem_iff_of_subset W.isLocalDiffeomorph_outCollar.contMDiff.continuous
      hKV hK hK' hδ ho h₁' h₂' q hq⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      intro h
      obtain ⟨l, hl⟩ := h₁' k h
      exact ⟨Fin.castAdd _ l, fun t ht => by rw [Fin.append_left, hl t ht]⟩
    · rw [Fin.append_right, neg_zero]
      intro h
      obtain ⟨l, hl⟩ := h₁ k h
      exact ⟨Fin.natAdd _ l, fun t ht => by
        rw [Fin.append_right, hl _ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩]⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · obtain ⟨k, hk, hl⟩ := h₂' l
      exact ⟨Fin.castAdd _ k, by rwa [Fin.append_left], by
        rw [Fin.append_left, Fin.append_left, hl 0 (by norm_num)]⟩
    · obtain ⟨k, hk, hl⟩ := h₂ l
      exact ⟨Fin.natAdd _ k, by rwa [Fin.append_right, neg_zero], by
        rw [Fin.append_right, Fin.append_right, neg_zero, hl 0 (by norm_num)]⟩

/-- **The number of framed points** of a relative framed link is even. -/
theorem even_of_isRelLink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    {L : Set W} (hL : Directed.IsRelLink I N ξ L) (hξ : Injective fun i => ξ i 0) : Even k := by
  obtain ⟨n, m, b, a, ⟨-, -, -, -, ha, -, -, hends, hfr⟩, -⟩ := hL
  choose i₀ i₁ h using fun j => (hends j).imp fun i => Exists.imp fun i' h => h 0 (by norm_num)
  let f : Fin m × Bool → Fin k := fun z => cond z.2 (i₁ z.1) (i₀ z.1)
  have hf : ∀ z, a z.1 (cond z.2 1 0, 0) = ξ (f z) 0 := by
    rintro ⟨j, _ | _⟩
    · exact (h j).1.trans (by rw [neg_zero]; rfl)
    · exact (h j).2
  have hmem : ∀ z : Bool, ((cond z 1 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro (_ | _) <;> norm_num
  have hbij : Bijective f := by
    constructor
    · rintro ⟨j, z⟩ ⟨j', z'⟩ hz
      obtain ⟨h1, h2⟩ := ha _ _ _ (hmem z) _ (hmem z') ((hf ⟨j, z⟩).trans (hz ▸ (hf ⟨j', z'⟩).symm))
      have h3 : (cond z 1 0 : ℝ) = cond z' 1 0 := congrArg Prod.fst h2
      refine Prod.ext h1 ?_
      rcases z with _ | _ <;> rcases z' with _ | _
      exacts [rfl, absurd h3 zero_ne_one, absurd h3 one_ne_zero, rfl]
    · intro i
      obtain ⟨j, hj | hj⟩ := hfr i
      · exact ⟨⟨j, false⟩, hξ ((hf ⟨j, false⟩).symm.trans hj)⟩
      · exact ⟨⟨j, true⟩, hξ ((hf ⟨j, true⟩).symm.trans hj)⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  exact ⟨m, by omega⟩

/-- **Tangles without some strands at a coloured point vanish.**  The cylinder over a surface with
one coloured point is cut into two bordisms `D` and `C`.  A tangle is continued by a tangle `W` of
`D`, some components of the union are left out, and a tangle `U` of `C` follows, which ends at the
coloured point.  Both parts stay off the boundary of a disc with the coloured point.  If a strand at
the point is left out, the vector of the result is zero. -/
theorem toState_throughMap_part_eq_zero {p : ℕ} {A : ℂˣ} [ConnectedSpace S.surface.carrier]
    (hp : 3 ≤ p) (hodd : Odd p) (hA : orderOf A = 2 * p) (hA' : IsPrimitiveRoot (A : ℂ) (2 * p))
    {P : BandedPoints S} (hP : P.count = 1) {i : Fin P.count} (hi : Even (P.colour i))
    (hip : P.colour i + 2 ≤ p) {d : ℂ → S.surface.carrier}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdP : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ d '' ball 0 1) {T : ExtendedSurface}
    {R : BandedPoints T} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
    {i₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hDC : D.IsGluing C (cylinder S) i₁ i₂) {W : Set D.toBordismB.carrier}
    (hW : IsThrough P R D.toBordismB W)
    (hWd : ∀ w ∈ W, (cylinderDiffeomorph S.surface (i₁ w)).2 ∉ d '' sphere 0 1)
    {U : Set C.toBordismB.carrier} (hU : IsThrough R P C.toBordismB U)
    (hUd : ∀ u ∈ U, (cylinderDiffeomorph S.surface (i₂ u)).2 ∉ d '' sphere 0 1)
    {F : PointFilling P} {X : ExtendedBordismB F.1.1 T}
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : D.toBordismB.carrier → X.toBordismB.carrier} (hj : F.2.1.IsGluing D X j₁ j₂)
    {K : Set X.toBordismB.carrier} (hKT : R.IsTangle X.toBordismB.outCollar K)
    (hKL : K ⊆ j₁ '' F.2.2.1 ∪ j₂ '' W) (hK' : IsClosed ((j₁ '' F.2.2.1 ∪ j₂ '' W) \ K))
    {k : Fin P.strandCount} (hk : j₂ (D.toBordismB.inCollar (halfLineMk 0, P.cable k 0)) ∉ K) :
    toState p A P (throughMap hp hA' hU (rawMk p A (⟨F.1, X, K, hKT⟩ : PointFilling R))) = 0 := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hK : IsClosed K := hKT.isRelLink.isCompact_of_isRelLink.isClosed
  have hseam : ∀ y, j₁ (F.2.1.toBordismB.outCollar (halfLineMk 0, y)) ∈ K ↔
      j₂ (D.toBordismB.inCollar (halfLineMk 0, y)) ∈ K := fun y => by
    rw [(hj.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
  obtain ⟨Q, hQ, hQO, hQc, hQ₁, hQ₂⟩ := exists_subRow hP i (hd.isOpenMap _ isOpen_ball) hdP
    {k | j₂ (D.toBordismB.inCollar (halfLineMk 0, P.cable k 0)) ∈ K}
  have := F.1.2
  have hF := (isThrough_iff_outCollar (BandedPoints.empty _)).2 F.2.2.2
  have hFc : IsClosed F.2.2.1 := hF.isRelLink.isCompact_of_isRelLink.isClosed
  have hWc : IsClosed W := hW.isRelLink.isCompact_of_isRelLink.isClosed
  have hc₁ := hj.1.contMDiff_left.continuous
  have hc₂ := hj.1.contMDiff_right.continuous
  have hmem : ∀ {B : Set X.toBordismB.carrier} {Y : Type} (f : Y → X.toBordismB.carrier)
      (V : Set Y), f '' V ⊆ B → V \ (V ∩ f ⁻¹' K) = V ∩ f ⁻¹' (B \ K) := fun f V h => by
    ext x
    exact ⟨fun hx => ⟨hx.1, h ⟨x, hx.1, rfl⟩, fun hK => hx.2 ⟨hx.1, hK⟩⟩,
      fun hx => ⟨hx.1, fun hK => hx.2.2 hK.2⟩⟩
  obtain ⟨ε, hε, hFo⟩ := hF.exists_outCollar
  obtain ⟨δ, hδ, hWi⟩ := hW.exists_inCollar
  obtain ⟨δ', hδ', hWo⟩ := hW.exists_outCollar
  obtain ⟨ε', hε', hKo⟩ := hKT.2
  have hcab : ∀ {T : ExtendedSurface} (B : BandedPoints T) k, B.cable k 0 ∈ B.cableSet :=
    fun B k => ⟨k, 0, by norm_num, rfl⟩
  have hK₁ : IsThrough (BandedPoints.empty _) Q F.2.1.toBordismB (F.2.2.1 ∩ j₁ ⁻¹' K) := by
    refine isThrough_of_subset hF inter_subset_left (hFc.inter (hK.preimage hc₁)) ?_
      (fun k => (Fin.cast (strandCount_eq_zero _) k).elim0)
      (fun l => (Fin.cast (strandCount_eq_zero _) l).elim0) (fun k hk => hQ₁ k ?_) fun l => ?_
    · rw [hmem j₁ _ subset_union_left]
      exact hFc.inter (hK'.preimage hc₁)
    · exact (hseam _).1 hk.2
    · obtain ⟨k, hk, hl⟩ := hQ₂ l
      exact ⟨k, ⟨(hFo _ (h0.trans_lt hε)).2 (hcab P k), (hseam _).2 hk⟩, hl⟩
  have hK₂ : IsThrough Q R D.toBordismB (W ∩ j₂ ⁻¹' K) := by
    refine isThrough_of_subset hW inter_subset_left (hWc.inter (hK.preimage hc₂)) ?_
      (fun k hk => hQ₁ k hk.2) (fun l => ?_) (fun k _ => ⟨k, fun _ _ => rfl⟩) fun l =>
        ⟨l, ⟨(hWo _ (h0.trans_lt hδ')).2 (hcab R l), ?_⟩, fun _ _ => rfl⟩
    · rw [hmem j₂ _ subset_union_right]
      exact hWc.inter (hK'.preimage hc₂)
    · obtain ⟨k, hk, hl⟩ := hQ₂ l
      exact ⟨k, ⟨(hWi _ (h0.trans_lt hδ)).2 (hcab P k), hk⟩, hl⟩
    · rw [mem_preimage, hj.1.outCollar_zero]
      exact (hKo _ (h0.trans_lt hε')).2 (hcab R l)
  let G : PointFilling Q := ⟨F.1, F.2.1, _, (isThrough_iff_outCollar (BandedPoints.empty _)).1 hK₁⟩
  have hset : K = j₁ '' (F.2.2.1 ∩ j₁ ⁻¹' K) ∪ j₂ '' (W ∩ j₂ ⁻¹' K) := by
    rw [image_inter_preimage, image_inter_preimage, ← union_inter_distrib_right]
    exact (inter_eq_right.2 hKL).symm
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hQ0 : 0 < Q.count := by omega
  have hall : ∀ l : Fin Q.count, l = ⟨0, hQ0⟩ := fun l => Fin.ext (by omega)
  have hev : Even (Q.colour ⟨0, hQ0⟩) := by
    rw [← Fintype.sum_eq_single (f := Q.colour) _ fun l hl => (hl (hall l)).elim]
    exact even_of_isRelLink G.2.2.2.isRelLink fun l l' h => (BandedPoints.cable_eq_cable h00 h00
      (congrArg Prod.snd (F.2.1.toBordismB.injective_outCollar h))).1
  have key := toState_comp_throughMap_eq_zero hp hodd hA hA' hQ hi hip hev (hQc _ k hk) hd hdi hdP
    (fun l hl => (hl (Fin.ext (by omega))).elim) (hQO _) (hK₂.union hDC.1 hU) (by
      rintro _ (⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩)
      exacts [hWd w hw.1, hUd u hu])
  rw [throughMap_comp hp hA' hDC hK₂ hU _ rfl] at key
  exact (congrArg (fun x => toState p A P (throughMap hp hA' hU x))
    (throughMap_rawMk hp hA' hK₂ (F := G) hKT hj hset).symm).trans
      (LinearMap.congr_fun key (rawMk p A G))

end FurtherTheorems.GraphLikeBasis
