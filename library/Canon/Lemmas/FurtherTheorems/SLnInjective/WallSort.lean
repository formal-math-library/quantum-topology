/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgePoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeTransverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.HighestRows
import Canon.Lemmas.FurtherTheorems.SLnInjective.PortEnds
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowExchange
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowPosition

/-!
# Sorted directions at the boundary edges

Two ends of a web which follow each other on a wall can be exchanged, up to a unit, if the lower one
has the highest state.  So a web with the highest states is, up to a unit, one whose ends on every
wall are sorted by their directions.  The web does not change over the interior edges.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.exchange`, `IsRow.exchange`: the exchange of two ends.
* `FurtherTheorems.SLnInjective.exists_sortedEnds`: sorted directions.
* `FurtherTheorems.SLnInjective.exists_sortedPorts`: sorted directions in every standard position.
-/

open scoped Manifold ContDiff Topology
open Set Skein Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A : Set S} {W W' : FramedWeb I S n}

/-- Webs which agree over a set have the same points there. -/
theorem mem_carrier_iff_of_agreeOutside (h : FramedWeb.AgreeOutside (Prod.fst ⁻¹' Aᶜ) W W')
    {p : S × ℝ} (hp : p.1 ∈ A) : p ∈ W'.carrier ↔ p ∈ W.carrier := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (h.1.superset ⟨hx, not_not_intro hp⟩).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (h.1.subset ⟨hx, not_not_intro hp⟩).1, rfl⟩

/-- Transversality to a wall depends on the web over the wall only. -/
theorem isTransverse_of_agreeOutside (hb : Disjoint A (I.boundary S)) (hW : W.IsTransverse A)
    (h : FramedWeb.AgreeOutside (Prod.fst ⁻¹' Aᶜ) W W') : W'.IsTransverse A := by
  obtain ⟨nC, nE, c, e, s, hp, hWf, hWv, -, hT⟩ := hW
  refine isTransverse_of_frames hb (fun p hpv hpA => ?_) (fun x hx hxA => ?_)
    fun p hp q hq hpA hqA hcc h2 => ?_
  · obtain ⟨-, y, rfl⟩ := hWv.subset (h.2.1.superset ⟨hpv, not_not_intro hpA⟩).1
    exact hT.end_notMem y hpA
  · exact hT.exists_of_mem_frames hp (hWf.subset (h.1.superset ⟨hx, not_not_intro hxA⟩).1) hxA
  · rw [mem_carrier_iff_of_agreeOutside h hpA, FramedWeb.carrier, hWf] at hp
    rw [mem_carrier_iff_of_agreeOutside h hqA, FramedWeb.carrier, hWf] at hq
    exact hT.heights p hp q hq hpA hqA hcc h2

end Transverse

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {ι F E : Type*} {W W' : FramedWeb (𝓡∂ 2) S n}
  {p p' : ι → S × ℝ} {d d' : ι → Bool}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Ends in the order of some numbers may be listed by another type. -/
theorem IsOrdered.comp {ι' : Type*} {w : ι → Set S} {r : ι → ℝ} (h : IsOrdered p w r)
    (σ : ι' → ι) : IsOrdered (p ∘ σ) (w ∘ σ) (r ∘ σ) :=
  ⟨fun k => h.1 (σ k), fun k l => h.2 (σ k) (σ l)⟩

/-- The ends of a web with given states at them. -/
theorem HasEnds.hasEnds_restate (h : HasEnds W p d) (s : ι → Fin n) :
    HasEnds (h.restate s) p d := by
  obtain ⟨nC, nE, c, e, s₀, x, hp, hf, hv, -, hx, hr, he⟩ := id h
  obtain ⟨t, ht⟩ := exists_states hx s₀ s
  exact ⟨nC, nE, c, e, t, x, hp, hf, hv,
    funext fun k => setOf_state_eq_webStates hr (fun i => (he i).1) ht k, hx, hr, he⟩

section Triangulation

variable {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}

/-- The number of points on the sides of the faces does not change when a web is changed away from
the interior edges and the numbers of ends on the boundary edges stay. -/
theorem sidePoints_eq_of_hasEnds [Fintype F] (h : HasEnds W p d) (h' : HasEnds W' p' d')
    (hw : ∀ i, connectedComponentIn ((𝓡∂ 2).boundary S) (p' i).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
    (hW : FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W') :
    sidePoints lam W' = sidePoints lam W := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hb : lam.IsBoundaryEdge (lam.side f k)
  · have key : ∀ {V : FramedWeb (𝓡∂ 2) S n} {q : ι → S × ℝ} {b : ι → Bool}, HasEnds V q b →
        {z ∈ V.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard = {i | connectedComponentIn
          ((𝓡∂ 2).boundary S) (q i).1 = lam.edgeSet (lam.side f k)}.ncard := fun {V q b} hV => by
      rw [← ncard_image_of_injective _ hV.injective]
      congr 1
      ext z
      constructor
      · rintro ⟨hz, hze⟩
        obtain ⟨i, rfl⟩ := hV.exists_eq hz (IdealTriangulation.edgeSet_subset_boundary hb hze)
        exact ⟨i, IdealTriangulation.connectedComponentIn_boundary_eq hb hze, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hV.mem_carrier i, hi ▸ mem_connectedComponentIn (hV.fst_mem_boundary i)⟩
    simp only [key h, key h', hw]
  · congr 1
    ext z
    exact and_congr_left fun hz =>
      mem_carrier_iff_of_agreeOutside hW (mem_iUnion.2 ⟨⟨_, hb⟩, hz⟩)

/-- **Exchange of neighbouring ends.**  If the lower of two ends which follow each other on a wall
has the highest state, the ends may be exchanged, up to a unit, and the web does not change over
the interior edges. -/
theorem HasEnds.exchange [T2Space S] [DecidableEq ι] {κ : F → EuclideanSpace ℝ (Fin 2) → S}
    (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ} (h : HasEnds W p d)
    {i j : ι} (hij : connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (p j).1) (hlt : (p i).2 < (p j).2)
    (hc : ∀ k, connectedComponentIn ((𝓡∂ 2).boundary S) (p k).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 → (p k).2 ≤ (p i).2 ∨ (p j).2 ≤ (p k).2) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (p' : ι → S × ℝ) (h' : HasEnds W' p' d),
      FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) W W' ∧
      (∀ w r, IsOrdered p w r → IsOrdered p' w (r ∘ Equiv.swap i j)) ∧
      ∀ s : ι → Fin n, (s i : ℕ) + 1 = n → ∃ u : Rˣ,
        StatedSLnSkein.mk o R v (h.restate s) = u • StatedSLnSkein.mk o R v (h'.restate s) := by
  have hne : i ≠ j := fun h => hlt.ne (congrArg (fun i => (p i).2) h)
  let σ : Fin 2 ⊕ {k // k ≠ i ∧ k ≠ j} ≃ ι := Equiv.ofBijective (Sum.elim ![i, j] Subtype.val) (by
    constructor
    · refine Function.Injective.sumElim ?_ Subtype.val_injective ?_
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro a b hab
        fin_cases a
        exacts [b.2.1 hab.symm, b.2.2 hab.symm]
    · intro k
      by_cases hi : k = i
      · exact ⟨.inl 0, hi.symm⟩
      by_cases hj : k = j
      · exact ⟨.inl 1, hj.symm⟩
      exact ⟨.inr ⟨k, hi, hj⟩, rfl⟩)
  obtain ⟨W₁, p₁, h₁, ψ, φ, hl, hψ, ha₁, ho₁, hi₁⟩ :=
    (h.comp σ).exists_hasLegs hk hn two_pos
      (C := connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
      (fun a => by fin_cases a; exacts [rfl, hij.symm])
      (fun a b hab => by
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
        exact hlt)
      (fun b hb => by
        refine (hc b hb).imp (fun h1 => ?_) fun h1 => ?_
        · have h2 := lt_of_le_of_ne h1 (h.snd_ne b.2.1 hb)
          exact fun a => by fin_cases a; exacts [h2, h2.trans hlt]
        · have h2 := lt_of_le_of_ne h1 (h.snd_ne b.2.2 (hb.trans hij)).symm
          exact fun a => by fin_cases a; exacts [hlt.trans h2, h2])
  obtain ⟨W₂, p₂, h₂, hv₂, hf₂, ho₂, hs₂⟩ := HasLegs.exchange (R := R) hn v h₁ hl
  have h₃ : HasEnds W₂ (p₂ ∘ σ.symm) d := by
    simpa only [Function.comp_assoc, σ.self_comp_symm, Function.comp_id] using h₂.comp σ.symm
  refine ⟨W₂, p₂ ∘ σ.symm, h₃, agreeOutside_trans ha₁ (agreeOutside_of_sdiff_eq
    lam.disjoint_interiorEdgeSet_boundary (B := Prod.fst ⁻¹' range ψ) ?_ hf₂.symm (by rw [hv₂])),
    fun w r hw => ?_, fun s hs => ?_⟩
  · rintro q ⟨x, hx⟩
    exact hx ▸ hψ x
  · have h5 := (ho₂ _ _ (ho₁ _ _ (hw.comp σ))).comp σ.symm
    rw [Function.comp_assoc w, σ.self_comp_symm, Function.comp_id] at h5
    have h6 := DFunLike.congr_fun (Equiv.symm_trans_swap_trans (.inl 0) (.inl 1) σ)
    convert h5 using 1
    exact funext fun k => congrArg r (h6 k).symm
  · obtain ⟨u, hu⟩ := hs₂ (s ∘ σ) hs
    refine ⟨u, ?_⟩
    rw [← h.restate_comp σ, StatedSLnSkein.mk_eq_of_isotopic (o := o) (R := R) (v := v) (hi₁ _), hu,
      ← h₂.restate_comp σ.symm, Function.comp_assoc s, σ.self_comp_symm, Function.comp_id]
    rfl

/-- **Exchange of neighbouring ends of a row.** -/
theorem IsRow.exchange [T2Space S] [DecidableEq ι] {κ : F → EuclideanSpace ℝ (Fin 2) → S}
    (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ} {w : ι → Set S}
    {r : ι → ℝ} {G : (ι → Fin n) → StatedSLnSkein n o R v} (h : IsRow o v d w r G) {i j : ι}
    (hij : w i = w j) (hr : r i < r j) (hc : ∀ k, w k = w i → r k ≤ r i ∨ r j ≤ r k) :
    ∃ G', IsRow o v d w (r ∘ Equiv.swap i j) G' ∧
      ∀ s, (s i : ℕ) + 1 = n → ∃ u : Rˣ, G s = u • G' s := by
  obtain ⟨W, p, hW, ho, hG⟩ := h
  obtain ⟨W', p', h', -, ho', hs⟩ := hW.exchange hk hn (R := R) (v := v) (i := i) (j := j)
    ((ho.1 i).trans (hij.trans (ho.1 j).symm)) ((ho.2 i j hij).2 hr) fun k hk => by
      rw [ho.1, ho.1] at hk
      exact (hc k hk).imp (fun h1 => not_lt.1 fun h2 => h1.not_gt ((ho.2 i k hk.symm).1 h2))
        fun h1 => not_lt.1 fun h2 => h1.not_gt ((ho.2 k j (hk.trans hij)).1 h2)
  exact ⟨_, ⟨W', p', h', ho' w r ho, fun s => rfl⟩, fun s hsi => (hs s hsi).imp fun u hu =>
    (hG s).trans hu⟩

/-- **Sorted directions.**  Up to a unit, a web with the highest states is one whose ends on every
wall come in the order of their directions, the direction `s C` first on the wall `C`. -/
theorem exists_sortedEnds [T2Space S] [Fintype F] {κ : F → EuclideanSpace ℝ (Fin 2) → S}
    (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ}
    (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) (s : Set S → Bool) :
    ∃ (u : Rˣ) (W' : FramedWeb (𝓡∂ 2) S n), StatedSLnSkein.mk o R v W =
        u • StatedSLnSkein.mk o R v W' ∧ W'.IsTransverse lam.interiorEdgeSet ∧
      HasHighestStates W' ∧ sidePoints lam W' = sidePoints lam W ∧
      ∃ (m : ℕ) (p : Fin m → S × ℝ) (d : Fin m → Bool), HasEnds W' p d ∧
        ∀ i j, connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1 =
          connectedComponentIn ((𝓡∂ 2).boundary S) (p j).1 → (p i).2 < (p j).2 → d i ≠ d j →
            d i = s (connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1) := by
  obtain ⟨m, p, d, h⟩ := exists_hasEnds W
  let w : Fin m → Set S := fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1
  let inv : (Fin m → ℝ) → Set (Fin m × Fin m) := fun r =>
    {x | w x.1 = w x.2 ∧ r x.1 < r x.2 ∧ d x.1 ≠ s (w x.1) ∧ d x.2 = s (w x.1)}
  have key : ∀ N (V : FramedWeb (𝓡∂ 2) S n) (q : Fin m → S × ℝ) (hq : HasEnds V q d)
      (r : Fin m → ℝ), IsOrdered q w r → (inv r).ncard = N → HasHighestStates V →
      ∃ (u : Rˣ) (W' : FramedWeb (𝓡∂ 2) S n) (p' : Fin m → S × ℝ) (r' : Fin m → ℝ),
        StatedSLnSkein.mk o R v V = u • StatedSLnSkein.mk o R v W' ∧ HasHighestStates W' ∧
        HasEnds W' p' d ∧ IsOrdered p' w r' ∧ inv r' = ∅ ∧
        FramedWeb.AgreeOutside (Prod.fst ⁻¹' lam.interiorEdgeSetᶜ) V W' := by
    intro N
    induction N using Nat.strong_induction_on with | _ N ih => ?_
    intro V q hq r hr hN hV
    rcases (inv r).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, V, q, r, (one_smul _ _).symm, hV, hq, hr, h0, rfl, rfl, fun _ => rfl⟩
    obtain ⟨⟨i, j⟩, ⟨hij, hlt, hi, hj⟩, hmin⟩ := exists_min_image (inv r) (fun x => r x.2 - r x.1)
      (toFinite _) h0
    dsimp only at hij hlt hi hj hmin
    obtain ⟨V', q', hq', ha', ho', hs'⟩ := hq.exchange hk hn (R := R) (v := v)
      ((hr.1 i).trans (hij.trans (hr.1 j).symm)) ((hr.2 i j hij).2 hlt) fun k hk' => by
        rw [hr.1, hr.1] at hk'
        by_contra! hc
        have h1 := (hr.2 i k hk'.symm).1 hc.1
        have h2 := (hr.2 k j (hk'.trans hij)).1 hc.2
        by_cases hd : d k = s (w i)
        · linarith [hmin (i, k) ⟨hk'.symm, h1, hi, hd⟩]
        · linarith [hmin (k, j) ⟨hk'.trans hij, h2, hk' ▸ hd, hk' ▸ hj⟩]
    obtain ⟨t, ht⟩ := hq.exists_restate_eq
    have htl : ∀ i, (t i : ℕ) + 1 = n := hq.hasHighestStates_restate.1 (ht.symm ▸ hV)
    obtain ⟨u, hu⟩ := hs' t (htl i)
    have hN' : (inv (r ∘ Equiv.swap i j)).ncard < N := by
      rw [← hN]
      refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩) (toFinite _)
      · rintro ⟨a, b⟩ ⟨hab, hlt', ha, hb⟩
        dsimp only [Function.comp_apply] at hab hlt' ha hb
        refine ⟨hab, ?_, ha, hb⟩
        have haj : a ≠ j := by
          rintro rfl
          exact ha (hij ▸ hj)
        have hbi : b ≠ i := by
          rintro rfl
          exact hi (hab ▸ hb)
        rw [Equiv.swap_apply_def, Equiv.swap_apply_def, if_neg haj, if_neg hbi] at hlt'
        split_ifs at hlt' with h1 h2 h2 <;> subst_vars
        exacts [absurd hlt hlt'.not_gt, hlt.trans hlt', hlt'.trans hlt, hlt']
      · have h1 := (h.superset (show (i, j) ∈ inv r from ⟨hij, hlt, hi, hj⟩)).2.1
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
        exact lt_asymm hlt h1
    obtain ⟨u', W', p', r', h1, h2, h3, h4, h5, h6⟩ := ih _ hN' (hq'.restate t) q'
      (hq'.hasEnds_restate t) (r ∘ Equiv.swap i j) (ho' w r hr) rfl
      (hq'.hasHighestStates_restate.2 htl)
    refine ⟨u * u', W', p', r', ?_, h2, h3, h4, h5,
      agreeOutside_of_sdiff_eq lam.disjoint_interiorEdgeSet_boundary (fun _ hq => hq)
        (ha'.1.trans h6.1) (ha'.2.1.trans h6.2.1)⟩
    rw [mul_smul, ← h1, ← hu, ht]
  obtain ⟨u, W', p', r', h1, h2, h3, h4, h5, h6⟩ := key _ W p h (fun i => (p i).2)
    ⟨fun i => rfl, fun i j _ => Iff.rfl⟩ rfl hhigh
  refine ⟨u, W', h1, isTransverse_of_agreeOutside lam.disjoint_interiorEdgeSet_boundary hW h6, h2,
    sidePoints_eq_of_hasEnds h h3 h4.1 h6, m, p', d, h3,
    fun i j hij hlt hd => ?_⟩
  rw [h4.1, h4.1] at hij
  rw [h4.1]
  by_contra hi
  have h8 : (i, j) ∈ inv r' :=
    ⟨hij, (h4.2 i j hij).1 hlt, hi, (Bool.eq_not.2 hd.symm).trans (Bool.eq_not.2 (Ne.symm hi)).symm⟩
  exact absurd h8 (h5 ▸ notMem_empty _)

/-- Values at the boundary edges are values of a function of the walls. -/
theorem exists_wall_eq {κ : F → EuclideanSpace ℝ (Fin 2) → S} (hk : IsFaceCharts o lam κ)
    (g : F → Fin 3 → Bool) : ∃ s : Set S → Bool, ∀ f k, lam.IsBoundaryEdge (lam.side f k) →
      s (lam.edgeSet (lam.side f k)) = g f k := by
  let C : {x : F × Fin 3 // lam.IsBoundaryEdge (lam.side x.1 x.2)} → Set S := fun x =>
    lam.edgeSet (lam.side x.1.1 x.1.2)
  have hC : Function.Injective C := fun x y hxy => by
    have hmem : κ x.1.1 !₂[0, portPlace x.1.2] ∈ C x := hk.mem_edgeSet rfl (by simp)
    have hside : lam.side x.1.1 x.1.2 = lam.side y.1.1 y.1.2 := by
      by_contra hne
      exact disjoint_left.1 (lam.edgeSet_disjoint hne) hmem (hxy.subset hmem)
    exact Subtype.ext (y.2.unique hside rfl)
  exact ⟨Function.extend C (fun x => g x.1.1 x.1.2) fun _ => true, fun f k hb =>
    hC.extend_apply _ _ ⟨(f, k), hb⟩⟩

/-- **Sorted directions at the boundary ports.**  Up to a unit, a web with the highest states is one
which has sorted directions at the boundary edges in every standard position. -/
theorem exists_sortedPorts [T2Space S] [Fintype F] {κ : F → EuclideanSpace ℝ (Fin 2) → S}
    (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n) {R : Type*} [CommRing R] {v : Rˣ} {ε : F → Fin 3 → ℝ}
    (hε : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k = 1 ∨ ε f k = -1)
    (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) :
    ∃ (u : Rˣ) (W' : FramedWeb (𝓡∂ 2) S n), StatedSLnSkein.mk o R v W =
        u • StatedSLnSkein.mk o R v W' ∧ W'.IsTransverse lam.interiorEdgeSet ∧
      HasHighestStates W' ∧ sidePoints lam W' = sidePoints lam W ∧
      ∀ (W'' : FramedWeb (𝓡∂ 2) S n) (w : F → Fin 3 → List Bool) (δ : ℝ), W'.Isotopic W'' →
        HasBoundaryPorts lam κ ε w δ W'' → 0 < δ → ∀ f k, lam.IsBoundaryEdge (lam.side f k) →
          ∃ a b, w f k = List.replicate a true ++ List.replicate b false := by
  obtain ⟨s, hs⟩ := exists_wall_eq hk fun f k => decide (ε f k = 1)
  obtain ⟨u, W', h1, h2, h3, h4, m, p, d, h5, h6⟩ :=
    exists_sortedEnds (R := R) (v := v) hk hn hW hhigh s
  refine ⟨u, W', h1, h2, h3, h4, fun W'' w δ hiso h hδ f k hb => ?_⟩
  obtain ⟨p', h7, ho, -⟩ := h5.exists_of_isotopic hn hiso
  obtain ⟨hw, hlt⟩ := ho (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
    (fun i => (p i).2) ⟨fun i => rfl, fun i j _ => Iff.rfl⟩
  refine h.exists_replicate hk hδ h7 hb (s := s) ?_ fun i j hij hlt' hd => ?_
  · rw [hs f k hb]
    rcases hε f k hb with h | h <;> norm_num [h]
  rw [hw, hw] at hij
  rw [hw]
  exact h6 i j hij ((hlt i j hij).1 hlt') hd

end Triangulation

end FurtherTheorems.SLnInjective
