/-
The circles of a flat tangle above level zero.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.FlatBands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedVector
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MovedCircles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MovedTangles

/-!
# The circles of a flat tangle

A flat tangle of a planar handlebody has circles round the holes of the loops of its graph at
different positive levels.  There is one annulus at each of these levels, and all of them together
are moved to the circles of any other flat tangle with as many round each hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_holeAnnuli`: the annuli above level zero.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isMoved_circles`: the circles of two flat tangles.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A connected union of disjoint compact sets, which are not empty, is one of them. -/
theorem exists_forall_eq_of_isConnected {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hd : Pairwise (Disjoint on K)) (hc : IsConnected (⋃ i, K i)) :
    ∃ i : ι, ∀ j, j = i := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine ⟨i, fun j => by_contra fun hj => ?_⟩
  have hdj : Disjoint (K i) (⋃ k ∈ {k | k ≠ i}, K k) :=
    disjoint_iUnion₂_right.2 fun k hk => hd (Ne.symm hk)
  have h := isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected _ _ (hK i).isClosed
    ((toFinite {k | k ≠ i}).isClosed_biUnion fun k _ => (hK k).isClosed)
    (iUnion_subset fun k y hy => by
      by_cases hk : k = i
      · exact .inl (hk ▸ hy)
      · exact .inr (mem_biUnion hk hy)) (by rw [hdj.inter_eq, inter_empty])
  obtain ⟨y, hy⟩ := hn j
  rcases h with h | h
  · exact disjoint_left.1 (hd hj) hy (h (mem_iUnion.2 ⟨j, hy⟩))
  · exact disjoint_left.1 hdj hi (h (mem_iUnion.2 ⟨i, hi⟩))


section Reading

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {κ : X → F × ℝ} {ι : Type*} {s : Finset ι} {f : ι → Fin nE}

/-- **The circles of a flat tangle**: if its centre lines above level zero are states of loops, the
part above level zero consists of annuli round their holes. -/
theorem exists_holeAnnuli (hκs : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ)
    (hκi : Injective κ) (hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hf : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true) {k : ℕ} {ξ : Fin k → ℝ → X}
    (hξ : ∀ i, (κ (ξ i 0)).2 = 0) {C : Set F} {Z : ι → Set F} {l : ι → ℝ}
    (hZ : ∀ q ∈ s, 0 < l q ∧ ∃ D, G.IsTangleState (Pi.single (f q) 1) D (Z q)) (hl : InjOn l s)
    {T K : Set X} (hTK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ξ T K)
    (hK : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q}) (hT : κ '' T ⊆ univ ×ˢ insert 0 (l '' s)) :
    ∃ B : ι → Set F, (∀ q ∈ s, IsHoleAnnulus G (f q) (B q) ∧
      ∀ x ∈ B q, ∃ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧ κ y = (x, l q)) ∧
      κ '' T \ univ ×ˢ {0} = ⋃ q ∈ s, B q ×ˢ {l q} := by
  obtain ⟨-, n, m, b, a, hb, hTb, hKb⟩ := hTK
  have hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i q => κ (b i q) :=
    hb.1.comp_of_injOn hκs hκi.injOn (fun x _ => hκd x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hfin : (insert 0 (l '' s)).Finite := (s.finite_toSet.image l).insert 0
  obtain ⟨h, hht, hh⟩ := exists_levels (fun i => (hc.1 i).continuous) hfin fun x hx => by
    obtain ⟨i, r, t, ht, rfl⟩ := hx
    exact hT ⟨_, hTb ▸ .inl ⟨i, r, t, ht, rfl⟩, rfl⟩
  have ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (κ (a j p)).2 = 0 := fun j p hp => by
    obtain ⟨i, i', hi⟩ := hb.2.2.2.2.2.2.2.1 j
    have h0 := (hi 0 (by simp)).1
    rw [neg_zero] at h0
    rw [← hξ i, ← h0]
    exact (isPreconnected_Icc.prod isPreconnected_Icc).constant_of_mapsTo hfin.isDiscrete
      (f := fun p => (κ (a j p)).2)
      ((continuous_snd.comp hκs.continuous).comp_continuousOn (hb.2.2.1 j).continuousOn)
      (fun p hp => (hT ⟨_, hTb ▸ .inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩, rfl⟩).2)
      hp (by simp)
  -- there is one band at each positive level
  have hone : ∀ q ∈ s, ∃ i, h i = l q ∧ (∀ j, h j = l q → j = i) ∧
      range (fun r => (κ (b i (r, 0))).1) = Z q := fun q hq => by
    obtain ⟨hq0, D, hD⟩ := hZ q hq
    have hZq : (⋃ i : {i // h i = l q}, range fun r => (κ (b i (r, 0))).1) = Z q := by
      ext x
      have hx : x ∈ Z q ↔ (x, l q) ∈ κ '' K := by
        rw [hK]
        refine ⟨fun hx => .inr (mem_iUnion₂.2 ⟨q, hq, hx, rfl⟩), ?_⟩
        rintro (hx | hx)
        · exact absurd hx.2 hq0.ne'
        · obtain ⟨q', hq', hx', hy⟩ := mem_iUnion₂.1 hx
          rwa [hl hq hq' hy]
      rw [hx, hKb]
      constructor
      · rintro hx
        obtain ⟨⟨i, hi⟩, r, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, .inl ⟨i, r, rfl⟩, Prod.ext rfl ((hh i r 0 (by simp)).trans hi)⟩
      · rintro ⟨_, ⟨i, r, rfl⟩ | ⟨j, r, h0, h1, rfl⟩, he⟩
        · exact mem_iUnion.2 ⟨⟨i, (hh i r 0 (by simp)).symm.trans (congrArg Prod.snd he)⟩, r,
            congrArg Prod.fst he⟩
        · exact absurd ((ha j (r, 0) ⟨⟨h0, h1⟩, by simp⟩).symm.trans (congrArg Prod.snd he)) hq0.ne
    have hv : ∀ b, G.ends (f q) b = G.ends (f q) false := Bool.forall_bool.2 ⟨rfl, (hf q hq).symm⟩
    obtain ⟨⟨i, hi⟩, hi'⟩ := exists_forall_eq_of_isConnected
      (K := fun i : {i // h i = l q} => range fun r => (κ (b i (r, 0))).1)
      (fun i => Periodic.compact_of_continuous (c := 1) (fun r => by
        show (κ (b i (r + 1, 0))).1 = _
        rw [hb.1.2.1]) one_ne_zero (continuous_fst.comp ((hc.1 i).continuous.comp (by fun_prop))))
      (fun i => range_nonempty _) (fun i j hij => disjoint_left.2 (by
        rintro _ ⟨r, rfl⟩ ⟨r', he⟩
        exact hij (Subtype.ext (hc.2.2.2.1 i j r 0 r' 0 (by simp) (by simp) (Prod.ext he.symm
          ((hh i r 0 (by simp)).trans (i.2.trans (j.2.symm.trans
            (hh j r' 0 (by simp)).symm))))).1)))
      (hZq ▸ isConnected_of_isState_single hv (isState_of_isTangleState_single hv hD))
    refine ⟨i, hi, fun j hj => congrArg Subtype.val (hi' ⟨j, hj⟩), ?_⟩
    rw [← hZq]
    exact Subset.antisymm (subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl)
      (iUnion_subset fun j => by rw [hi' j])
  refine ⟨fun q => {x | ∃ i r t, |t| ≤ 1 ∧ h i = l q ∧ (κ (b i (r, t))).1 = x},
    fun q hq => ⟨?_, ?_⟩, Subset.antisymm ?_ ?_⟩
  · obtain ⟨i, hi, hi', hr⟩ := hone q hq
    obtain ⟨-, D, hD⟩ := hZ q hq
    refine ⟨fun _ p => (κ (b i p)).1, D, FurtherTheory.isBandFamily_fst
      (hc.reindex (σ := fun _ : Fin 1 => i) (injective_of_subsingleton _)) fun _ => hh i, ?_,
      hr ▸ hD⟩
    ext x
    constructor
    · rintro ⟨-, r, t, ht, rfl⟩
      exact ⟨i, r, t, ht, hi, rfl⟩
    · rintro ⟨j, r, t, ht, hj, rfl⟩
      exact ⟨0, r, t, ht, by rw [hi' j hj]⟩
  · rintro _ ⟨i, r, t, ht, hi, rfl⟩
    exact ⟨_, hb.1.2.2.2.2 i r t ht, Prod.ext rfl ((hh i r t ht).trans hi)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hy0⟩
    rcases hTb.subset hy with ⟨i, r, t, ht, rfl⟩ | ⟨j, r, t, h0, h1, ht, rfl⟩
    · rcases hht i with hi | ⟨q, hq, hi⟩
      · exact absurd ⟨trivial, (hh i r t ht).trans hi⟩ hy0
      · exact mem_iUnion₂.2 ⟨q, hq, ⟨i, r, t, ht, hi.symm, rfl⟩, (hh i r t ht).trans hi.symm⟩
    · exact absurd ⟨trivial, ha j (r, t) ⟨⟨h0, h1⟩, abs_le.1 ht⟩⟩ hy0
  · refine iUnion₂_subset fun q hq => ?_
    rintro ⟨x, _⟩ ⟨⟨i, r, t, ht, hi, rfl⟩, rfl⟩
    exact ⟨⟨_, hTb ▸ .inl ⟨i, r, t, ht, rfl⟩, Prod.ext rfl ((hh i r t ht).trans hi)⟩,
      fun hx => (hZ q hq).1.ne' hx.2⟩

end Reading

section Handlebody

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- The loops of the graph lie over the inside of the handlebody. -/
theorem IsFlatPresentation.pos_of_loop (h : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {e : Fin nE} {v : Fin nV}
    (hv : ∀ b, G.ends e b = v) {x : F}
    (hx : x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc v) : 0 < ρ x := by
  have hcard := card_halfEdges_ne_one hv
  obtain ⟨y, hy, hyb⟩ := h.inside x (hx.elim (fun hx => .inr (mem_iUnion.2 ⟨e, hx⟩))
    fun hx => .inl (mem_iUnion₂.2 ⟨v, hcard, hx⟩))
  have hint := h.isInteriorPoint_iff hρ hr h0 y
  rw [hy, zero_pow two_ne_zero] at hint
  refine hint.1 (by_contra fun hni => ?_)
  obtain ⟨i, t, ht, rfl⟩ := hyb (((𝓡∂ (2 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2 hni)
  obtain ⟨e', he', -, ε, hε, he⟩ := h.ends i
  have hxe : x = G.strip e'.1 (if e'.2 then 1 else 0, ε * t) :=
    congrArg Prod.fst (hy.symm.trans (he t ht))
  have hεt : ε * t ∈ Icc (-1 : ℝ) 1 := by
    rcases hε with rfl | rfl
    · simpa using ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hone : (G.halfEdges (G.ends e'.1 e'.2)).card = 1 := (Finset.mem_filter.1 he').2
  rcases hx with ⟨q, hq, hqx⟩ | hx
  · have h1 := (G.strip_injective e e'.1 q hq _ ⟨by split_ifs <;> simp, hεt⟩ (hqx.trans hxe)).1
    rw [← h1, hv] at hone
    exact hcard hone
  · refine disjoint_left.1
      (G.disjoint_disc v (G.ends e'.1 e'.2) fun hne => hcard (hne ▸ hone)) hx ?_
    rw [hxe]
    exact G.strip_end_mem_disc _ _ hεt

/-- **The circles of two flat tangles** are moved to each other, with a set at level zero fixed. -/
theorem IsFlatPresentation.isMoved_circles (h : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hc : ∀ c, IsCompact {x | c ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {ι : Type*} {s : Finset ι} {f : ι → Fin nE}
    (hf : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true)
    {C C' : Set F} {Z Z' : ι → Set F} {l l' : ι → ℝ} {T T' K K' : Set H.toBordismB.carrier}
    (hZ : ∀ q ∈ s, 0 < l q ∧ ∃ D, G.IsTangleState (Pi.single (f q) 1) D (Z q)) (hl : InjOn l s)
    (hTK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) T K)
    (hK : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q}) (hT : κ '' T ⊆ univ ×ˢ insert 0 (l '' s))
    (hZ' : ∀ q ∈ s, 0 < l' q ∧ ∃ D, G.IsTangleState (Pi.single (f q) 1) D (Z' q))
    (hl' : InjOn l' s) (hTK' : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) T' K')
    (hK' : κ '' K' = C' ×ˢ {0} ∪ ⋃ q ∈ s, Z' q ×ˢ {l' q})
    (hT' : κ '' T' ⊆ univ ×ˢ insert 0 (l' '' s)) {T₀ : Set (F × ℝ)} (hT₀ : T₀ ⊆ univ ×ˢ {0}) :
    IsMoved (thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1} (T₀ ∪ κ '' T \ univ ×ˢ {0})
      (T₀ ∪ κ '' T' \ univ ×ˢ {0}) := by
  have hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨B, hB, -⟩ := h.preserves y
    rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = B from
      funext fun v => (hB v).symm]
    exact B.injective
  have hξ : ∀ j, (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j 0))).2 = 0 :=
    fun j => by
    obtain ⟨e, -, -, ε, -, he⟩ := h.ends (finSigmaFinEquiv.symm j).1
    exact congrArg Prod.snd (he _ (cableStrand_mem_Icc _ (by simp)))
  have hint := h.isInteriorPoint_iff hρ hr h0
  obtain ⟨B, hB, hBT⟩ := exists_holeAnnuli h.contMDiff h.injective hκd hf hξ hZ hl hTK hK hT
  obtain ⟨B', hB', hBT'⟩ := exists_holeAnnuli h.contMDiff h.injective hκd hf hξ hZ' hl' hTK' hK' hT'
  rw [hBT, hBT']
  refine isMoved_holeAnnuli o hρ hc hf (fun q hq x hx => h.pos_of_loop hρ hr h0
    (Bool.forall_bool.2 ⟨rfl, (hf q hq).symm⟩) hx) (fun q hq => (hB q hq).1)
    (fun q hq => (hB' q hq).1) (fun q hq => (hZ q hq).1) (fun q hq => (hZ' q hq).1) hl hl'
    (fun q hq x hx => ?_) (fun q hq x hx => ?_) hT₀
  · obtain ⟨y, hy, he⟩ := (hB q hq).2 x hx
    simpa [he] using (hint y).1 hy
  · obtain ⟨y, hy, he⟩ := (hB' q hq).2 x hx
    simpa [he] using (hint y).1 hy

end Handlebody

end FurtherTheorems.GraphLikeBasis
