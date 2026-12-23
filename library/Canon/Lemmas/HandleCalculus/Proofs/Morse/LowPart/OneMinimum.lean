/-
Cancelling all minima but one below a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence

/-!
# One minimum below a level

On a connected closed four-manifold, a Morse function whose critical points below a level are
those of index at most one is changed below the level until one minimum is left; the difference of
the numbers of saddles of index one and of minima stays.

## Main results

* `HandleCalculus.Cerf.exists_one_minimum_below`.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
/-- Functions equal near a point have the same indices there. -/
theorem hasMorseIndex_congr {n i : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {f g : P → ℝ} {p : P}
    (h : g =ᶠ[𝓝 p] f) : HasMorseIndex n g p i ↔ HasMorseIndex n f p i :=
  ⟨fun hi => hi.of_eventuallyEq_affine (a := 0) one_pos
      (h.symm.trans (Eventually.of_forall fun w => by simp)),
    fun hi => hi.of_eventuallyEq_affine (a := 0) one_pos
      (h.trans (Eventually.of_forall fun w => by simp))⟩

/-- A Morse function with the critical points of index at most one below `c` and the others above
is changed below `c` until it has at most one minimum; the sublevel stays, and so does the number
of saddles of index one less that of minima. -/
theorem exists_one_minimum_below {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p}) {c : ℝ}
    (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p →
      ∃ i, HasMorseIndex 4 f p i ∧ (f p < c ↔ i ≤ 1)) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p → IsCriticalPoint (𝓡 4) f p ∧ g =ᶠ[𝓝 p] f) ∧
      (∀ z, c ≤ f z → g =ᶠ[𝓝 z] f) ∧ (∀ z, g z < c ↔ f z < c) ∧
      {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 0}.Subsingleton ∧
      {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 1}.ncard +
          {p | IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p 0}.ncard =
        {p | IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p 1}.ncard +
          {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 0}.ncard := by
  classical
  induction hn : hf.finite_setOf_isCriticalPoint.toFinset.card using Nat.strong_induction_on
    generalizing f with
  | _ k ih =>
  by_cases hsub : {p | IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p 0}.Subsingleton
  · exact ⟨f, hf, fun p hp => ⟨hp, .refl _ _⟩, fun z _ => .refl _ _, fun z => .rfl, hsub, rfl⟩
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    let ⟨i, hi, _⟩ := hidx p hp; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hlow, -⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hf (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p i ∧
      (f p < c ↔ i ≤ 1) := fun {p i} h => by
    have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
    obtain ⟨j, hj, hjc⟩ := hidx p hp
    obtain rfl := ((hX.hasMorseIndex_iff hp).1 hj).unique h
    exact ⟨hp, hj, hjc⟩
  obtain ⟨p₁, ⟨h₁, h₁'⟩, p₂, ⟨h₂, h₂'⟩, hne⟩ := not_subsingleton_iff.1 hsub
  obtain ⟨p, p', q, x, x', hp, hp', hq, hpp', hxp, hxq, hx'p, hx'q⟩ :=
    hX.exists_saddle_between_minima (by norm_num) hf hφ hinj (c := c)
      (fun z i hz h => (hzero hz).2.2.2 h)
      (fun z i hz h => lt_of_le_of_ne
        (not_lt.1 fun hlt => absurd ((hzero hz).2.2.1 hlt) (by omega)) (hc z (hzero hz).1).symm)
      hlow ((hX.hasMorseIndex_iff h₁).1 h₁') ((hX.hasMorseIndex_iff h₂).1 h₂') hne
  have hbelow : ∀ {z}, IsLinearZero X z 0 → f z < c := fun hz => (hzero hz).2.2.2 zero_le_one
  have hqc : f q < c := (hzero hq).2.2.2 le_rfl
  -- the minimum with the larger value goes
  obtain ⟨r, g, hr, hg, hgc, hgf, hgup, hgsub⟩ : ∃ (r : M) (g : M → ℝ), IsLinearZero X r 0 ∧
      IsMorseFunction (𝓡 4) g ∧
      (∀ z, IsCriticalPoint (𝓡 4) g z ↔ IsCriticalPoint (𝓡 4) f z ∧ z ≠ r ∧ z ≠ q) ∧
      (∀ z, IsCriticalPoint (𝓡 4) g z → g =ᶠ[𝓝 z] f) ∧
      (∀ z, c ≤ f z → g =ᶠ[𝓝 z] f) ∧ ∀ z, g z < c ↔ f z < c := by
    rcases lt_or_gt_of_ne fun e => hpp' (hinj (hzero hp).1 (hzero hp').1 e) with h | h
    · obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_cancel_minimum_below hX hf hφ hp' hp hq hx'p hx'q
        hxp hxq h (hbelow hp') hqc
      exact ⟨p', g, hp', h1, h2, h3, h4, h5⟩
    · obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_cancel_minimum_below hX hf hφ hp hp' hq hxp hxq
        hx'p hx'q h (hbelow hp) hqc
      exact ⟨p, g, hp, h1, h2, h3, h4, h5⟩
  obtain ⟨hrc, hri, -⟩ := hzero hr
  obtain ⟨hqcr, hqi, -⟩ := hzero hq
  have huniq : ∀ {z i j}, IsCriticalPoint (𝓡 4) f z → HasMorseIndex 4 f z i →
      HasMorseIndex 4 f z j → i = j := fun hz hi hj =>
    ((hX.hasMorseIndex_iff hz).1 hi).unique ((hX.hasMorseIndex_iff hz).1 hj)
  -- the critical points of one index
  have hset : ∀ i, {z | IsCriticalPoint (𝓡 4) g z ∧ HasMorseIndex 4 g z i} =
      {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z i} \ {r, q} := fun i => by
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun ⟨hz, hi⟩ => ?_, fun ⟨⟨hz, hi⟩, hne⟩ => ?_⟩
    · exact ⟨⟨((hgc z).1 hz).1, (hasMorseIndex_congr (hgf z hz)).1 hi⟩, ((hgc z).1 hz).2⟩
    · exact ⟨(hgc z).2 ⟨hz, hne⟩, (hasMorseIndex_congr (hgf z ((hgc z).2 ⟨hz, hne⟩))).2 hi⟩
  have hfin : ∀ i, {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z i}.Finite := fun i =>
    hf.finite_setOf_isCriticalPoint.subset fun z hz => hz.1
  have hcount₀ : {z | IsCriticalPoint (𝓡 4) g z ∧ HasMorseIndex 4 g z 0}.ncard + 1 =
      {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 0}.ncard := by
    rw [hset, show {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 0} \ {r, q} =
      {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 0} \ {r} from Set.ext fun z => by
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, h.2.1⟩,
          fun h => ⟨h.1, h.2, fun e => zero_ne_one (huniq h.1.1 h.1.2 (e ▸ hqi))⟩⟩]
    exact ncard_sdiff_singleton_add_one ⟨hrc, hri⟩ (hfin 0)
  have hcount₁ : {z | IsCriticalPoint (𝓡 4) g z ∧ HasMorseIndex 4 g z 1}.ncard + 1 =
      {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 1}.ncard := by
    rw [hset, show {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 1} \ {r, q} =
      {z | IsCriticalPoint (𝓡 4) f z ∧ HasMorseIndex 4 f z 1} \ {q} from Set.ext fun z => by
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, h.2.2⟩,
          fun h => ⟨h.1, fun e => zero_ne_one (huniq h.1.1 (e ▸ hri) h.1.2), h.2⟩⟩]
    exact ncard_sdiff_singleton_add_one ⟨hqcr, hqi⟩ (hfin 1)
  have hval : ∀ z, IsCriticalPoint (𝓡 4) g z → g z = f z := fun z hz => (hgf z hz).eq_of_nhds
  obtain ⟨g', hg', hc', hup', hsub', hone, hsum⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact ((hgc z).1 hz).1
      · have := h ((Set.Finite.mem_toFinset _).2 hrc)
        rw [Set.Finite.mem_toFinset] at this
        exact ((hgc r).1 this).2.1 rfl) hg
    (fun u hu v hv e => hinj ((hgc u).1 hu).1 ((hgc v).1 hv).1 (by
      rwa [← hval u hu, ← hval v hv]))
    (fun z hz => by rw [hval z hz]; exact hc z ((hgc z).1 hz).1)
    (fun z hz => by
      obtain ⟨i, hi, hic⟩ := hidx z ((hgc z).1 hz).1
      exact ⟨i, (hasMorseIndex_congr (hgf z hz)).2 hi, by rw [hval z hz]; exact hic⟩) rfl
  refine ⟨g', hg', fun z hz => ?_, fun z hz => ?_, fun z => (hsub' z).trans (hgsub z), hone,
    by omega⟩
  · obtain ⟨hzg, hze⟩ := hc' z hz
    exact ⟨((hgc z).1 hzg).1, hze.trans (hgf z hzg)⟩
  · exact (hup' z (not_lt.1 fun h => hz.not_gt ((hgsub z).1 h))).trans (hgup z hz)

end HandleCalculus.Cerf

end
