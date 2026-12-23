/-
A product map of low parts continued over all the handles of index two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.MatchedBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideSquare
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Stage
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Through
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Twist
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.UpperCut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique

/-!
# Over the handles of index two

A product map of the lower sides of two field nodes which matches the closed tubes continues to a
product map below cuts above all zeros of index two.  If one tube is matched only up to an isotopy
in the level above the others, first the other handles are passed, then the map is twisted in
that level, then the last handle is passed.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.exists_productMap_two`: all tubes matched.
* `HandleCalculus.Cerf.IsFieldNode.exists_productMap_twist`: one tube matched above the others.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M} {g : M → ℝ} {m : ℕ}
  {c : Fin m → ℂ × ℂ → M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] [T2Space M'] [CompactSpace M'] {f' : M' → ℝ}
  {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {N' : Node M'}

/-- Shrinking does not lengthen. -/
theorem norm_shrinkDisc_le_self {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (w : ℂ) :
    ‖shrinkDisc l w‖ ≤ ‖w‖ := by
  have h := mul_nonneg (sub_nonneg.2 (pow_le_one₀ hl hl1 : l ^ 2 ≤ 1)) (sq_nonneg ‖w‖)
  rw [shrinkDisc, norm_smul, Real.norm_of_nonneg (div_nonneg hl (Real.sqrt_nonneg _))]
  refine mul_le_of_le_one_left (norm_nonneg w)
    (div_le_one_of_le₀ (hl1.trans ?_) (Real.sqrt_nonneg _))
  exact Real.one_le_sqrt.2 (by linarith)

/-- Over boxes above a cut there is an upper cut with the lower zeros and the centres below it, if
these are the zeros of index at most one and some of those of index two. -/
theorem exists_handlesBetween (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (H : AreBoxesAbove X φ g c) (hg : ∀ p, X p = 0 → g p < 0 →
      N.cut p < 0 ∨ IsLinearZero X p 2) (hc : ∀ i, IsLinearZero X (c i 0) 2)
    (hlow : ∀ p, X p = 0 → N.cut p < 0 → g p < 0 ∨ ∃ i, c i 0 = p) :
    ∃ b, AreHandlesBetween X φ g b c := by
  obtain ⟨b, hb, hbelow, hneg⟩ := exists_flowCut_above hf hX H.isFlow H.isFlowCut
    (P := {p | g p < 0 ∨ ∃ i, c i 0 = p}) (fun p _ => Or.inl)
    fun x a z ha hz hne hbot htop hzP => by
      refine hlow a ha ?_
      have hz' : N.cut z < 0 ∨ IsLinearZero X z 2 := by
        rcases hzP with h | ⟨i, rfl⟩
        exacts [hg z hz h, .inr (hc i)]
      exact (hN.mem_of_connection (S := {q | q = z ∧ IsLinearZero X q 2}) (fun q hq => hq.2) ha hz
        hne hbot htop (hz'.imp id fun h => ⟨rfl, h⟩)).resolve_right fun h => hne h.1
  exact ⟨b, H, hb, hbelow, hneg, exists_limits hf hX H.isFlow⟩

omit [CompactSpace M'] in
/-- A product map continues over handles with related sides. -/
theorem exists_productMap_stage {b : M → ℝ} {g' b' : M' → ℝ} {c' : Fin m → ℂ × ℂ → M'}
    {F : M → M'} (S : AreHandlesBetween X φ g b c) (S' : AreHandlesBetween X' φ' g' b' c')
    (hF : IsProductMap φ g φ' g' F)
    (hmatch : ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      F (crossPoint φ g (c i q)) = crossPoint φ' g' (c' i q)) :
    ∃ F₁, IsProductMap φ b φ' b' F₁ ∧ (∀ x, g x ≤ 0 → F₁ =ᶠ[𝓝 x] F) ∧
      ∀ x ∈ IsFlowCut.crossed φ g, x ∈ IsFlowCut.crossed φ b →
        F (crossPoint φ g x) ∈ IsFlowCut.crossed φ' b' ∧
          crossPoint φ' b' (F (crossPoint φ g x)) = F₁ (crossPoint φ b x) := by
  obtain ⟨G, hG, hcore⟩ := exists_isThroughMap hF S.areBoxesAbove S'.areBoxesAbove hmatch
  exact (IsStagePair.of_handles S S' hF hG hcore).exists_isProductMap
    S.areBoxesAbove.contMDiff_field

omit [T2Space M] [CompactSpace M] in
/-- The zeros of index at most two are those of index at most one and the centres. -/
theorem Cerf.IsFieldNode.neg_or_centre_iff (hN : IsFieldNode X φ N) {d : Fin N.count → ℂ × ℂ → M}
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, d i 0 = p) {p : M} {k : ℕ}
    (hk : IsLinearZero X p k) : (N.cut p < 0 ∨ ∃ i, d i 0 = p) ↔ k ≤ 2 := by
  rw [hN.neg_iff p k hk, ← hcen]
  refine ⟨fun h => h.elim (fun h => h.trans one_le_two) fun h => (hk.unique h).le, fun h => ?_⟩
  rcases h.lt_or_eq with h | rfl
  exacts [.inl (by omega), .inr hk]

/-- **A product map of low parts matching the closed tubes** continues over the handles. -/
theorem Cerf.IsFieldNode.exists_productMap_two (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N) (hf' : IsMorseFunction (𝓡 4) f')
    (hX' : IsPseudoGradient f' X') (hN' : IsFieldNode X' φ' N') {F : M → M'}
    (hF : IsProductMap φ N.cut φ' N'.cut F) (e : Fin N.count ≃ Fin N'.count)
    (hm : ∀ i, ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → F (N.tube i (a + ε * s, σ w)) = N'.tube (e i) (s, w)) :
    ∃ (b : M → ℝ) (b' : M' → ℝ) (F₁ : M → M'), IsFlowCut X b ∧ IsFlowCut X' b' ∧
      (∀ p k, IsLinearZero X p k → (b p < 0 ↔ k ≤ 2)) ∧
      (∀ p k, IsLinearZero X' p k → (b' p < 0 ↔ k ≤ 2)) ∧
      IsProductMap φ b φ' b' F₁ ∧ ∀ x, N.cut x ≤ 0 → b x < 0 ∧ F₁ x = F x := by
  obtain ⟨d, hd, hdis, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨d', hd', hdis', hcen', hside'⟩ := hN'.exists_boxes
  obtain ⟨c, c', H, H', hc0, hc0', hmatch⟩ := exists_matchedBoxes hN hN' hd hdis hside hd' hdis'
    hside' injective_id e.injective (r := 1 / 2) one_half_pos (by norm_num)
    (R := fun x x' => F x = x') fun i => by
      obtain ⟨a, ε, σ, hε, hσ, h⟩ := hm i
      exact ⟨a, ε, σ, hε, hσ, fun s w hw =>
        h s w (unsquash_squash w ▸ norm_unsquash_le_one hw.le)⟩
  obtain ⟨b, S⟩ := exists_handlesBetween hf hX hN H (fun _ _ => Or.inl)
    (fun i => (hcen _).2 ⟨i, (hc0 i).symm⟩) fun _ _ => Or.inl
  obtain ⟨b', S'⟩ := exists_handlesBetween hf' hX' hN' H' (fun _ _ => Or.inl)
    (fun i => (hcen' _).2 ⟨e i, (hc0' i).symm⟩) fun _ _ => Or.inl
  obtain ⟨F₁, hF₁, hlow, -⟩ := exists_productMap_stage S S' hF hmatch
  refine ⟨b, b', F₁, S.isFlowCut_top, S'.isFlowCut_top, fun p k hk => ?_, fun p k hk => ?_, hF₁,
    fun x hx => ⟨S.below x hx, (hlow x hx).self_of_nhds⟩⟩
  · rw [S.neg_iff p hk.field_eq_zero, ← hN.neg_or_centre_iff hcen hk]
    simp only [hc0, id]
  · rw [S'.neg_iff p hk.field_eq_zero, ← hN'.neg_or_centre_iff hcen' hk]
    simp only [hc0', e.surjective.exists]

/-- **A product map matching all but one closed tube**, and that one up to an isotopy in the level
above the other handles, continues over the handles. -/
theorem Cerf.IsFieldNode.exists_productMap_twist (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N) (hf' : IsMorseFunction (𝓡 4) f')
    (hX' : IsPseudoGradient f' X') (hN' : IsFieldNode X' φ' N') {F : M → M'}
    (hF : IsProductMap φ N.cut φ' N'.cut F) (e : Fin N.count ≃ Fin N'.count) (i : Fin N.count)
    (hm : ∀ k, k ≠ i → ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧
      (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → F (N.tube k (a + ε * s, σ w)) = N'.tube (e k) (s, w))
    {a ε : ℝ} {σ : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1) (hσ : σ = id ∨ σ = starRingEnd ℂ)
    {T : ℝ × ℂ → M} (hT : ∀ p, N.cut (T p) = 0)
    (hFT : ∀ s w, ‖w‖ ≤ 1 → F (T (s, w)) = N'.tube (e i) (s, w))
    (hiso : ∀ b, IsFlowCut X b → (∀ p k, IsLinearZero X p k → (b p < 0 ↔
        k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube i (0, 0))) atTop (𝓝 p))) →
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
        (∀ p : ℝ × ℂ, N.tube i (a + ε * p.1, σ (shrinkDisc l p.2)) ∈ IsFlowCut.crossed φ b ∧
          T (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b) ∧
        AreIsotopicTubes {x | b x = 0}
          (fun _ : Fin 1 => fun p =>
            crossPoint φ b (N.tube i (a + ε * p.1, σ (shrinkDisc l p.2))))
          (fun _ : Fin 1 => fun p => crossPoint φ b (T (p.1, shrinkDisc l p.2)))) :
    ∃ (b : M → ℝ) (b' : M' → ℝ) (F₁ : M → M'), IsFlowCut X b ∧ IsFlowCut X' b' ∧
      (∀ p k, IsLinearZero X p k → (b p < 0 ↔ k ≤ 2)) ∧
      (∀ p k, IsLinearZero X' p k → (b' p < 0 ↔ k ≤ 2)) ∧
      IsProductMap φ b φ' b' F₁ ∧ ∀ x, N.cut x ≤ 0 → b x < 0 ∧ F₁ x = F x := by
  obtain ⟨d, hd, hdis, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨d', hd', hdis', hcen', hside'⟩ := hN'.exists_boxes
  -- the handles other than the isotopic one
  obtain ⟨n, ⟨v⟩⟩ := Finite.exists_equiv_fin {k : Fin N.count // k ≠ i}
  set ι : Fin n → Fin N.count := fun r => (v.symm r).1
  have hι : Injective ι := Subtype.val_injective.comp v.symm.injective
  have hι_range : ∀ k, (∃ r, ι r = k) ↔ k ≠ i := fun k =>
    ⟨fun ⟨r, hr⟩ => hr ▸ (v.symm r).2, fun h => ⟨v ⟨k, h⟩, by simp [ι]⟩⟩
  obtain ⟨c, c', H, H', hc0, hc0', hmatch⟩ := exists_matchedBoxes hN hN' hd hdis hside hd' hdis'
    hside' hι (e.injective.comp hι) (r := 1 / 2) one_half_pos (by norm_num)
    (R := fun x x' => F x = x') fun r => by
      obtain ⟨a, ε, σ, hε, hσ, h⟩ := hm _ (v.symm r).2
      exact ⟨a, ε, σ, hε, hσ, fun s w hw =>
        h s w (unsquash_squash w ▸ norm_unsquash_le_one hw.le)⟩
  obtain ⟨b, S⟩ := exists_handlesBetween hf hX hN H (fun _ _ => Or.inl)
    (fun r => (hcen _).2 ⟨ι r, (hc0 r).symm⟩) fun _ _ => Or.inl
  obtain ⟨b', S'⟩ := exists_handlesBetween hf' hX' hN' H' (fun _ _ => Or.inl)
    (fun r => (hcen' _).2 ⟨e (ι r), (hc0' r).symm⟩) fun _ _ => Or.inl
  obtain ⟨F₁, hF₁, hlow, hfollow⟩ := exists_productMap_stage S S' hF hmatch
  have hcore := tendsto_tube_core hN hd hside
  have hinj : Injective fun k => d k 0 := fun j k hjk => by_contra fun h =>
    Set.disjoint_left.1 (hdis h) ⟨0, by simp [boxDomain], rfl⟩ ⟨0, by simp [boxDomain], hjk.symm⟩
  obtain ⟨l, hl, hl1, hcr, hI⟩ := hiso b S.isFlowCut_top fun p k hk => by
    rw [S.neg_iff p hk.field_eq_zero]
    constructor
    · intro h
      refine ⟨(hN.neg_or_centre_iff hcen hk).1 (h.imp id fun ⟨r, hr⟩ => ⟨ι r, (hc0 r) ▸ hr⟩),
        fun ht => ?_⟩
      have hp := tendsto_nhds_unique ht (hcore i 0)
      rcases h with h | ⟨r, hr⟩
      · have := (hN.neg_iff p k hk).1 h
        rw [hp] at hk
        exact absurd (hk.unique ((hcen _).2 ⟨i, rfl⟩)) (by omega)
      · rw [hc0, hp] at hr
        exact (hι_range i).1 ⟨r, hinj hr⟩ rfl
    · rintro ⟨h2, hni⟩
      refine ((hN.neg_or_centre_iff hcen hk).2 h2).imp id fun ⟨j, hj⟩ => ?_
      obtain ⟨r, hr⟩ := (hι_range j).2 fun e => hni (by rw [← hj, e]; exact hcore i 0)
      exact ⟨r, by rw [hc0, hr, hj]⟩
  obtain ⟨F₂, hF₂, hkeep, hF₂T⟩ := hF₁.exists_carried S.areBoxesAbove.isFlow S.isFlowCut_top
    (isClosed_le hN.isFlowCut.contMDiff.continuous continuous_const) S.below hI
  -- where the isotopic tubes go
  have hgo : ∀ s w, ‖w‖ ≤ 1 →
      N'.tube (e i) (s, shrinkDisc l w) ∈ IsFlowCut.crossed φ' b' ∧
        F₂ (crossPoint φ b (N.tube i (a + ε * s, σ (shrinkDisc l w)))) =
          crossPoint φ' b' (N'.tube (e i) (s, shrinkDisc l w)) := fun s w hw => by
    have hxx := crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow
      (hN.isFlow.map_zero _) (hT (s, shrinkDisc l w))
    obtain ⟨h1, h2⟩ := hfollow _ hxx.1 (hcr (s, w)).2
    rw [hxx.2, hFT s _ ((norm_shrinkDisc_le_self hl.le hl1 w).trans hw)] at h1 h2
    exact ⟨h1, by rw [hF₂T 0 s w hw, h2]⟩
  -- the last handle
  obtain ⟨c₂, c₂', H₂, H₂', h20, h20', hmatch₂⟩ := exists_matchedBoxes hN hN' hd hdis hside hd'
    hdis' hside' (m := 1) (injective_of_subsingleton fun _ => i)
    (injective_of_subsingleton fun _ => e i) (r := l / 2) (half_pos hl) (by linarith)
    (R := fun x x' => x ∈ IsFlowCut.crossed φ b ∧ x' ∈ IsFlowCut.crossed φ' b' ∧
      F₂ (crossPoint φ b x) = crossPoint φ' b' x') fun _ => by
      refine ⟨a, ε, σ, hε, hσ, fun s w hw => ?_⟩
      have hu : ‖l⁻¹ • squash w‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
        linarith
      have hw' : shrinkDisc l (unsquash (l⁻¹ • squash w)) = w := by
        rw [shrinkDisc_eq_unsquash hl hl1, squash_unsquash (hu.trans_lt one_half_lt_one),
          smul_inv_smul₀ hl.ne', unsquash_squash]
      obtain ⟨h1, h2⟩ := hgo s _ (norm_unsquash_le_one hu)
      rw [hw'] at h1 h2
      refine ⟨?_, h1, h2⟩
      have := (hcr (s, unsquash (l⁻¹ • squash w))).1
      rwa [hw'] at this
  obtain ⟨H₃, hcp⟩ := H₂.recut S.isFlowCut_top fun r q h1 h2 => (hmatch₂ r q h1 h2).1
  obtain ⟨H₃', hcp'⟩ := H₂'.recut S'.isFlowCut_top fun r q h1 h2 => (hmatch₂ r q h1 h2).2.1
  obtain ⟨B, S₂⟩ := exists_handlesBetween hf hX hN H₃
    (fun p hp h => ((S.neg_iff p hp).1 h).imp id fun ⟨r, hr⟩ =>
      (hcen p).2 ⟨ι r, (hc0 r).symm.trans hr⟩)
    (fun r => (hcen _).2 ⟨i, (h20 r).symm⟩) fun p hp h => .inl ((S.neg_iff p hp).2 (.inl h))
  obtain ⟨B', S₂'⟩ := exists_handlesBetween hf' hX' hN' H₃'
    (fun p hp h => ((S'.neg_iff p hp).1 h).imp id fun ⟨r, hr⟩ =>
      (hcen' p).2 ⟨e (ι r), (hc0' r).symm.trans hr⟩)
    (fun r => (hcen' _).2 ⟨e i, (h20' r).symm⟩) fun p hp h => .inl ((S'.neg_iff p hp).2 (.inl h))
  obtain ⟨F₃, hF₃, hlow₃, -⟩ := exists_productMap_stage S₂ S₂' hF₂ fun r q h1 h2 => by
    rw [hcp r q h1 h2, hcp' r q h1 h2]
    exact (hmatch₂ r q h1 h2).2.2
  refine ⟨B, B', F₃, S₂.isFlowCut_top, S₂'.isFlowCut_top, fun p k hk => ?_, fun p k hk => ?_, hF₃,
    fun x hx => ⟨S₂.below x (S.below x hx).le, ?_⟩⟩
  · rw [S₂.neg_iff p hk.field_eq_zero, S.neg_iff p hk.field_eq_zero,
      ← hN.neg_or_centre_iff hcen hk]
    simp only [hc0, h20]
    refine ⟨?_, ?_⟩
    · rintro ((h | ⟨r, hr⟩) | ⟨-, hr⟩)
      exacts [.inl h, .inr ⟨_, hr⟩, .inr ⟨i, hr⟩]
    · rintro (h | ⟨j, rfl⟩)
      · exact .inl (.inl h)
      rcases eq_or_ne j i with rfl | hj
      · exact .inr ⟨0, rfl⟩
      obtain ⟨r, rfl⟩ := (hι_range j).2 hj
      exact .inl (.inr ⟨r, rfl⟩)
  · rw [S₂'.neg_iff p hk.field_eq_zero, S'.neg_iff p hk.field_eq_zero,
      ← hN'.neg_or_centre_iff hcen' hk]
    simp only [hc0', h20', e.surjective.exists]
    refine ⟨?_, ?_⟩
    · rintro ((h | ⟨r, hr⟩) | ⟨-, hr⟩)
      exacts [.inl h, .inr ⟨_, hr⟩, .inr ⟨i, hr⟩]
    · rintro (h | ⟨j, rfl⟩)
      · exact .inl (.inl h)
      rcases eq_or_ne j i with rfl | hj
      · exact .inr ⟨0, rfl⟩
      obtain ⟨r, rfl⟩ := (hι_range j).2 hj
      exact .inl (.inr ⟨r, rfl⟩)
  · rw [(hlow₃ x (S.below x hx).le).self_of_nhds, (hkeep x hx).self_of_nhds,
      (hlow x hx).self_of_nhds]

end HandleCalculus

end
