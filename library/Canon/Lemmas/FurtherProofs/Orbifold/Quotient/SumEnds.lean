/-
The ends of a quotient of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.NeckSolutions

/-!
# The ends of a quotient of a sum along a circle

Let the double cover of a four-orbifold be a cylinder and a closed four-manifold, joined along a
thin tube about a circle.  Then the orbifold has the ends of the cylinder over the quotient of the
slice.

## Main result

* `FurtherProofs.Orbifold.exists_isBelow_of_circleSum`: the ends.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N.Slice)] {L : Type*} [TopologicalSpace L]
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {s : Finset (Move I X)} {m : Move I X}

/-- Ends of an orbifold which lie below ends of the manifold over it. -/
private theorem exists_isBelow {κ : Type*} {N : κ → SliceDatum (𝓡 3)}
    [∀ k, CompactSpace (Cover (𝓡 3) (N k).Slice)] {ε : κ → ℝ}
    {W' : F.onCover.Ends (fun k => (N k).onCover) ε} {τ : X → ℝ}
    (hτ : ∀ y, τ (proj y) = W'.time y) (e : ∀ k, F.EndAt (N k) (ε k))
    (he : ∀ k {p : ℝ × Cover (𝓡 3) (N k).Slice}, 0 < ε k * p.1 →
      proj ((W'.endAt k).map p) = (e k).map (p.1, proj p.2))
    (hd : Pairwise (onFun Disjoint fun k => (e k).map.target)) :
    ∃ W : F.Ends N ε, W.IsBelow W' ∧ W.endAt = e := by
  have h1 (k) (p : ℝ × (N k).Slice) (hp : p ∈ (e k).map.source) :
      τ ((e k).map p) = ε k * p.1 := by
    have h1 := ((e k).mem_source_map p).1 hp
    have h2 := he k (p := (p.1, lift p.2)) h1
    rw [proj_lift] at h2
    rw [← h2, hτ]
    exact W'.isEndSystem.apply_map k (p.1, lift p.2) (((W'.endAt k).mem_source_map _).2 h1)
  refine ⟨⟨e, W'.sign_mul_self, τ, W'.isEndSystem.contMDiff.congr hτ, fun R => ?_, h1,
    Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hd⟩, ⟨hτ, he⟩, rfl⟩
  · convert (W'.isEndSystem.isCompact_le R).image continuous_proj using 1
    refine Set.ext fun x => ⟨fun hx => ⟨lift x, ?_, proj_lift x⟩, ?_⟩
    · exact (hτ _).symm.trans_le ((congrArg τ (proj_lift x)).trans_le hx)
    · rintro ⟨y, hy, rfl⟩
      exact (hτ y).trans_le hy
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have h2 := (e k).map.map_target hk
    have h3 := h1 k _ h2
    rw [(e k).map.right_inv hk] at h3
    exact (((e k).mem_source_map _).1 h2).trans_eq h3.symm
  · have h2 : 0 < W'.time (lift x) := by rwa [← hτ, proj_lift]
    obtain ⟨k, p, hp, hpx⟩ := W'.isEndSystem.exists_map_eq h2
    have h3 := ((W'.endAt k).mem_source_map p).1 hp
    have h4 := (he k h3).symm.trans ((congrArg proj hpx).trans (proj_lift x))
    exact mem_iUnion.2 ⟨k, h4 ▸ (e k).map.map_source (((e k).mem_source_map (p.1, proj p.2)).2 h3)⟩

/-- If an involution preserves ends of the manifold and the time on them, then their time may be
changed elsewhere to a function on the orbifold. -/
private theorem exists_time_proj (hs : OrbifoldSpace.IsInvolution s m) {κ : Type*}
    {N : κ → InstantonKnot.SliceDatum (𝓡 3)} {ε : κ → ℝ} (V : F.onCover.Ends N ε)
    (h : ∀ {y}, 0 < V.time y → V.time (move m y) = V.time y) :
    ∃ V' : F.onCover.Ends N ε, V'.endAt = V.endAt ∧
      ∃ τ : X → ℝ, ∀ y, τ (proj y) = V'.time y := by
  have hmm (y : Cover I X) : move m (move m y) = y :=
    (hs.eq_or_eq_move (hs.proj_move y)).elim (fun h => by rw [← h, ← h]) Eq.symm
  let τ (y : Cover I X) : ℝ := (V.time y + V.time (move m y)) / 2
  have h1 {y : Cover I X} (hy : 0 < V.time y) : τ y = V.time y := by
    simp only [τ, h hy, add_self_div_two]
  have h2 {y : Cover I X} (hy : 0 < τ y) : 0 < V.time y := by
    by_contra! h2
    have h3 : 0 < (V.time y + V.time (move m y)) / 2 := hy
    have h4 := h (y := move m y) (by linarith)
    rw [hmm] at h4
    linarith
  have hτ : ContMDiff I 𝓘(ℝ) ∞ τ := by
    have h3 : ContMDiff I I ∞ (move m : Cover I X → Cover I X) := fun y =>
      contMDiffAt_move (hs.source_eq ▸ mem_univ y)
    exact (V.isEndSystem.contMDiff.add (V.isEndSystem.contMDiff.comp h3)).div_const 2
  refine ⟨⟨V.endAt, V.sign_mul_self, τ, hτ, fun R => ?_, fun k p hp => ?_,
    V.isEndSystem.iUnion_target.trans (Set.ext fun y => ⟨fun hy => hy.trans_eq (h1 hy).symm, h2⟩),
    V.isEndSystem.disjoint⟩, rfl, τ ∘ lift, fun y => ?_⟩
  · refine (V.isEndSystem.isCompact_le (max R 0)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun y (hy : τ y ≤ R) => ?_
    by_contra! h
    have h3 : max R 0 < V.time y := not_le.1 h
    rw [h1 ((le_max_right R 0).trans_lt h3)] at hy
    exact (hy.trans (le_max_left R 0)).not_gt h3
  · exact (h1 (V.isEndSystem.iUnion_target.subset (mem_iUnion_of_mem k
      ((V.endAt k).map.map_source hp)))).trans (V.isEndSystem.apply_map k p hp)
  · rcases hs.eq_or_eq_move (proj_lift (proj y)).symm with h | h
    · exact congrArg τ h
    · simp only [τ, comp_apply, h, hmm, add_comm]

/-- The involution preserves the ends of the sum and the time on them. -/
private theorem time_move [T2Space X] (hs : OrbifoldSpace.IsInvolution s m)
    {S : InstantonKnot.CircleSum N.onCover.Slice L (Cover I X) u ℓ}
    {hS : N.onCover.bundle.toMetricBundle.cylinder.IsIdentification F.onCover.toMetricBundle
      S.outer} {h2 : S.size 2 < 1} {j : OpenPartialHomeomorph (ℝ × N.Slice) X}
    (hjs : j.source = (fun q => (q.1, proj q.2)) '' S.outer.source)
    (hjS : ∀ q ∈ S.outer.source, j (q.1, proj q.2) = proj (S.outer q))
    {V : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}
    (hV : ∀ k, V.endAt (.inl k) = S.endAt hS h2 (by norm_num))
    (hV' : ∀ k, V.endAt (.inr k) = S.endAt hS h2 (by norm_num)) {y : Cover I X}
    (hy : 0 < V.time y) : V.time (move m y) = V.time y := by
  have hO {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × N.onCover.Slice} (hp : 0 < ε * p.1) :
      (p.1 + ε, p.2) ∈ S.outer.source := (((S.endAt hS h2 hε).mem_source_map p).2 hp).2
  have h3 {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × N.onCover.Slice} (hp : 0 < ε * p.1) :
      V.time (S.outer (p.1 + ε, p.2)) = ε * p.1 := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · exact (congrArg (fun e => V.time (e.map p)) (hV' 0)).symm.trans
        (V.isEndSystem.apply_map (.inr 0) p (((V.endAt (.inr 0)).mem_source_map p).2 hp))
    · exact (congrArg (fun e => V.time (e.map p)) (hV 0)).symm.trans
        (V.isEndSystem.apply_map (.inl 0) p (((V.endAt (.inl 0)).mem_source_map p).2 hp))
  have h4 {y : Cover I X} (hy : 0 < V.time y) :
      ∃ ε : ℝ, ε * ε = 1 ∧ ∃ p : ℝ × N.onCover.Slice,
        0 < ε * p.1 ∧ S.outer (p.1 + ε, p.2) = y := by
    obtain ⟨k | k, p, hp, hpy⟩ := V.isEndSystem.exists_map_eq hy
    · exact ⟨-1, by norm_num, p, ((V.endAt (.inl k)).mem_source_map p).1 hp,
        (congrArg (fun e => e.map p) (hV k)).symm.trans hpy⟩
    · exact ⟨1, by norm_num, p, ((V.endAt (.inr k)).mem_source_map p).1 hp,
        (congrArg (fun e => e.map p) (hV' k)).symm.trans hpy⟩
  obtain ⟨ε, hε, ⟨t, w⟩, ht, rfl⟩ := h4 hy
  by_contra h
  -- `w` is the only point over its image
  have h5 (w' : Cover (𝓡 3) N.Slice) (hw : proj w' = proj w) : w' = w := by
    have h6 : proj (S.outer (t + ε, w)) = proj (S.outer (t + ε, w')) := by
      rw [← hjS _ (hO hε ht), ← hjS _ (hO hε (p := (t, w')) ht), hw]
    rcases hs.eq_or_eq_move h6 with h7 | h7
    · exact congrArg Prod.snd (S.outer.injOn (hO hε (p := (t, w')) ht) (hO hε ht) h7)
    · exact absurd (h7 ▸ (h3 hε (p := (t, w')) ht).trans (h3 hε ht).symm) h
  -- a path to the end of the cylinder
  have hr (a : ℝ) : 0 < ε * (t + ε * a ^ 2) := by
    rw [mul_add, ← mul_assoc, hε, one_mul]
    exact add_pos_of_pos_of_nonneg ht (sq_nonneg a)
  let g (a : ℝ) : Cover I X := S.outer (t + ε * a ^ 2 + ε, w)
  have hO' (a : ℝ) := hO hε (p := (_, w)) (hr a)
  have hg : Continuous g := S.outer.continuousOn.comp_continuous (by fun_prop) hO'
  have hm : Continuous (move m : Cover I X → Cover I X) :=
    continuousOn_univ.1 (hs.source_eq ▸ (move m).continuousOn)
  have h6 : {a | move m (g a) = g a} = (fun a => move m (g a)) ⁻¹' S.outer.target := by
    ext a
    refine ⟨fun ha => mem_preimage.2 (mem_of_eq_of_mem ha (S.outer.map_source (hO' a))),
      fun ha => ?_⟩
    obtain ⟨q, hq, hqa⟩ := S.outer.image_source_eq_target.symm.subset ha
    have h7 := j.injOn (hjs.symm.subset ⟨q, hq, rfl⟩) (hjs.symm.subset ⟨_, hO' a, rfl⟩)
      ((hjS q hq).trans ((congrArg proj hqa).trans ((hs.proj_move _).trans (hjS _ (hO' a)).symm)))
    exact hqa.symm.trans (congrArg S.outer (Prod.ext (Prod.ext_iff.1 h7).1
      (h5 q.2 (Prod.ext_iff.1 h7).2)))
  have h7 : IsClopen {a | move m (g a) = g a} :=
    ⟨isClosed_eq (hm.comp hg) hg, h6 ▸ S.outer.open_target.preimage (hm.comp hg)⟩
  have h8 (a : ℝ) : V.time (move m (g a)) ≤ 0 := by
    by_contra! h8
    obtain ⟨ε', hε', p, hp, hpa⟩ := h4 h8
    have h9 : (0 : ℝ) ∈ {a | move m (g a) = g a} := by
      rw [h7.eq_univ ⟨a, h6.symm.subset (hpa ▸ S.outer.map_source (hO hε' hp) :)⟩]
      exact mem_univ _
    exact h (congrArg V.time (by simpa [g] using h9))
  obtain ⟨B, hB⟩ := (hs.isCompact_preimage ((V.isEndSystem.isCompact_le 0).image
    continuous_proj)).bddAbove_image V.isEndSystem.contMDiff.continuous.continuousOn
  have h9 := hB ⟨g (|B| + 1), ⟨_, h8 (|B| + 1), hs.proj_move _⟩, rfl⟩
  rw [h3 hε (p := (_, w)) (hr _), mul_add, ← mul_assoc, hε] at h9
  nlinarith [abs_nonneg B, le_abs_self B]

/-- **The ends of a quotient of a sum along a circle.** -/
theorem exists_isBelow_of_circleSum [T2Space X] (hs : OrbifoldSpace.IsInvolution s m)
    {S : InstantonKnot.CircleSum N.onCover.Slice L (Cover I X) u ℓ}
    (hS : N.onCover.bundle.toMetricBundle.cylinder.IsIdentification F.onCover.toMetricBundle
      S.outer) {j : OpenPartialHomeomorph (ℝ × N.Slice) X}
    (hj : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hjs : j.source = (fun q => (q.1, proj q.2)) '' S.outer.source)
    (hjS : ∀ q ∈ S.outer.source, j (q.1, proj q.2) = proj (S.outer q)) (h2 : S.size 2 < 1)
    (hK : ∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K) :
    ∃ (W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N)
      (W' : F.onCover.Ends (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
        (Sum.elim (fun _ => -1) fun _ => 1))
      (W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover),
      W.IsBelow W' ∧ W₁.IsReindexed W' (Equiv.refl _) ∧
        (∀ p, (W.endAt (.inl 0)).map p = j (p.1 - 1, p.2)) ∧
        (∀ p, (W.endAt (.inr 0)).map p = j (p.1 + 1, p.2)) ∧
        (∀ p, (W₁.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2)) ∧
        ∀ p, (W₁.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2) := by
  obtain ⟨V, hV, hV'⟩ := S.exists_cobordism hS h2 hK
  obtain ⟨W₁, hW₁, τ, hτ⟩ := exists_time_proj hs V (time_move hs hjs hjS hV hV')
  obtain ⟨W', hW'⟩ := W₁.exists_isReindexed (Equiv.refl _)
    (N' := fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
    (fun k => by rcases k with k | k <;> rfl) fun _ => rfl
  let e (ε : ℝ) (hε : ε * ε = 1) : F.EndAt N ε :=
    { map := (N.cylinderEnd ε hε).map.trans j
      mem_source_map := fun p => by
        have h := (N.cylinderEnd ε hε).mem_source_map p
        refine ⟨fun hp => h.1 hp.1, fun hp => ⟨h.2 hp, hjs.symm.subset
          ⟨(p.1 + ε, (lift p.2 : Cover (𝓡 3) N.Slice)), ?_, congrArg (Prod.mk _) (proj_lift p.2)⟩⟩⟩
        exact (((S.endAt hS h2 hε).mem_source_map (p.1, lift p.2)).2 hp).2
      isIdentification := (N.cylinderEnd ε hε).isIdentification.trans hj }
  have hd : Disjoint (e (-1) (by norm_num)).map.target (e 1 (by norm_num)).map.target := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, rfl⟩ := (e (-1) _).map.image_source_eq_target.symm.subset hx
    obtain ⟨q, hq, hqp⟩ := (e 1 _).map.image_source_eq_target.symm.subset hx'
    have h1 : q.1 + 1 = p.1 + -1 := congrArg Prod.fst (j.injOn hq.2 hp.2 hqp)
    linarith [((e (-1) _).mem_source_map p).1 hp, ((e 1 _).mem_source_map q).1 hq]
  have hε {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × N.onCover.Slice} (hp : 0 < ε * p.1) :
      proj ((S.endAt hS h2 hε).map p) = j (p.1 + ε, proj p.2) :=
    (hjS _ (((S.endAt hS h2 hε).mem_source_map p).2 hp).2).symm
  obtain ⟨W, hW, hWe⟩ := exists_isBelow (W' := W')
    (fun y => (hτ y).trans (congrFun hW'.time_eq y).symm)
    (fun
      | .inl _ => e (-1) (by norm_num)
      | .inr _ => e 1 (by norm_num))
    (by
      rintro (k | k) p hp
      · rw [(eq_of_heq (hW'.endAt_heq (.inl k)) : W'.endAt (.inl k) = W₁.endAt (.inl k)), hW₁, hV]
        exact hε (by norm_num) hp
      · rw [(eq_of_heq (hW'.endAt_heq (.inr k)) : W'.endAt (.inr k) = W₁.endAt (.inr k)), hW₁, hV']
        exact hε (by norm_num) hp)
    (by
      rintro (k | k) (l | l) hkl
      exacts [absurd (congrArg _ (Subsingleton.elim k l)) hkl, hd, hd.symm,
        absurd (congrArg _ (Subsingleton.elim k l)) hkl])
  refine ⟨W, W', W₁, hW, ⟨fun k => (hW'.slice_eq k).symm, fun k => (hW'.sign_eq k).symm,
    hW'.time_eq.symm, fun k => (hW'.endAt_heq k).symm⟩, fun p => ?_, fun p => ?_, fun p => ?_,
    fun p => ?_⟩
  · rw [hWe]
    rfl
  · rw [hWe]
    rfl
  · rw [hW₁, hV]
    rfl
  · rw [hW₁, hV']
    rfl

end FurtherProofs.Orbifold
