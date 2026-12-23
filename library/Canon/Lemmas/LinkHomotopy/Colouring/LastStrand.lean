/-
The value of the last strand is invariant under link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Chain
import Canon.Lemmas.LinkHomotopy.Extension

/-!
# Invariance of the value of the last strand

A link homotopy between configurations whose strands other than the last are straight is sampled
at finitely many times; at each time the other strands are replaced by polygons in general
position.  Nearby polygons are joined by vertex moves away from the last strand, so the value of
the last strand in a colouring of the vertical lines is the same at both ends.

## Main results

* `LinkHomotopy.exists_near_hasValue`: colourings near the end of a link homotopy.
* `LinkHomotopy.pathValue_eq_of_homotopic`: the invariance.
-/

open Set Filter Metric DiscStringLink
open scoped unitInterval Topology

noncomputable section

namespace LinkHomotopy

/-- The triangles between two sampled polygons near a path lie near the path. -/
theorem ladder_sampleList {N : Set (ℂ × ℝ)} {a b : ℂ × ℝ} (γ : Path a b) {η : ℝ} (hη : 0 < η)
    (hN : ∀ t, ball (γ t) (5 * η) ⊆ N) {M : ℕ}
    (hM : ∀ k ≤ M, dist (γ (sampleTime M k)) (γ (sampleTime M (k + 1))) < η) {w w' : ℕ → ℂ × ℝ}
    (hw : ∀ l, 1 ≤ l → l ≤ M → dist (w l) (γ (sampleTime M l)) < 2 * η ∧
      dist (w' l) (γ (sampleTime M l)) < 2 * η) :
    ∀ m k, k + m = M → ∀ x, dist x (γ (sampleTime M k)) < 2 * η →
      Ladder N x (sampleList w (k + 1) m) (sampleList w' (k + 1) m) b := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ => trivial
  | succ m ih =>
    intro k hk x hx
    obtain ⟨hw₁, hw₁'⟩ := hw (k + 1) (by omega) (by omega)
    have hsub : ∀ S : Set (ℂ × ℝ),
        (∀ u ∈ S, dist u (γ (sampleTime M (k + 1))) < 5 * η) → convexHull ℝ S ⊆ N := fun S hS =>
      (convexHull_min (fun u hu => mem_ball.2 (hS u hu)) (convex_ball _ _)).trans (hN _)
    have hnext : dist ((sampleList w (k + 1 + 1) m ++ [b]).head (by simp))
        (γ (sampleTime M (k + 1))) < 5 * η := by
      have e := hM (k + 1) (by omega)
      rw [dist_comm] at e
      cases m with
      | zero =>
        have h1 : sampleTime M (k + 1 + 1) = 1 := Subtype.ext (by
          rw [sampleTime_val (by omega), show k + 1 = M by omega]
          push_cast
          exact div_self (by positivity))
        rw [h1, γ.target] at e
        simp only [sampleList, List.nil_append, List.head_cons]
        linarith
      | succ m =>
        simp only [sampleList, List.cons_append, List.head_cons]
        have := (hw (k + 1 + 1) (by omega) (by omega)).1
        linarith [dist_triangle (w (k + 1 + 1)) (γ (sampleTime M (k + 1 + 1)))
          (γ (sampleTime M (k + 1)))]
    refine ⟨hsub _ ?_, hsub _ ?_, ih (k + 1) (by omega) _ hw₁'⟩
    · rintro u (rfl | rfl | rfl)
      · linarith [hM k (by omega),
          dist_triangle u (γ (sampleTime M k)) (γ (sampleTime M (k + 1)))]
      all_goals linarith
    · rintro u (rfl | rfl | rfl)
      exacts [by linarith, by linarith, hnext]

variable {n : ℕ}

/-- The configuration without its last strand. -/
def Config.init {p : Fin (n + 1) → ℂ} (c : Config p) : Config fun i : Fin n => p i.castSucc where
  path i := c.path i.castSucc
  mem i := c.mem i.castSucc
  height_mem i := c.height_mem i.castSucc
  path_ne i j hij := c.path_ne i.castSucc j.castSucc fun e => hij (Fin.castSucc_inj.1 e)

/-- A strand along its chord extends to the vertical line. -/
theorem Config.extended_eq_of_range {q : Fin n → ℂ} (c : Config q) (j : Fin n)
    (h : range (c.path j) = segment ℝ ((q j, 0) : ℂ × ℝ) (q j, 1)) :
    c.extended j = verticalLines q j := by
  have hseg : segment ℝ ((q j, 0) : ℂ × ℝ) (q j, 1) = {x | x.1 = q j ∧ x.2 ∈ Icc 0 1} := by
    rw [← Prod.image_mk_segment_right]
    ext x
    rw [segment_eq_Icc zero_le_one]
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩, fun hx => ⟨x.2, hx.2, Prod.ext hx.1.symm rfl⟩⟩
  ext x
  rw [Config.extended, h, hseg]
  simp only [rays, verticalLines, mem_union, mem_ofPred_eq, mem_Icc]
  refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
  rcases le_total x.2 0 with h0 | h0
  · exact Or.inr ⟨hx, Or.inl h0⟩
  rcases le_total x.2 1 with h1 | h1
  exacts [Or.inl ⟨hx, h0, h1⟩, Or.inr ⟨hx, Or.inr h1⟩]

/-- A link homotopy of configurations whose strands other than the last start straight carries
the colouring of the vertical lines to polygons as near as wanted to the final strands, and the
last strand keeps its value; if the final strands are straight again, the value is the same. -/
theorem exists_near_hasValue {p : Fin (n + 1) → ℂ} {G : Type*} [Group G]
    {A : Fin n → Subgroup G} [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b)
    (hp : ∀ i : Fin n, p i.castSucc ∈ ball (0 : ℂ) 1)
    (C₀ : Colouring A (verticalLines fun i : Fin n => p i.castSucc)) (C : I → Config p)
    (hC : ∀ i, Continuous fun z : I × I => (C z.1).path i z.2)
    (hc : ∀ i : Fin n, range ((C 0).path i.castSucc) =
      segment ℝ ((p i.castSucc, 0) : ℂ × ℝ) (p i.castSucc, 1)) {ε : ℝ} (hε : 0 < ε) :
    (∃ d : Config fun i : Fin n => p i.castSucc,
      (∀ i, range (d.path i) ⊆ thickening ε (range ((C 1).path i.castSucc))) ∧
      HasValue A (fun i => p i.castSucc) C₀.value d.extended ((C 1).path (Fin.last n))
        (pathValue C₀.value _ _ ((C 0).path (Fin.last n)))) ∧
    ((∀ i : Fin n, range ((C 1).path i.castSucc) =
        segment ℝ ((p i.castSucc, 0) : ℂ × ℝ) (p i.castSucc, 1)) →
      pathValue C₀.value _ _ ((C 0).path (Fin.last n)) =
        pathValue C₀.value _ _ ((C 1).path (Fin.last n))) := by
  classical
  let q : Fin n → ℂ := fun i => p i.castSucc
  let z := p (Fin.last n)
  have hzq : ∀ j, z ≠ q j := fun j e =>
    (C 0).path_ne (Fin.last n) j.castSucc (Fin.castSucc_lt_last j).ne' 0 0 (by
      rw [Path.source, Path.source]
      exact Prod.ext e rfl)
  have hzC : ‖z‖ ≤ 1 := by simpa using ((C 0).mem (Fin.last n) 0).1
  -- the strands stay apart
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ, (∀ ij : Fin (n + 1) × Fin (n + 1), ij.1 ≠ ij.2 → ∀ t s s',
      δ ≤ dist ((C t).path ij.1 s) ((C t).path ij.2 s')) ∧ (0 : ℝ) < δ := by
    refine ((eventually_all.2 fun ij => ?_).and self_mem_nhdsWithin :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ ij : Fin (n + 1) × Fin (n + 1), _) ∧ δ ∈ Ioi 0).exists
    by_cases hij : ij.1 = ij.2
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hf : Continuous fun w : I × I × I =>
        dist ((C w.1).path ij.1 w.2.1) ((C w.1).path ij.2 w.2.2) :=
      ((hC ij.1).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
        ((hC ij.2).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    obtain ⟨w₀, -, hw₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds
      (dist_pos.2 ((C w₀.1).path_ne _ _ hij w₀.2.1 w₀.2.2)))] with d hd
    exact fun _ t s s' => hd.trans (hw₀ (mem_univ (t, s, s')))
  set η := min (δ / 12) (ε / 6) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hηδ : 12 * η ≤ δ := by linarith [min_le_left (δ / 12) (ε / 6)]
  have hηε : 6 * η ≤ ε := by linarith [min_le_right (δ / 12) (ε / 6)]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ (i : Fin (n + 1)) (z z' : I × I), dist z z' ≤ 1 / ((M : ℝ) + 1) →
      dist ((C z.1).path i z.2) ((C z'.1).path i z'.2) < η := by
    refine (eventually_all.2 fun i => ?_ : ∀ᶠ M : ℕ in atTop, ∀ i : Fin (n + 1), _).exists
    obtain ⟨ω, hω, hωd⟩ :=
      uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (hC i)) η hη
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hω)] with M hM
    exact fun z z' h => hωd (h.trans_lt hM)
  set τ : ℕ → I := sampleTime M
  have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ, sampleTime_val])
  have hτ1 : τ (M + 1) = 1 := Subtype.ext (by
    simp only [τ]
    rw [sampleTime_val le_rfl]
    push_cast
    exact div_self (by positivity))
  have hclose : ∀ k ≤ M, |(τ k : ℝ) - τ (k + 1)| ≤ 1 / ((M : ℝ) + 1) := fun k hk => by
    simp only [τ]
    rw [sampleTime_val (by omega), sampleTime_val (by omega), ← sub_div, abs_div,
      abs_of_pos (show (0 : ℝ) < M + 1 by positivity)]
    simp
  have htime : ∀ k ≤ M, ∀ i s, dist ((C (τ k)).path i s) ((C (τ (k + 1))).path i s) < η :=
    fun k hk i s => hM i (τ k, s) (τ (k + 1), s) (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact hclose k hk)
  -- polygons in general position
  have hpool : ∀ i : Fin n, ∃ (P : Finset (ℂ × ℝ)) (w : ℕ → ℕ → ℂ × ℝ), IsGeneric P ∧ 4 ≤ P.card ∧
      ((q i, 0) : ℂ × ℝ) ∈ P ∧ ((q i, 1) : ℂ × ℝ) ∈ P ∧
      (∀ k l, k ≤ M + 1 → 1 ≤ l → l ≤ M → w k l ∈ P ∧ w k l ∈ innerCylinder ∧
        dist (w k l) ((C (τ k)).path i.castSucc (τ l)) < η ∧ w k l ≠ (q i, 0) ∧
        w k l ≠ (q i, 1)) ∧
      ∀ k l k' l', k ≤ M + 1 → 1 ≤ l → l ≤ M → k' ≤ M + 1 → 1 ≤ l' → l' ≤ M →
        w k l = w k' l' → k = k' ∧ l = l' := by
    intro i
    obtain ⟨P₀, hP₀, h4, hA₀, hB₀⟩ := exists_base (q i)
    obtain ⟨v, P, hP, hPP, hinj, hv⟩ := hP₀.exists_extend h4
      (fun kl : Fin (M + 2) × Fin M =>
        ball ((C (τ kl.1)).path i.castSucc (τ (kl.2 + 1))) η ∩ innerCylinder)
      (fun _ => isOpen_ball.inter isOpen_innerCylinder)
      (fun _ => nonempty_ball_inter_inner ((C _).mem _ _) hη)
    let w : ℕ → ℕ → ℂ × ℝ := fun k l => if h : k ≤ M + 1 ∧ 1 ≤ l ∧ l ≤ M then
      v (⟨k, by omega⟩, ⟨l - 1, by omega⟩) else 0
    have hw : ∀ k l (h : k ≤ M + 1 ∧ 1 ≤ l ∧ l ≤ M),
        w k l = v (⟨k, by omega⟩, ⟨l - 1, by omega⟩) := fun k l h => dif_pos h
    refine ⟨P, w, hP, h4.trans (Finset.card_le_card hPP), hPP hA₀, hPP hB₀, fun k l hk h1 h2 => ?_,
      fun k l k' l' hk h1 h2 hk' h1' h2' e => ?_⟩
    · obtain ⟨⟨hb, hi'⟩, hmem, hnot⟩ := hv (⟨k, by omega⟩, ⟨l - 1, by omega⟩)
      rw [hw k l ⟨hk, h1, h2⟩]
      simp only [Nat.sub_add_cancel h1] at hb
      exact ⟨hmem, hi', hb, fun e => hnot (e ▸ hA₀), fun e => hnot (e ▸ hB₀)⟩
    · rw [hw k l ⟨hk, h1, h2⟩, hw k' l' ⟨hk', h1', h2'⟩] at e
      have := hinj e
      simp only [Prod.mk.injEq, Fin.mk.injEq] at this
      omega
  choose P w hP h4 hPA hPB hw hinj using hpool
  let u : ℕ → Fin n → List (ℂ × ℝ) := fun k i => sampleList (w i k) 1 M
  have humem : ∀ k ≤ M + 1, ∀ i, ∀ r ∈ u k i, r ∈ P i ∧ r ∈ innerCylinder ∧ r ≠ (q i, 0) ∧
      r ≠ (q i, 1) := fun k hk i r hr => by
    obtain ⟨l, h1, h2, rfl⟩ := mem_sampleList.1 hr
    obtain ⟨a1, a2, -, a3, a4⟩ := hw i k l hk h1 (by omega)
    exact ⟨a1, a2, a3, a4⟩
  have hund : ∀ k ≤ M + 1, ∀ i, (u k i).Nodup := fun k hk i =>
    nodup_sampleList fun a b ha ha' hb hb' e =>
      (hinj i k a k b hk ha (by omega) hk hb (by omega) e).2
  -- the sets around the strands at a time
  let N : ℕ → Fin n → Set (ℂ × ℝ) := fun k i =>
    thickening (5 * η) (range ((C (τ k)).path i.castSucc))
  have hball : ∀ k i t, ball ((C (τ k)).path i.castSucc t) (5 * η) ⊆ N k i := fun k i t r hr =>
    mem_thickening_iff.2 ⟨_, mem_range_self t, hr⟩
  have hNN : ∀ k i j, i ≠ j → Disjoint (N k i) (N k j) := fun k i j hij =>
    Set.disjoint_left.2 fun r hr hr' => by
      obtain ⟨_, ⟨s, rfl⟩, h1⟩ := mem_thickening_iff.1 hr
      obtain ⟨_, ⟨s', rfl⟩, h2⟩ := mem_thickening_iff.1 hr'
      have := hδ (i.castSucc, j.castSucc) (fun e => hij (Fin.castSucc_inj.1 e)) (τ k) s s'
      linarith [dist_triangle_left ((C (τ k)).path i.castSucc s) ((C (τ k)).path j.castSucc s') r]
  have hNlast : ∀ k i r, r ∈ N k i → ∀ s,
      7 * η ≤ dist r ((C (τ k)).path (Fin.last n) s) := fun k i r hr s => by
    obtain ⟨_, ⟨s', rfl⟩, h1⟩ := mem_thickening_iff.1 hr
    have := hδ (i.castSucc, Fin.last n) (Fin.castSucc_lt_last i).ne (τ k) s' s
    linarith [dist_triangle_left ((C (τ k)).path i.castSucc s')
      ((C (τ k)).path (Fin.last n) s) r]
  have hNγ : ∀ k ≤ M, ∀ i, Disjoint (N (k + 1) i) (range ((C (τ k)).path (Fin.last n))) :=
    fun k hk i => Set.disjoint_left.2 fun r hr ⟨s, hs⟩ => by
      have := hNlast (k + 1) i r hr s
      linarith [hs ▸ htime k hk (Fin.last n) s]
  have hpoly : ∀ k j, j ≤ M + 1 → (∀ i s, dist ((C (τ j)).path i s) ((C (τ k)).path i s) < 2 * η) →
      ∀ i, range (poly ((q i, 0) : ℂ × ℝ) (u j i) (q i, 1)) ⊆ N k i := by
    intro k j hj hjk i
    have := homotopicIn_poly (S := N k i) convex_cylinder ((C (τ j)).path i.castSucc) (η := η)
      (fun t r hr => hball k i t (mem_ball.2 (by
        linarith [mem_ball.1 hr.1, hjk i.castSucc t, dist_triangle r ((C (τ j)).path i.castSucc t)
          ((C (τ k)).path i.castSucc t)])))
      ((C (τ j)).mem _) (M := M) (fun s t h => hM _ (τ j, s) (τ j, t) (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact h)) (w i j)
      (fun l h1 h2 => ⟨innerCylinder_subset (hw i j l hj h1 h2).2.1, (hw i j l hj h1 h2).2.2.1⟩)
    rintro _ ⟨t, rfl⟩
    exact this.mem_right t
  -- where the strands are straight the polygons grow from the chords and shrink to them
  have hchord : ∀ k ≤ M + 1, ∀ i, range ((C (τ k)).path i.castSucc) =
      segment ℝ ((q i, 0) : ℂ × ℝ) (q i, 1) → ∀ {γ : Path ((z, 0) : ℂ × ℝ) (z, 1)} {g : G}
      {e : Config q},
      (ChainData e i A C₀.value γ g (N k i) [] → ∃ e' : Config q,
        ChainData e' i A C₀.value γ g (N k i) (u k i) ∧ ∀ j, j ≠ i → e'.path j = e.path j) ∧
      (ChainData e i A C₀.value γ g (N k i) (u k i) → ∃ e' : Config q,
        ChainData e' i A C₀.value γ g (N k i) [] ∧ ∀ j, j ≠ i → e'.path j = e.path j) := by
    intro k hk i hseg γ g e
    have hN' : N k i = thickening (5 * η) (segment ℝ ((q i, 0) : ℂ × ℝ) (q i, 1)) := by
      simp only [N, hseg]
    have hsub := self_subset_thickening (E := segment ℝ ((q i, 0) : ℂ × ℝ) (q i, 1))
      (show 0 < 5 * η by linarith)
    refine exists_grow_shrink hA (hP i) (h4 i) (hp i) ((convex_segment _ _).thickening _) hN'.ge
      (hsub (left_mem_segment ℝ _ _)) (hsub (right_mem_segment ℝ _ _)) (u k i) (fun r hr => ?_) ?_
      fun r hr => (humem k hk i r hr).2.1
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | rfl
      · exact ⟨hPA i, hsub (left_mem_segment ℝ _ _)⟩
      · refine ⟨(humem k hk i r hr).1, ?_⟩
        obtain ⟨l, h1', h2', rfl⟩ := mem_sampleList.1 hr
        have hd := (hw i k l hk h1' (by omega)).2.2.1
        refine mem_thickening_iff.2 ⟨(C (τ k)).path i.castSucc (τ l), ?_, hd.trans (by linarith)⟩
        rw [← hseg]
        exact mem_range_self _
      · exact ⟨hPB i, hsub (right_mem_segment ℝ _ _)⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append.2
        ⟨hund k hk i, List.nodup_singleton _,
        fun r hr r' hr' => List.mem_singleton.1 hr' ▸ (humem k hk i r hr).2.2.2⟩⟩
      simp only [List.mem_append, List.mem_singleton] at h
      exact h.elim (fun h => (humem k hk i _ h).2.2.1 rfl) (by simp)
  set g := pathValue C₀.value _ _ ((C 0).path (Fin.last n))
  -- at the start the polygons grow from the straight strands
  have start : ∃ d : Config q, (∀ i, d.path i = poly _ (u 0 i) _) ∧
      HasValue A q C₀.value d.extended ((C (τ 0)).path (Fin.last n)) g := by
    let d₀ := Config.straight q (fun i => ball_subset_closedBall (hp i))
      (fun i j e => Fin.castSucc_inj.1 (by
        by_contra hne
        exact (C 0).path_ne _ _ hne 0 0 (by
          rw [Path.source, Path.source]
          exact Prod.ext e rfl)))
    have hd₀ : ∀ i, d₀.path i = poly _ [] _ := fun i => Path.ext (funext fun t => by
      simp [d₀, Config.straight, poly, Path.segment_apply, AffineMap.lineMap_apply_module,
        ← add_mul])
    have hK : ∀ i, range (d₀.path i) = range ((C (τ 0)).path i.castSucc) := fun i => by
      rw [hd₀, hτ0, hc]
      exact Path.range_segment _ _
    have hX : d₀.extended = verticalLines q := funext fun j =>
      d₀.extended_eq_of_range j (by rw [hd₀]; exact Path.range_segment _ _)
    have hKN : ∀ i, range (d₀.path i) ⊆ N 0 i := fun i =>
      hK i ▸ self_subset_thickening (by linarith) _
    have hγ : ∀ t, (C (τ 0)).path (Fin.last n) t ∈ (⋃ j, verticalLines q j)ᶜ := by
      intro t ht
      obtain ⟨j, hj⟩ := mem_iUnion.1 ht
      have hr : (C (τ 0)).path (Fin.last n) t ∈ range (d₀.path j) :=
        ⟨⟨_, ((C (τ 0)).mem (Fin.last n) t).2⟩, Prod.ext (Eq.symm hj) rfl⟩
      obtain ⟨s, hs⟩ := hK j ▸ hr
      exact (C (τ 0)).path_ne _ _ (Fin.castSucc_lt_last j).ne' t s hs.symm
    obtain ⟨d, h1, -, h2⟩ := exists_change_all (u := fun _ => []) (v := u 0) (hNN 0)
      (fun i => Set.disjoint_left.2 fun r hr ⟨s, hs⟩ => by
        have := hNlast 0 i r hr s
        rw [← hs, dist_self] at this
        linarith)
      (fun i e he => (hchord 0 (by omega) i (by rw [hτ0]; exact hc i)).1 he)
      hd₀ hKN (g := g) (γ := (C (τ 0)).path (Fin.last n)) (c₀ := C₀.value)
      (by rw [hX, show g = pathValue C₀.value _ _ ((C (τ 0)).path (Fin.last n)) by rw [hτ0]]
          exact hasValue_self C₀ hγ)
    exact ⟨d, h1, h2⟩
  -- from one time to the next
  have stage : ∀ k ≤ M + 1, ∃ d : Config q, (∀ i, d.path i = poly _ (u k i) _) ∧
      HasValue A q C₀.value d.extended ((C (τ k)).path (Fin.last n)) g := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro hk
      obtain ⟨d, hd, hv⟩ := ih (by omega)
      obtain ⟨d', hd', hsub', hv'⟩ := exists_change_all (v := u (k + 1)) (hNN (k + 1))
        (hNγ k (by omega))
        (fun i e he => by
          refine exists_shift hA (hP i) (h4 i) (hp i) [] (u k i) (u (k + 1) i)
            rfl (ladder_sampleList ((C (τ (k + 1))).path i.castSucc) hη (hball (k + 1) i)
              (fun l hl => hM _ (τ (k + 1), τ l) (τ (k + 1), τ (l + 1)) (by
                rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq,
                  Real.dist_eq]
                exact hclose l hl))
              (fun l h1 h2 => ⟨by
                linarith [(hw i k l (by omega) h1 h2).2.2.1, htime k (by omega) i.castSucc (τ l),
                  dist_triangle (w i k l) ((C (τ k)).path i.castSucc (τ l))
                    ((C (τ (k + 1))).path i.castSucc (τ l))], by
                linarith [(hw i (k + 1) l hk h1 h2).2.2.1]⟩) M 0 (zero_add M) _ (by
                  show dist _ ((C (τ (k + 1))).path i.castSucc (τ 0)) < 2 * η
                  simp [hτ0, q, hη]))
            (fun r hr => ?_) ?_ (fun r hr => ?_) he
          · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hr
            rcases hr with rfl | (hr | hr) | rfl
            exacts [hPA i, (humem k (by omega) i r hr).1, (humem (k + 1) hk i r hr).1, hPB i]
          · have hne : ∀ r ∈ u k i, ∀ r' ∈ u (k + 1) i, r ≠ r' := by
              intro r hr r' hr' e
              obtain ⟨l, h1, h2, rfl⟩ := mem_sampleList.1 hr
              obtain ⟨l', h1', h2', rfl⟩ := mem_sampleList.1 hr'
              have := hinj i k l (k + 1) l' (by omega) h1 (by omega) hk h1' (by omega) e
              omega
            refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append.2 ⟨List.nodup_append.2
              ⟨hund k (by omega) i, hund (k + 1) hk i, hne⟩, List.nodup_singleton _,
              fun r hr r' hr' => List.mem_singleton.1 hr' ▸ (List.mem_append.1 hr).elim
                (fun h => (humem k (by omega) i r h).2.2.2)
                fun h => (humem (k + 1) hk i r h).2.2.2⟩⟩
            simp only [List.mem_append, List.mem_singleton, List.nil_append] at h
            exact h.elim (fun h => h.elim (fun h => (humem k (by omega) i _ h).2.2.1 rfl)
              fun h => (humem (k + 1) hk i _ h).2.2.1 rfl) (by simp)
          · simp only [List.mem_append, List.nil_append] at hr
            exact hr.elim (fun h => (humem k (by omega) i r h).2.1)
              fun h => (humem (k + 1) hk i r h).2.1)
        hd (fun i => hd i ▸ hpoly (k + 1) k (by omega) (fun j s =>
          (htime k (by omega) j s).trans (by linarith)) i) hv
      refine ⟨d', hd', hv'.of_homotopicIn (Path.HomotopicIn.of_segment fun s r hr hru => ?_)⟩
      -- the last strand moves near itself
      set zs := (C (τ (k + 1))).path (Fin.last n) s
      have hr' : r ∈ ball zs (2 * η) ∩ cylinder :=
        ((convex_ball zs (2 * η)).inter convex_cylinder).segment_subset
          ⟨mem_ball.2 ((htime k (by omega) (Fin.last n) s).trans (by linarith)), (C _).mem _ _⟩
          ⟨mem_ball_self (by linarith), (C _).mem _ _⟩ hr
      obtain ⟨j, hj⟩ := mem_iUnion.1 hru
      have hjN : r ∈ N (k + 1) j := by
        refine hsub' j ?_
        rcases hj with hj | hj
        · exact hj
        · rcases rays_inter_cylinder _ ⟨hj, hr'.2⟩ with rfl | rfl
          exacts [⟨0, (d'.path j).source⟩, ⟨1, (d'.path j).target⟩]
      have := hNlast (k + 1) j r hjN s
      linarith [mem_ball.1 hr'.1]
  obtain ⟨d, hd, hv⟩ := stage (M + 1) le_rfl
  rw [hτ1] at hv
  refine ⟨⟨d, fun i => ?_, hv⟩, fun hc' => ?_⟩
  · refine (hd i ▸ hpoly (M + 1) (M + 1) le_rfl (fun j s => by simp; linarith) i).trans ?_
    simp only [N, hτ1]
    exact thickening_mono (by linarith) _
  -- at the end the polygons shrink to the straight strands
  obtain ⟨d', hd', -, hv'⟩ := exists_change_all (v := fun _ => []) (hNN (M + 1))
    (fun i => Set.disjoint_left.2 fun r hr ⟨s, hs⟩ => by
      have := hNlast (M + 1) i r hr s
      rw [hτ1, hs, dist_self] at this
      linarith)
    (fun i e he => (hchord (M + 1) le_rfl i (by rw [hτ1]; exact hc' i)).2 he)
    hd (fun i => hd i ▸ hpoly (M + 1) (M + 1) le_rfl (fun j s => by simp; linarith) i) hv
  have hX : d'.extended = verticalLines q := funext fun j =>
    d'.extended_eq_of_range j (by rw [hd']; exact Path.range_segment _ _)
  rw [hX] at hv'
  exact (hv'.eq_pathValue hzC (fun j => mem_closedBall_zero_iff.1 (ball_subset_closedBall (hp j)))
    hzq).symm

/-- **The value of the last strand is a link-homotopy invariant.**  If two link-homotopic
configurations have straight strands other than the last, their last strands have the same value in
every colouring of the vertical lines. -/
theorem pathValue_eq_of_homotopic {p : Fin (n + 1) → ℂ} {G : Type*} [Group G]
    {A : Fin n → Subgroup G} [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b)
    (hp : ∀ i : Fin n, p i.castSucc ∈ ball (0 : ℂ) 1)
    (C₀ : Colouring A (verticalLines fun i : Fin n => p i.castSucc)) {c c' : Config p}
    (hc : ∀ i : Fin n, range (c.path i.castSucc) =
      segment ℝ ((p i.castSucc, 0) : ℂ × ℝ) (p i.castSucc, 1))
    (hc' : ∀ i : Fin n, range (c'.path i.castSucc) =
      segment ℝ ((p i.castSucc, 0) : ℂ × ℝ) (p i.castSucc, 1))
    (h : c.Homotopic c') :
    pathValue C₀.value _ _ (c.path (Fin.last n)) =
      pathValue C₀.value _ _ (c'.path (Fin.last n)) := by
  obtain ⟨C, hC, rfl, rfl⟩ := h.exists_family
  exact (exists_near_hasValue hA hp C₀ C hC hc one_pos).2 hc'

end LinkHomotopy

end
