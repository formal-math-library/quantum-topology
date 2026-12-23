/-
The bifold of a foam is unique off its tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamJoined
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamShells
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Glued

/-!
# Bifolds of foams off the tetrahedral points

Two bifolds in normal coordinates along a foam and its Hopf links, except at the tetrahedral points,
which agree near the two ends are isomorphic off the tetrahedral points.  The isomorphism is a
homeomorphism which keeps these points.

## Main result

* `FoamBifolds.exists_isFoamMap_punctured`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ δ : ℝ} {ρ : ℝ → ℝ}
  {A A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)}
  {C : Set CylinderSpace} {x : CylinderSpace}

/-- The bifold `A` on the closed set `C` and the bifold `A'` off it are one bifold, if the two agree
at the frontier. -/
private theorem exists_glued_closed (hA : IsFoamAtlas A) (hA' : IsFoamAtlas A') (hC : IsClosed C)
    (h : ∀ p ∈ frontier C, A.IsIsoAt A' id p) :
    ∃ B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ), IsFoamAtlas B ∧
      (∀ p ∈ C, A.IsIsoAt B id p) ∧
        ∀ p, (p ∈ C → A.IsIsoAt A' id p) → A'.IsIsoAt B id p := by
  have hW : IsOpen {p | A.IsIsoAt A' id p} := isOpen_iff_eventually.2 fun p hp => hp.eventually
  have h1 {p} (hp : p ∈ C) : p ∈ interior C ∪ {p | A.IsIsoAt A' id p} :=
    or_iff_not_imp_left.2 fun h1 => h p (hC.frontier_eq ▸ ⟨hp, h1⟩)
  obtain ⟨B, hB, hB'⟩ := exists_glued (A := A) (A' := A') (isOpen_interior.union hW)
    (hC.isOpen_compl.union hW) (eq_univ_of_forall fun p => by
      by_cases hp : p ∈ C
      exacts [.inl (h1 hp), .inr (.inl hp)]) fun p hp => by
        obtain ⟨h2 | h2, h3 | h3⟩ := hp
        exacts [(h3 (interior_subset h2)).elim, h3, h2, h2]
  refine ⟨B, fun p hp hpT => ?_, fun p hp => hB p (h1 hp), fun p hp => hB' p ?_⟩
  · by_cases hpC : p ∈ C
    exacts [isConicalAt_of_isIsoAt_id (hB p (h1 hpC)) hp (hA p hp hpT),
      isConicalAt_of_isIsoAt_id (hB' p (.inl hpC)) hp (hA' p hp hpT)]
  · by_cases hpC : p ∈ C
    exacts [.inr (hp hpC), .inl hpC]

/-- Near one tetrahedral point the bifolds are made equal off this point. -/
private theorem exists_isFoamMap_near (hρ : IsBallPath F r₀ r₁ ρ) (hA : IsFoamAtlas A)
    (hA' : IsFoamAtlas A') (hx : x ∈ toCylinder '' F.tetrahedralPoints) {O : Set CylinderSpace}
    (hO : O ∈ 𝓝 x) :
    ∃ (h : CylinderSpace ≃ₜ CylinderSpace)
      (B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)),
        IsFoamMap F ρ h ∧ h x = x ∧ (∀ p ∉ O, h p = p ∧ A.IsIsoAt B id p) ∧
          (∀ p, A.IsIsoAt B h p) ∧ IsFoamAtlas B ∧ ∀ᶠ p in 𝓝[≠] x, B.IsIsoAt A' id p := by
  have hP := (StandardPosition.finite_tetrahedralPoints F).image toCylinder
  have hx1 : x.1 ∈ Ioo 0 1 := by
    obtain ⟨q, hq, rfl⟩ := hx
    exact hq.2.1
  obtain ⟨δ, hδ, hδx⟩ : ∃ δ > 0, x.1 ∈ Ioo δ (1 - δ) := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hx1.1 (sub_pos.2 hx1.2))
    exact ⟨δ, hδ, h.trans_le (min_le_left _ _), by linarith [h.trans_le (min_le_right _ _)]⟩
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hO (inter_mem
    (continuousAt_fst (isOpen_Ioo.mem_nhds hδx))
    ((hP.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
  obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := ⟨R / 2, by ring⟩
  have hr : 0 < r := by linarith
  have hb1 {p : CylinderSpace} (hp : dist p x < 2 * r) : p.1 ∈ Icc δ (1 - δ) :=
    Ioo_subset_Icc_self (hb hp).2.1
  have hT (q) (hq : q ∈ toCylinder '' F.tetrahedralPoints) (hqx : q ≠ x) : 2 * r ≤ dist q x :=
    not_lt.1 fun h => (hb h).2.2 ⟨hq, hqx⟩
  have hdist : Continuous fun p => dist p x := continuous_id.dist continuous_const
  have hint {α β : ℝ} {y : CylinderSpace} (hy : dist y x ∉ Icc α β) :
      y ∈ interior {p | dist p x ∉ Ioo α β} := by
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((isClosed_Icc.preimage hdist).isOpen_compl.mem_nhds hy) fun p hp h => ?_)
    exact hp (Ioo_subset_Icc_self h)
  -- the radii
  have hrk (k : ℕ) : 0 < r / 2 ^ k := by positivity
  have hrk' (k : ℕ) : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  have hrs (k : ℕ) : r / 2 ^ (k + 1) = r / 2 ^ k / 2 := by rw [pow_succ, div_mul_eq_div_div]
  -- first the bifolds are made equal near spheres
  have h1 (k : ℕ) := exists_joined (A := A) (A' := A')
    (C := {p | dist p x ∉ Ioo (3 / 4 * r / 2 ^ k) (5 / 4 * r / 2 ^ k)})
    (C' := {p | dist p x ∈ Icc (7 / 8 * r / 2 ^ k) (9 / 8 * r / 2 ^ k)}) hρ hA hA'
    (isOpen_Ioo.preimage hdist).isClosed_compl (isClosed_Icc.preimage hdist)
    (disjoint_left.2 fun p hp hp' => hp (by
      simp only [mem_ofPred_eq, mem_Icc, mem_Ioo, mul_div_assoc] at hp' ⊢
      constructor <;> linarith [hrk k])) hδ
    (fun p hp => hb1 (by
      have h := (not_not.1 hp).2
      rw [mul_div_assoc] at h
      linarith [hrk' k]))
    fun q hq => by
      refine hint fun h => ?_
      simp only [mem_Icc, mul_div_assoc] at h
      obtain h1 | h1 := eq_or_ne (toCylinder q) x
      · rw [h1, dist_self] at h
        linarith [hrk k]
      · linarith [hT _ ⟨q, hq, rfl⟩ h1, hrk' k]
  choose B hB hB' hBc using h1
  obtain ⟨h₁, A₁, h1, hx1, h2, h3, h4, h5, h6⟩ := exists_isFoamMap_shells (a := 3 / 4 * r)
    (d := 5 / 4 * r) hρ hA hx (by positivity) (by linarith) (by linarith) hδ
    (fun p hp => hb1 (by linarith)) (fun q hq h => by linarith [hT q hq h]) hBc hB
  have h7 {k : ℕ} {p} (hp : 7 / 8 * (r / 2 ^ k) ≤ dist p x) (hp' : dist p x ≤ 9 / 8 * (r / 2 ^ k)) :
      A₁.IsIsoAt A' id p := by
    refine (h6 k p ?_).trans (g := id) (isIsoAt_id_symm (hB' k p ?_))
    · simp only [mem_Ioo, mul_div_assoc, hrs]
      constructor <;> linarith [hrk k]
    · simpa only [mem_ofPred_eq, mem_Icc, mul_div_assoc] using ⟨hp, hp'⟩
  -- then between them
  have h8 (k : ℕ) := exists_glued_closed (A := A₁) (A' := A')
    (C := {p | dist p x ∉ Ioo (1 / 2 * r / 2 ^ k) (7 / 8 * r / 2 ^ k)}) h4 hA'
    (isOpen_Ioo.preimage hdist).isClosed_compl fun p hp => by
      have h8 : dist p x ∈ Icc (1 / 2 * r / 2 ^ k) (7 / 8 * r / 2 ^ k) :=
        by_contra fun h => hp.2 (hint h)
      have h9 : dist p x ∉ Ioo (1 / 2 * r / 2 ^ k) (7 / 8 * r / 2 ^ k) :=
        (isOpen_Ioo.preimage hdist).isClosed_compl.frontier_subset hp
      simp only [mem_Icc, mem_Ioo, not_and_or, not_lt, mul_div_assoc] at h8 h9
      obtain h9 | h9 := h9
      · refine h7 (k := k + 1) ?_ ?_ <;> rw [hrs] <;> linarith [hrk k]
      · exact h7 (k := k) (by linarith) (by linarith [hrk k])
  choose B₁ hB₁c hB₁ hB₁' using h8
  obtain ⟨h₂, A₂, i1, hx2, i2, i3, i4, i5, i6⟩ := exists_isFoamMap_shells (a := 1 / 2 * r)
    (d := 7 / 8 * r) hρ h4 hx (by positivity) (by linarith) (by linarith) hδ
    (fun p hp => hb1 (by linarith)) (fun q hq h => by linarith [hT q hq h]) hB₁c hB₁
  refine ⟨h₁.trans h₂, A₂, h1.trans i1, (congrArg h₂ hx1).trans hx2, fun p hp => ?_,
    fun p => (h3 p).trans (i3 _), i4, ?_⟩
  · have h8 : 2 * r ≤ dist p x := not_lt.1 fun h => hp (hb h).1
    exact ⟨(congrArg h₂ (h2 p (by linarith))).trans (i2 p (by linarith)),
      (h5 p (by linarith)).trans (g := id) (i5 p (by linarith))⟩
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), self_mem_nhdsWithin]
      with p hp hpx
    obtain ⟨k, hk⟩ := exists_shell (a := 1 / 2 * r) (d := 7 / 8 * r) (by linarith)
      (dist_pos.2 hpx) (hp.trans_eq (by ring))
    refine (i6 k p hk).trans (g := id) (isIsoAt_id_symm (hB₁' k p fun h => ?_))
    simp only [mem_Ioo, mem_ofPred_eq, not_and_or, not_lt, mul_div_assoc, hrs] at hk h
    obtain h | h := h
    · refine h7 (k := k + 1) ?_ ?_ <;> rw [hrs] <;> linarith [hrk k]
    · exact h7 (k := k) (by linarith) (by linarith [hrk k])

/-- Near some of the tetrahedral points the bifolds are made equal off these points. -/
private theorem exists_isFoamMap_near_of_finite (hρ : IsBallPath F r₀ r₁ ρ) (hA : IsFoamAtlas A)
    (hA' : IsFoamAtlas A') {O : Set CylinderSpace} (hO : IsOpen O) {P : Set CylinderSpace}
    (hP : P.Finite) (hPT : P ⊆ toCylinder '' F.tetrahedralPoints) (hPO : P ⊆ O) :
    ∃ (h : CylinderSpace ≃ₜ CylinderSpace)
      (B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)),
        IsFoamMap F ρ h ∧ (∀ p ∈ P, h p = p) ∧ (∀ p ∉ O, h p = p ∧ A.IsIsoAt B id p) ∧
          (∀ p, A.IsIsoAt B h p) ∧ IsFoamAtlas B ∧ ∀ x ∈ P, ∀ᶠ p in 𝓝[≠] x, B.IsIsoAt A' id p := by
  induction P, hP using Set.Finite.induction_on generalizing O with
  | empty =>
    exact ⟨.refl _, A, ⟨fun _ _ => rfl, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, fun p _ =>
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph p⟩, nofun, fun p _ => ⟨rfl, .refl A p⟩,
      fun p => .refl A p, hA, nofun⟩
  | @insert x P hx hP ih =>
    obtain ⟨U, V, hU, hV, hPU, hxV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hP.isCompact
      (isCompact_singleton (x := x)) (disjoint_singleton_right.2 hx)
    have hxV : x ∈ V := hxV rfl
    obtain ⟨h, B, h1, h2, h3, h4, h5, h6⟩ := ih (hO.inter hU) (fun q hq => hPT (.inr hq))
      fun q hq => ⟨hPO (.inr hq), hPU hq⟩
    obtain ⟨h', B', i1, i2, i3, i4, i5, i6⟩ := exists_isFoamMap_near hρ h5 hA' (hPT (.inl rfl))
      (inter_mem (hO.mem_nhds (hPO (.inl rfl))) (hV.mem_nhds hxV))
    refine ⟨h.trans h', B', h1.trans i1, ?_, fun p hp => ?_, fun p => (h4 p).trans (i4 _), i5, ?_⟩
    · rintro p (rfl | hp)
      · exact (congrArg h' (h3 p fun h => disjoint_left.1 hUV h.2 hxV).1).trans i2
      · exact (congrArg h' (h2 p hp)).trans (i3 p fun h => disjoint_left.1 hUV (hPU hp) h.2).1
    · obtain ⟨h7, h8⟩ := h3 p fun h => hp h.1
      obtain ⟨h9, h10⟩ := i3 p fun h => hp h.1
      exact ⟨(congrArg h' h7).trans h9, h8.trans (g := id) h10⟩
    · rintro y (rfl | hy)
      · exact i6
      · filter_upwards [h6 y hy, nhdsWithin_le_nhds (hU.mem_nhds (hPU hy))] with p h7 h8
        exact (isIsoAt_id_symm (i3 p fun h => disjoint_left.1 hUV h8 h.2).2).trans (g := id) h7

/-- **The bifold of a foam is unique off the tetrahedral points.**  Two bifolds in normal
coordinates there which agree near the two ends are isomorphic off these points. -/
theorem exists_isFoamMap_punctured (hρ : IsBallPath F r₀ r₁ ρ) (hA : IsFoamAtlas A)
    (hA' : IsFoamAtlas A') (hδ : 0 < δ)
    (hAA' : ∀ p : CylinderSpace, p.1 < δ ∨ 1 - δ < p.1 → A.IsIsoAt A' id p) :
    ∃ h : CylinderSpace ≃ₜ CylinderSpace, IsFoamMap F ρ h ∧
      ∀ p, (p ∈ toCylinder '' F.tetrahedralPoints → h p = p) ∧
        (p ∉ toCylinder '' F.tetrahedralPoints → A.IsIsoAt A' h p) := by
  set P := toCylinder '' F.tetrahedralPoints
  have hP : P.Finite := (StandardPosition.finite_tetrahedralPoints F).image toCylinder
  obtain ⟨ε, hε, hεP⟩ := exists_forall_mem_Icc F
  set η := min δ ε / 2
  have hη : 0 < η := half_pos (lt_min hδ hε)
  have hηδ : η < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hηε : η < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  have hends : IsClosed {p : CylinderSpace | p.1 ≤ η ∨ 1 - η ≤ p.1} :=
    (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)
  obtain ⟨h₁, B, h1, h2, h3, h4, h5, h6⟩ := exists_isFoamMap_near_of_finite hρ hA hA'
    hends.isOpen_compl hP subset_rfl (by
      rintro _ ⟨q, hq, rfl⟩ h
      obtain ⟨h1, h2⟩ := hεP q hq
      exact h.elim (fun h => by linarith [show q.1 ≤ η from h]) fun h => by
        linarith [show 1 - η ≤ q.1 from h])
  -- the bifolds agree near the tetrahedral points and the ends
  have hW : IsOpen {p | B.IsIsoAt A' id p} := isOpen_iff_eventually.2 fun p hp => hp.eventually
  obtain ⟨L, hL, hPL, hLW⟩ := exists_compact_between (U := P ∪ {p | B.IsIsoAt A' id p}) hP.isCompact
    (isOpen_iff_mem_nhds.2 fun p hp => by
      by_cases hpP : p ∈ P
      · filter_upwards [eventually_nhdsWithin_iff.1 (h6 p hpP)] with q hq
        obtain rfl | hqp := eq_or_ne q p
        exacts [.inl hpP, .inr (hq hqp)]
      · exact mem_of_superset (hW.mem_nhds (hp.resolve_left hpP)) subset_union_right)
    subset_union_left
  set C := L ∪ {p : CylinderSpace | p.1 ≤ η ∨ 1 - η ≤ p.1}
  have hC : IsClosed C := hL.isClosed.union hends
  have hCW {p} (hp : p ∈ C) (hpP : p ∉ P) : B.IsIsoAt A' id p := by
    obtain hp | hp := hp
    · exact (hLW hp).resolve_left hpP
    · exact (isIsoAt_id_symm (h3 p (not_not.2 hp)).2).trans (g := id) (hAA' p (hp.imp
        (fun h => h.trans_lt hηδ) fun h => by linarith))
  obtain ⟨B', hB'c, hB', hB''⟩ := exists_glued_closed h5 hA' hC fun p hp =>
    hCW (hC.frontier_subset hp) fun h => hp.2 (interior_mono subset_union_left (hPL h))
  obtain ⟨h₂, i1, i2, i3⟩ := exists_isFoamMap hρ (fun p hp => h5 p hp.1 fun h => hp.2
    (.inl (interior_subset (hPL h)))) (fun p hp => hB'c p hp.1 fun h => hp.2
      (.inl (interior_subset (hPL h)))) hC hB' hη (fun p hp => by
        simp only [C, mem_union, mem_ofPred_eq, not_or, not_le] at hp
        exact ⟨hp.2.1.le, hp.2.2.le⟩) fun q hq => .inl (interior_subset (hPL
          ⟨q, hq, (cylinderMap_true q).symm⟩))
  refine ⟨h₁.trans h₂, h1.trans i1, fun p => ⟨fun hp => (congrArg h₂ (h2 p hp)).trans
    (i2 p (.inl (interior_subset (hPL hp)))), fun hp => (h4 p).trans ?_⟩⟩
  have h7 : h₁ p ∉ P := fun h => hp (h₁.injective (h2 _ h) ▸ h)
  refine (i3 (h₁ p)).trans (g := id) (isIsoAt_id_symm (hB'' _ fun h => hCW h ?_))
  intro h
  have h8 := i2 _ (.inl (interior_subset (hPL h)))
  exact h7 (h₂.injective h8 ▸ h)

end FoamBifolds
