/-
Lemmas only: induction over a part of the edge from the sutures across a reaching rim.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim

/-!
# Induction from the sutures across a reaching rim

For a sheet with a reaching rim a property of the points of one sign holds everywhere as soon as
it holds near the sutures, is locally constant off the rim and passes across the rim from the
side from which the sheet can be pushed: otherwise the points of the rim that it does not reach
would be a union of circles without a side joined to the sutures off them.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {φ : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A set that is locally all or nothing along a preconnected set contains all of it with one
point. -/
private theorem subset_of_locally_iff {C O : Set N} (hC : IsPreconnected C)
    (h : ∀ p ∈ C, ∀ᶠ q in 𝓝[C] p, (q ∈ O ↔ p ∈ O)) {y : N} (hy : y ∈ C) (hyO : y ∈ O) :
    C ⊆ O := by
  have := isPreconnected_iff_preconnectedSpace.1 hC
  have hloc : IsLocallyConstant fun p : C => (p : N) ∈ O :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      have := h p p.2
      rw [nhdsWithin_eq_map_subtype_coe p.2, eventually_map] at this
      exact this.mono fun q hq => propext hq
  exact fun q hq => (hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨q, hq⟩).mp hyO

/-- **Induction from the sutures across a reaching rim.** -/
theorem HasReachingRim.induction (hr : P.HasReachingRim φ) (hφ : P.IsSheet φ)
    (hE : ∀ x ∈ P.edge, (connectedComponentIn P.edge x ∩ P.sutures).Nonempty) {a : ℝ}
    (ha : a = 1 ∨ a = -1) {O : Set N}
    (hsut : ∀ z ∈ P.sutures, ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 ≤ a * P.sign y}] z, y ∈ O)
    (hoff : ∀ y ∈ P.edge, 0 ≤ a * P.sign y → y ∉ P.rim φ →
      ∀ᶠ z in 𝓝[{y ∈ P.edge | 0 ≤ a * P.sign y}] y, (z ∈ O ↔ y ∈ O))
    (hrim : ∀ x ∈ P.rim φ, 0 < a * P.sign x →
      (∃ᶠ y in 𝓝[{y ∈ P.edge | a * (φ y).im < 0}] x, y ∈ O) →
        ∀ᶠ y in 𝓝[{y ∈ P.edge | 0 ≤ a * P.sign y}] x, y ∈ O) :
    {y ∈ P.edge | 0 ≤ a * P.sign y} ⊆ O := by
  set V := {y ∈ P.edge | 0 ≤ a * P.sign y} with hV
  have hVc : IsClosed V := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const (P.continuous_sign.const_mul a))
  have hrimc : IsClosed (P.rim φ) :=
    P.isCompact_edge.isClosed.inter (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hpos : IsOpen {y | 0 < a * P.sign y} :=
    isOpen_lt continuous_const (P.continuous_sign.const_mul a)
  have hsuture : ∀ y ∈ P.edge, a * P.sign y = 0 → y ∈ P.sutures := fun y hy h =>
    ⟨hy, (mul_eq_zero.1 h).resolve_left (by rcases ha with rfl | rfl <;> norm_num)⟩
  -- next to a point of the rim the failing side is all in the set or all out of it
  have hbox : ∀ x ∈ P.rim φ, 0 < a * P.sign x → ∃ B, IsOpen B ∧ x ∈ B ∧
      (∀ p ∈ B, 0 < a * P.sign p) ∧
      ((∀ p ∈ B ∩ P.rim φ, ∀ᶠ y in 𝓝[V] p, y ∈ O) ∨
        ∀ p ∈ B ∩ P.rim φ, ¬∀ᶠ y in 𝓝[V] p, y ∈ O) := by
    intro x hx hxpos
    obtain ⟨B, hBo, hxB, hBU, hrimB, -, hside⟩ := hφ.exists_rimBox hx (hpos.mem_nhds hxpos)
    obtain ⟨hjoin, hcl⟩ := hside (-a) (by rcases ha with rfl | rfl <;> norm_num)
    set H := B ∩ {y ∈ P.edge | 0 < -a * (φ y).im} with hH
    have hHV : H ⊆ V := fun q hq => ⟨hq.2.1, (hBU hq.1 : (0 : ℝ) < a * P.sign q).le⟩
    have hHr : ∀ q ∈ H, q ∉ P.rim φ := fun q hq h => by
      have := hq.2.2
      rw [(hrimB q hq.1 hq.2.1).1 h, mul_zero] at this
      exact lt_irrefl _ this
    have hfreq : ∀ {R : N → Prop}, ∀ p ∈ B ∩ P.rim φ, (∀ q ∈ H, R q) →
        ∃ᶠ y in 𝓝[{y ∈ P.edge | a * (φ y).im < 0}] p, R y := fun p hp hR => by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.1 (hcl hp)).mono fun q hq =>
        ⟨hR q hq, hq.2.1, by linarith [hq.2.2]⟩
    refine ⟨B, hBo, hxB, fun p hp => hBU hp, ?_⟩
    by_cases hex : ∃ q ∈ H, q ∈ O
    · obtain ⟨q, hq, hqO⟩ := hex
      have hall : ∀ q' ∈ H, q' ∈ O := fun q' hq' => by
        obtain ⟨γ, hγ⟩ := hjoin q hq q' hq'
        exact subset_of_locally_iff (isPreconnected_range γ.continuous) (fun r hr' => by
          obtain ⟨t, rfl⟩ := hr'
          refine nhdsWithin_mono _ (fun z hz => ?_)
            (hoff _ (hHV (hγ t)).1 (hHV (hγ t)).2 (hHr _ (hγ t)))
          obtain ⟨t', rfl⟩ := hz
          exact hHV (hγ t')) ⟨0, γ.source⟩ hqO ⟨1, γ.target⟩
      exact .inl fun p hp => hrim p hp.2 (hBU hp.1) (hfreq p hp hall)
    · refine .inr fun p hp hev => hex ?_
      have h₁ : ∀ᶠ y in 𝓝 p, y ∈ V → y ∈ O := eventually_nhdsWithin_iff.1 hev
      obtain ⟨q, hq, hqH⟩ := ((mem_closure_iff_frequently.1 (hcl hp)).and_eventually h₁).exists
      exact ⟨q, hq, hqH (hHV hq)⟩
  -- the points of the rim that are not reached
  set W := {x ∈ P.rim φ ∩ V | ¬∀ᶠ y in 𝓝[V] x, y ∈ O} with hW
  have hev : ∀ {x}, (∀ᶠ y in 𝓝[V] x, y ∈ O) → ∀ᶠ p in 𝓝 x, ∀ᶠ y in 𝓝[V] p, y ∈ O :=
    fun h => (eventually_nhdsWithin_iff.1 h).eventually_nhds.mono fun p hp =>
      eventually_nhdsWithin_iff.2 hp
  have hWpos : ∀ x ∈ W, 0 < a * P.sign x := fun x hx =>
    lt_of_le_of_ne hx.1.2.2 fun h => hx.2 (hsut x (hsuture x hx.1.2.1 h.symm))
  have hWsub : W ⊆ P.rim φ := fun x hx => hx.1.1
  have hWc : IsClosed W := isClosed_iff_frequently.2 fun x hx => by
    have hxr : x ∈ P.rim φ := hrimc.closure_subset
      (mem_closure_iff_frequently.2 (hx.mono fun p hp => hp.1.1))
    have hxV : x ∈ V := hVc.closure_subset
      (mem_closure_iff_frequently.2 (hx.mono fun p hp => hp.1.2))
    refine ⟨⟨hxr, hxV⟩, fun h => ?_⟩
    obtain ⟨p, hp, hp'⟩ := (hx.and_eventually (hev h)).exists
    exact hp.2 hp'
  have hRc : IsClosed (P.rim φ \ W) := isClosed_iff_frequently.2 fun x hx => by
    refine ⟨hrimc.closure_subset (mem_closure_iff_frequently.2 (hx.mono fun p hp => hp.1)),
      fun hxW => ?_⟩
    obtain ⟨B, hBo, hxB, hBpos, hB⟩ := hbox x hxW.1.1 (hWpos x hxW)
    have hBn := hB.resolve_left fun h => hxW.2 (h x ⟨hxB, hxW.1.1⟩)
    obtain ⟨p, hp, hpB⟩ := (hx.and_eventually (hBo.mem_nhds hxB)).exists
    exact hp.2 ⟨⟨hp.1, hp.1.1, (hBpos p hpB).le⟩, hBn p ⟨hpB, hp.1⟩⟩
  -- off them the points near which all is in the set are open and closed
  have hclopen : ∀ p ∈ V, p ∉ W → ∀ᶠ q in 𝓝[V \ W] p,
      ((∀ᶠ y in 𝓝[V] q, y ∈ O) ↔ ∀ᶠ y in 𝓝[V] p, y ∈ O) := by
    intro p hp hpW
    by_cases hpr : p ∈ P.rim φ
    · have h : ∀ᶠ y in 𝓝[V] p, y ∈ O := by_contra fun h => hpW ⟨⟨hpr, hp⟩, h⟩
      exact eventually_nhdsWithin_of_eventually_nhds
        ((hev h).mono fun q hq => iff_of_true hq h)
    · have hloc := eventually_nhdsWithin_iff.1 (hoff p hp.1 hp.2 hpr)
      have hpo : (∀ᶠ y in 𝓝[V] p, y ∈ O) ↔ p ∈ O := by
        refine ⟨fun h => h.self_of_nhdsWithin hp, fun h => ?_⟩
        exact eventually_nhdsWithin_iff.2 (hloc.mono fun z hz hzV => (hz hzV).2 h)
      refine eventually_nhdsWithin_iff.2 (hloc.eventually_nhds.mono fun q hq hqV => ?_)
      rw [hpo, ← hq.self_of_nhds hqV.1]
      refine ⟨fun h => h.self_of_nhdsWithin hqV.1, fun h => ?_⟩
      exact eventually_nhdsWithin_iff.2
        (hq.mono fun z hz hzV => (hz hzV).2 ((hq.self_of_nhds hqV.1).1 h))
  have hempty : W = ∅ := by
    by_contra hne
    obtain ⟨x, hxW, hx⟩ := hr a ha W ⟨hWsub, hWc, hRc⟩ (nonempty_iff_ne_empty.2 hne) hWpos
    refine hxW.2 (hrim x hxW.1.1 (hWpos x hxW) ?_)
    obtain ⟨B, hBo, hxB, hBU, -, -, hside⟩ := hφ.exists_rimBox hxW.1.1 (U := univ) univ_mem
    have hne' : NeBot (𝓝[{y ∈ P.edge | a * (φ y).im < 0}] x) := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (closure_mono ?_
        ((hside (-a) (by rcases ha with rfl | rfl <;> norm_num)).2 ⟨hxB, hxW.1.1⟩))
      exact fun q hq => ⟨hq.2.1, by linarith [hq.2.2]⟩
    refine (hx.mono fun y hy => ?_).frequently
    obtain ⟨z, hz, γ, hγ⟩ := hy
    have hsub : range γ ⊆ V \ W := range_subset_iff.2 fun t => hγ t
    have := subset_of_locally_iff (O := {q | ∀ᶠ y in 𝓝[V] q, y ∈ O})
      (isPreconnected_range γ.continuous)
      (fun q hq => nhdsWithin_mono _ hsub (hclopen q (hsub hq).1 (hsub hq).2))
      ⟨1, γ.target⟩ (hsut z hz) ⟨0, γ.source⟩
    exact Eventually.self_of_nhdsWithin this (hsub ⟨0, γ.source⟩).1
  -- so they are all of the part
  intro y hy
  by_contra hyO
  have hcl : ∀ p ∈ V, ∀ᶠ q in 𝓝[V] p,
      ((∀ᶠ z in 𝓝[V] q, z ∈ O) ↔ ∀ᶠ z in 𝓝[V] p, z ∈ O) := fun p hp => by
    simpa [hempty] using hclopen p hp (by simp [hempty])
  set C := connectedComponentIn P.edge y
  set D := {q ∈ V | ¬∀ᶠ z in 𝓝[V] q, z ∈ O}
  have hDpos : ∀ q ∈ D, 0 < a * P.sign q := fun q hq =>
    lt_of_le_of_ne hq.1.2 fun h => hq.2 (hsut q (hsuture q hq.1.1 h.symm))
  have hloc : ∀ p ∈ C, ∀ᶠ q in 𝓝[C] p, (q ∈ D ↔ p ∈ D) := fun p hp => by
    have hCe : C ⊆ P.edge := connectedComponentIn_subset _ _
    by_cases hpV : p ∈ V
    · have h₁ := eventually_nhdsWithin_iff.1 (hcl p hpV)
      by_cases hpD : p ∈ D
      · refine eventually_nhdsWithin_iff.2 ((h₁.and (hpos.mem_nhds (hDpos p hpD))).mono
          fun q hq hqC => iff_of_true ⟨⟨hCe hqC, le_of_lt hq.2⟩, fun h => ?_⟩ hpD)
        exact hpD.2 ((hq.1 ⟨hCe hqC, le_of_lt hq.2⟩).1 h)
      · have hp' : ∀ᶠ z in 𝓝[V] p, z ∈ O := by_contra fun h => hpD ⟨hpV, h⟩
        exact eventually_nhdsWithin_of_eventually_nhds
          ((hev hp').mono fun q hq => iff_of_false (fun hqD => hqD.2 hq) hpD)
    · have hneg : ∀ᶠ q in 𝓝 p, a * P.sign q < 0 :=
        (isOpen_lt (P.continuous_sign.const_mul a) continuous_const).mem_nhds
          (not_le.1 fun h => hpV ⟨hCe hp, h⟩)
      exact eventually_nhdsWithin_of_eventually_nhds (hneg.mono fun q hq =>
        iff_of_false (fun hqD => (hDpos q hqD).not_gt hq) fun h => hpV h.1)
  have hyD : y ∈ D := ⟨hy, fun h => hyO (h.self_of_nhdsWithin hy)⟩
  obtain ⟨z, hzC, hz⟩ := hE y hy.1
  exact ((subset_of_locally_iff isPreconnected_connectedComponentIn hloc
    (mem_connectedComponentIn hy.1) hyD) hzC).2 (hsut z hz)

end Canon.Sutured.Piece
