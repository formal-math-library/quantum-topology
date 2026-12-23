/-
Circles and edges that make up a set of framed points with given stars.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Retime

/-!
# Sets of framed points made up of circles and edges

A set of oriented framed points with a compact set of points which is near each of its points, up
to finitely many of them, a framed strand through the point, and near the others a star of framed
arcs that end there, is made up of circles and edges.  The ends of the edges are the arcs of the
stars at the finitely many points.

## Main results

* `FurtherTheorems.SLnInjective.exists_isNet_of_star`: the circles and edges.
-/

open Set Filter Skein RibbonGraphB
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))}

/-- The arcs of the given stars at the points of `Q`. -/
abbrev Germs (s : ∀ p : Sigma.fst '' A, Star A p.1) (Q : Set (S × ℝ)) : Type _ :=
  Σ q : {p : Sigma.fst '' A // p.1 ∈ Q}, Fin (s q.1).num

section Velocity

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity depends on the points at the times near the given one only. -/
theorem curveVelocity_congr_nhdsWithin {F F' : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ}
    (h : ∀ᶠ r in 𝓝[s] t, (F r).proj = (F' r).proj) (ht : (F t).proj = (F' t).proj) :
    @Eq E (curveVelocity F s t) (curveVelocity F' s t) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) J (fun r => (F r).proj) s t =
      mfderivWithin 𝓘(ℝ, ℝ) J (fun r => (F' r).proj) s t :=
    Filter.EventuallyEq.mfderivWithin_eq h ht
  unfold curveVelocity
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h1

end Velocity

/-- The times near an end of an arc are near it among all times of the arc. -/
theorem Icc_endLo_endHi_mem_nhdsWithin {b : Bool} {ε : ℝ} (hε : 0 < ε) :
    Icc (endLo b ε) (endHi b ε) ∈ 𝓝[Icc 0 1] endTime b := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (endTime b) hε)] with t ht ht'
  rw [Metric.mem_ball, Real.dist_eq] at ht'
  exact mem_Icc_endLo_endHi ht ht'.le

/-- A time of an arc is an inner one or that of an end. -/
theorem mem_Ioo_or_eq_endTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, t = endTime b := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact Or.inr ⟨false, rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inl ⟨h0, h1⟩

variable [T2Space S]

/-- The ends of the pieces are the arcs of the stars at their ends. -/
theorem exists_germEquiv (s : ∀ p : Sigma.fst '' A, Star A p.1) {Q : Set (S × ℝ)} (hQ : Q.Finite)
    (hQA : Q ⊆ Sigma.fst '' A) {γ : pieces A Q → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hγ : ∀ C, IsPieceArc A Q C.1 (γ C)) :
    ∃ Γ : pieces A Q × Bool ≃ Germs s Q, ∀ x,
      (γ x.1 (endTime x.2)).proj = (Γ x).1.1 ∧ (s (Γ x).1.1).side (Γ x).2 = x.2 ∧
        IsGerm (s (Γ x).1.1) (Γ x).2 x.1 := by
  have hCQ : ∀ C : pieces A Q, Disjoint C.1 Q := fun C =>
    disjoint_left.2 fun x hx => (subset_of_mem_pieces C.2 hx).2
  have h1 : ∀ x : pieces A Q × Bool, ∃ g : Germs s Q,
      (γ x.1 (endTime x.2)).proj = g.1.1 ∧ (s g.1.1).side g.2 = x.2 ∧
        IsGerm (s g.1.1) g.2 x.1 := by
    intro x
    have hq := (hγ x.1).mem_end x.2
    obtain ⟨k, hk, hg⟩ := (hγ x.1).exists_isGerm (s ⟨_, hQA hq⟩) hQ x.1.2 (b := x.2) rfl
    exact ⟨⟨⟨⟨_, hQA hq⟩, hq⟩, k⟩, rfl, hk, hg⟩
  choose Γ h0 h2 h3 using h1
  refine ⟨Equiv.ofBijective Γ ⟨fun x y hxy => ?_, fun g => ?_⟩, fun x => ⟨h0 x, h2 x, h3 x⟩⟩
  · have hx := h3 x
    have hx2 := h2 x
    rw [hxy] at hx hx2
    exact Prod.ext (Subtype.ext (hx.unique (h3 y) x.1.2 y.1.2)) (hx2.symm.trans (h2 y))
  · obtain ⟨q, k⟩ := g
    obtain ⟨C, hC, hg⟩ := (s q.1).exists_isGerm hQ k
    set x : pieces A Q × Bool := (⟨C, hC⟩, (s q.1).side k) with hx
    have hq : (γ x.1 (endTime x.2)).proj = q.1 := hg.proj_end (hγ ⟨C, hC⟩) q.2 (hCQ ⟨C, hC⟩)
    refine ⟨x, ?_⟩
    have h4 := h0 x
    have h5 := h2 x
    have h6 := h3 x
    generalize Γ x = g at h4 h5 h6 ⊢
    obtain ⟨q', k'⟩ := g
    obtain rfl : q' = q := Subtype.ext (Subtype.ext (h4.symm.trans hq))
    exact congrArg (Sigma.mk q') (h6.eq_of_side_eq hg (hγ ⟨C, hC⟩) q'.2 (hCQ ⟨C, hC⟩) h5)

/-- **A set of framed points that is a strand near all of its points but finitely many is made up
of circles and edges**, whose ends are the arcs of the stars at these points. -/
theorem exists_isNet_of_star (hA : IsCompact (Sigma.fst '' A))
    (s : ∀ p : Sigma.fst '' A, Star A p.1) {V : Set (S × ℝ)} (hV : V.Finite)
    (hVA : V ⊆ Sigma.fst '' A) (hs : ∀ p, p.1 ∉ V → (s p).IsJoint) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (σ : Fin nE × Bool ≃ Germs s V), IsNet c e ∧ webFrames c e = A ∧
      ∀ x, (s (σ x).1.1).side (σ x).2 = x.2 ∧
        endFrame e x = (s (σ x).1.1).arm (σ x).2 (endTime x.2) ∧ ∃ r : ℝ, 0 < r ∧
          endVelocity e x = r • (show E × ℝ from
            curveVelocity ((s (σ x).1.1).arm (σ x).2) (Icc 0 1) (endTime x.2)) := by
  classical
  obtain ⟨Q, hQ, hVQ, hQA, hfin, harc⟩ := exists_finite_pieces hA (fun p hp => ⟨s ⟨p, hp⟩⟩) hV hVA
  have : Finite (pieces A Q) := hfin
  choose γ₀ hγ₀ using fun C : pieces A Q => harc C.1 C.2
  have hCQ : ∀ C : pieces A Q, Disjoint C.1 Q := fun C =>
    disjoint_left.2 fun x hx => (subset_of_mem_pieces C.2 hx).2
  obtain ⟨Γ, hΓ⟩ := exists_germEquiv s hQ hQA hγ₀
  choose γ hγ hγe using fun C : pieces A Q => (hγ₀ C).exists_eq_arm (hCQ C)
    (p := fun b => (Γ (C, b)).1.1) (fun b => (Γ (C, b)).1.2) (fun b => s (Γ (C, b)).1.1)
    (fun b => (Γ (C, b)).2) (fun b => (hΓ (C, b)).2.1) fun b => (hΓ (C, b)).2.2
  -- the arc at the other side of a joint
  let τ : Germs s Q → Germs s Q := fun g => if h : g.1.1.1 ∈ V then g else
    ⟨g.1, (Equiv.ofBijective _ (hs g.1.1 h).bijective).symm (!(s g.1.1).side g.2)⟩
  have hτV : ∀ g : Germs s Q, g.1.1.1 ∈ V → τ g = g := fun g h => dif_pos h
  have hτn : ∀ (g : Germs s Q) (h : g.1.1.1 ∉ V), τ g = ⟨g.1,
      (Equiv.ofBijective _ (hs g.1.1 h).bijective).symm (!(s g.1.1).side g.2)⟩ :=
    fun g h => dif_neg h
  have hτ1 : ∀ g, (τ g).1 = g.1 := fun g => by
    by_cases h : g.1.1.1 ∈ V
    · rw [hτV g h]
    · rw [hτn g h]
  have hτside : ∀ g : Germs s Q, g.1.1.1 ∉ V →
      (s (τ g).1.1).side (τ g).2 = !(s g.1.1).side g.2 := by
    intro g h
    rw [hτn g h]
    exact Equiv.ofBijective_apply_symm_apply _ (hs g.1.1 h).bijective _
  have hinj : ∀ g g' : Germs s Q, g.1.1.1 ∉ V → g.1 = g'.1 →
      (s g.1.1).side g.2 = (s g'.1.1).side g'.2 → g = g' := by
    rintro ⟨q, k⟩ ⟨q', k'⟩ h (rfl : q = q') h2
    exact congrArg (Sigma.mk q) ((hs q.1 h).bijective.1 h2)
  have hττ : ∀ g, τ (τ g) = g := fun g => by
    by_cases h : g.1.1.1 ∈ V
    · rw [hτV g h, hτV g h]
    · have h' : (τ g).1.1.1 ∉ V := by rwa [hτ1]
      refine hinj _ _ (by rwa [hτ1, hτ1]) ((hτ1 _).trans (hτ1 _)) ?_
      rw [hτside _ h', hτside _ h, Bool.not_not]
  let M : Matching (pieces A Q) := ⟨fun x => Γ.symm (τ (Γ x)), fun x => by simp [hττ]⟩
  have hM : ∀ x, Γ (M.mate x) = τ (Γ x) := fun x => Γ.apply_symm_apply _
  have hMV : ∀ x, M.mate x = x ↔ (Γ x).1.1.1 ∈ V := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      have h1 := hτside _ hn
      rw [← hM, h] at h1
      simp at h1
    · exact Γ.injective ((hM x).trans (hτV _ h))
  have hMside : ∀ x, M.mate x ≠ x → (M.mate x).2 = !x.2 := fun x hx => by
    rw [← (hΓ (M.mate x)).2.1, ← (hΓ x).2.1, hM]
    exact hτside _ fun h => hx ((hMV x).2 h)
  -- the point of an end
  have hend : ∀ x, (γ x.1 (endTime x.2)).proj = (Γ x).1.1 := fun x => by
    rw [(hγe x.1 x.2).1]
    have := (s (Γ x).1.1).proj_end (Γ x).2
    rwa [(hΓ x).2.1] at this
  have harm : ∀ g g' : Germs s Q, g.1 = g'.1 →
      (s g.1.1).arm g.2 (endTime ((s g.1.1).side g.2)) =
        (s g'.1.1).arm g'.2 (endTime ((s g'.1.1).side g'.2)) := by
    rintro ⟨q, k⟩ ⟨q', k'⟩ (rfl : q = q')
    exact (s q.1).arm_end k k'
  have hsm : ∀ g g' : Germs s Q, g.1 = g'.1 → g.1.1.1 ∉ V → (s g.1.1).side g.2 = true →
      (s g'.1.1).side g'.2 = false → ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t =>
        if t ≤ 0 then ((s g.1.1).arm g.2 (1 + t)).proj else ((s g'.1.1).arm g'.2 t).proj) 0 := by
    rintro ⟨q, k⟩ ⟨q', k'⟩ (rfl : q = q') hq
    exact (hs q.1 hq).smooth k k'
  have hJ : IsJoined M γ := by
    refine ⟨hMside, fun C => (hγ C).framed, fun C C' h => ?_, fun C C' h => ?_,
      fun C C' t ht t' ht' he => ?_⟩
    · have h1 := harm _ _ (hτ1 (Γ (C, true))).symm
      rw [← hM, h, (hΓ (C, true)).2.1, (hΓ (C', false)).2.1] at h1
      exact (hγe C true).1.trans (h1.trans (hγe C' false).1.symm)
    · have hV' : (Γ (C, true)).1.1.1 ∉ V := fun h1 => by
        rw [(hMV _).2 h1] at h
        simp at h
      have h1 : (Γ (C, true)).1 = (Γ (C', false)).1 := by rw [← h, hM, hτ1]
      refine (hsm _ _ h1 hV' (hΓ (C, true)).2.1 (hΓ (C', false)).2.1).congr_of_eventuallyEq ?_
      obtain ⟨ε, hε, -, h2⟩ := (hγe C true).2
      obtain ⟨ε', hε', -, h3⟩ := (hγe C' false).2
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε'] with t ht
      split_ifs with h4
      · exact h2 _ ⟨show 1 - ε ≤ 1 + t by linarith [ht.1], show 1 + t ≤ 1 by linarith⟩
      · exact h3 _ ⟨(not_le.1 h4).le, ht.2.le⟩
    · have hin : ∀ (C : pieces A Q) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → (γ C t).proj ∈ C.1 :=
        fun C t ht => (hγ C).image_eq.subset ⟨t, ht, rfl⟩
      rcases mem_Ioo_or_eq_endTime ht with h1 | ⟨b, rfl⟩ <;>
        rcases mem_Ioo_or_eq_endTime ht' with h2 | ⟨b', rfl⟩
      · have h3 := hin C t h1
        obtain rfl : C = C' := Subtype.ext (eq_of_mem_pieces C.2 C'.2 h3 (he ▸ hin C' t' h2))
        exact Or.inl ⟨rfl, (hγ C).injOn ht ht' he⟩
      · exact absurd (he ▸ (hγ C').mem_end b') (disjoint_left.1 (hCQ C) (hin C t h1))
      · exact absurd (he ▸ (hγ C).mem_end b) (disjoint_left.1 (hCQ C') (hin C' t' h2))
      · have h3 : (Γ (C, b)).1 = (Γ (C', b')).1 := Subtype.ext (Subtype.ext
          ((hend (C, b)).symm.trans (he.trans (hend (C', b')))))
        by_cases hV' : (Γ (C, b)).1.1.1 ∈ V
        · exact Or.inr ⟨b, b', rfl, rfl, Or.inr ⟨(hMV _).2 hV', (hMV _).2 (h3 ▸ hV')⟩⟩
        by_cases hb : b = b'
        · subst hb
          have h4 := Γ.injective (hinj _ _ hV' h3
            ((hΓ (C, b)).2.1.trans (hΓ (C', b)).2.1.symm))
          exact Or.inl ⟨congrArg Prod.fst h4, rfl⟩
        · refine Or.inr ⟨b, b', rfl, rfl, Or.inl (Γ.injective ?_)⟩
          rw [hM]
          refine hinj _ _ (by rwa [hτ1]) ((hτ1 _).trans h3) ?_
          rw [hτside _ hV', (hΓ (C, b)).2.1, (hΓ (C', b')).2.1]
          exact (Bool.eq_not.2 (Ne.symm hb)).symm
  obtain ⟨nC, nE, c, e, σ, hnet, hfr, hσ⟩ := hJ.exists_isNet
  have hvel : ∀ x : pieces A Q × Bool, @Eq (E × ℝ)
      (curveVelocity (γ x.1) (Icc 0 1) (endTime x.2))
      (curveVelocity ((s (Γ x).1.1).arm (Γ x).2) (Icc 0 1) (endTime x.2)) := by
    intro x
    obtain ⟨ε, hε, -, h1⟩ := (hγe x.1 x.2).2
    exact curveVelocity_congr_nhdsWithin
      (mem_of_superset (Icc_endLo_endHi_mem_nhdsWithin hε) fun t ht => h1 t ht)
      (h1 _ (endTime_mem_Icc_endLo_endHi hε.le))
  let ι : {g : Germs s Q // g.1.1.1 ∈ V} ≃ Germs s V :=
    ⟨fun g => ⟨⟨g.1.1.1, g.2⟩, g.1.2⟩, fun g => ⟨⟨⟨g.1.1, hVQ g.1.2⟩, g.2⟩, g.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨nC, nE, c, e, σ.trans ((Γ.subtypeEquiv hMV).trans ι), hnet, ?_, fun x => ?_⟩
  · rw [hfr]
    refine Subset.antisymm (iUnion_subset fun C => (hγ C).subset) fun x hx => ?_
    by_cases hxQ : x.1 ∈ Q
    · obtain ⟨k, t, ht, hxt⟩ := mem_iUnion.1
        (((s ⟨x.1, hQA hxQ⟩).near.self_of_nhds x rfl).1 hx)
      have hxp : x.1 = ((s ⟨x.1, hQA hxQ⟩).arm k t).proj := by
        obtain ⟨a, b, c, -, -, h⟩ := hxt
        exact congrArg Sigma.fst h
      obtain rfl := (s ⟨x.1, hQA hxQ⟩).eq_endTime k ht hxp.symm
      obtain ⟨y, hy⟩ := Γ.surjective ⟨⟨⟨x.1, hQA hxQ⟩, hxQ⟩, k⟩
      have h1 := (hγe y.1 y.2).1
      have h2 := hvel y
      have h3 := (hΓ y).2.1
      have h4 : framedPointsAt (γ y.1) (Icc 0 1) (endTime y.2) =
          framedPointsAt ((s (Γ y).1.1).arm (Γ y).2) (Icc 0 1) (endTime y.2) :=
        framedPointsAt_congr h1 one_pos (h2.trans (one_smul ℝ _).symm)
      rw [hy] at h3 h4
      rw [← h3] at h4
      refine mem_iUnion.2 ⟨y.1, _, endTime_mem_Icc _, h4.superset hxt⟩
    · have hxA : x.1 ∈ Sigma.fst '' A \ Q := ⟨⟨x, hx, rfl⟩, hxQ⟩
      exact mem_iUnion.2 ⟨⟨_, x.1, hxA, rfl⟩,
        (hγ ⟨_, x.1, hxA, rfl⟩).mem_framedPoints x hx (mem_connectedComponentIn hxA)⟩
  · obtain ⟨h1, h2, r, hr, h3⟩ := hσ x
    refine ⟨(hΓ (σ x).1).2.1.trans h1, ?_, r, hr, ?_⟩
    · rw [h2, ← h1]
      exact (hγe (σ x).1.1 (σ x).1.2).1
    · rw [h3, ← h1]
      exact congrArg (r • · : E × ℝ → E × ℝ) (hvel (σ x).1)

end FurtherTheorems.SLnInjective
