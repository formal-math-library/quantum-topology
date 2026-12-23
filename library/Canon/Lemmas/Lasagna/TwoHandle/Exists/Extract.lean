/-
A filling transverse to the cocores consists near them of sheets.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Exists.LocalSheet

/-!
# The sheets of a transverse filling

A filling transverse to the cocores crosses them in finitely many points, and near the cocores
its surface is one sheet at each of them and its balls are away; the signs of the crossings give
the numbers of strands.

## Main results

* `Lasagna.HandleChart.exists_isSheets`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- Finitely many signed points over the handles are the strands of some numbers of copies. -/
theorem exists_strand_equiv {P : Type} [Finite P] (i : P → Fin m) (d : P → ℝ)
    (hd : ∀ p, d p = 1 ∨ d p = -1) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (e : Strand k ≃ P),
      (∀ a, i (e a) = a.1) ∧ ∀ a, d (e a) = a.direction := by
  classical
  let Pp : Fin m → Type := fun l => {p : P // i p = l ∧ d p = 1}
  let Pn : Fin m → Type := fun l => {p : P // i p = l ∧ d p = -1}
  let k : (Fin m → ℕ) × (Fin m → ℕ) := (fun l => Nat.card (Pp l), fun l => Nat.card (Pn l))
  let F : Strand k → P := fun a =>
    Sum.elim (fun j => ((Finite.equivFin (Pp a.1)).symm j).1)
      (fun j => ((Finite.equivFin (Pn a.1)).symm j).1) a.2
  have hF : ∀ a, i (F a) = a.1 ∧ d (F a) = a.direction := by
    rintro ⟨l, j | j⟩
    · exact ((Finite.equivFin (Pp l)).symm j).2
    · exact ((Finite.equivFin (Pn l)).symm j).2
  have hbij : Bijective F := by
    refine ⟨fun a b e => ?_, fun p => ?_⟩
    · have h1 : a.1 = b.1 := by rw [← (hF a).1, ← (hF b).1, e]
      have h2 : a.direction = b.direction := by rw [← (hF a).2, ← (hF b).2, e]
      obtain ⟨l, ja⟩ := a
      obtain ⟨l', jb⟩ := b
      obtain rfl : l = l' := h1
      rcases ja with j | j <;> rcases jb with j' | j'
      · obtain rfl : j = j' := (Finite.equivFin (Pp l)).symm.injective (Subtype.ext e)
        rfl
      · simp [Strand.direction] at h2
        linarith
      · simp [Strand.direction] at h2
        linarith
      · obtain rfl : j = j' := (Finite.equivFin (Pn l)).symm.injective (Subtype.ext e)
        rfl
    · rcases hd p with h | h
      · refine ⟨⟨i p, .inl (Finite.equivFin (Pp (i p)) ⟨p, rfl, h⟩)⟩, ?_⟩
        simp [F]
      · refine ⟨⟨i p, .inr (Finite.equivFin (Pn (i p)) ⟨p, rfl, h⟩)⟩, ?_⟩
        simp [F]
  exact ⟨k, Equiv.ofBijective F hbij, fun a => (hF a).1, fun a => (hF a).2⟩

/-- A compact subset of a product that misses the slice over a point misses the nearby slices. -/
theorem eventually_slice_notMem {C : Set (ℂ × ℂ)} (hC : IsCompact C)
    (h : ∀ x : ℂ, ((0 : ℂ), x) ∉ C) : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x : ℂ, (w, x) ∉ C := by
  have h0 : (0 : ℂ) ∉ Prod.fst '' C := by
    rintro ⟨⟨w, x⟩, hq, rfl : w = 0⟩
    exact h x hq
  filter_upwards [(hC.image continuous_fst).isClosed.isOpen_compl.mem_nhds h0] with w hw x hx
  exact hw ⟨_, hx, rfl⟩

namespace HandleChart

variable (H : HandleChart o g η T)

/-- **A transverse filling has sheets near the cocores**, and balls away from them. -/
theorem exists_isSheets (hm : IsHandleMaps o T g η)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    (hT : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (ε : ℝ) (z : Strand k → ℂ → ℂ)
      (ν : Strand k → ℂ → ℂ × ℂ), H.IsSheets ε F.surface z ν ∧
        ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image := by
  classical
  obtain ⟨K, hK, hKi, hSK, hBK⟩ := F.exists_compact_interior
  obtain ⟨r, hr, -, -, hrad⟩ := H.exists_radius hm hK hKi (r₀ := 0) one_pos
  have hnb : ∀ i (x : ℂ), ‖x‖ < 1 → ∀ j, H i (0, x) ∉ (F.ball j).image := fun i x hx j hb =>
    disjoint_left.1 (hT.1 j) hb (mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩)
  have hbd : ∀ i (x : ℂ), ‖x‖ < 1 → H i (0, x) ∉ F.surface.boundary := fun i x hx hb => by
    rw [F.boundary_eq', OrientedFramedLink.carrier_empty, empty_union] at hb
    obtain ⟨j, p, -, hp⟩ := mem_iUnion.1 hb
    exact hnb i x hx j (hp ▸ mem_image_of_mem _ (sphere_subset_closedBall p.2))
  let P : Set (Fin m × ℂ) := {p | ‖p.2‖ < 1 ∧ H p.1 (0, p.2) ∈ F.surface.carrier}
  choose! ε δ d z ν hsheet using fun (p : Fin m × ℂ) (hp : p ∈ P) =>
    H.exists_isSheetAt hT p.1 hp.1 hp.2 (hbd p.1 p.2 hp.1)
  -- the boxes
  let Q : Set (ℂ × ℂ) := closedBall (0 : ℂ) (1 / 2) ×ˢ closedBall (0 : ℂ) r
  have hQd : Q ⊆ handleDomain := prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball hr.2)
  have hpre : ∀ i (c : Set W), IsClosed c → IsCompact (Q ∩ H i ⁻¹' c) := fun i c hc => by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      ?_ inter_subset_left
    exact ContinuousOn.preimage_isClosed_of_isClosed (fun q hq =>
      (H.isLocalDiffeomorphAt' i q (hQd hq)).contMDiffAt.continuousAt.continuousWithinAt)
      (isClosed_closedBall.prod isClosed_closedBall) hc
  have hSc : IsClosed F.surface.carrier := by
    obtain ⟨X, _, _, _, _, _, oX, i, ν', hi, -, -, -, -, -, hc, -, -, -⟩ :=
      F.surface.exists_parametrization'
    exact hc ▸ (isCompact_range hi.continuous).isClosed
  have hsmall : ∀ {w : ℂ}, ‖w‖ < 1 / 2 → ∀ i (x : ℂ), ‖x‖ < 1 → H i (w, x) ∈ K → (w, x) ∈ Q :=
    fun {w} hw i x hx hxK => by
    have hdm : (w, x) ∈ handleDomain :=
      ⟨mem_ball_zero_iff.2 (hw.trans (by norm_num)), mem_ball_zero_iff.2 hx⟩
    rcases hrad i _ hdm hxK with h | h
    · exact ⟨mem_closedBall_zero_iff.2 hw.le, mem_closedBall_zero_iff.2 h.le⟩
    · simp only at h
      linarith [hr.2]
  -- finitely many crossings
  have hfin : P.Finite := by
    have hsl : ∀ i, {x : ℂ | (i, x) ∈ P}.Finite := fun i => by
      set s := {x : ℂ | (i, x) ∈ P}
      have hs : IsCompact s := by
        have e : s = (fun x : ℂ => ((0 : ℂ), x)) ⁻¹' (Q ∩ H i ⁻¹' F.surface.carrier) := by
          ext x
          refine ⟨fun hx => ⟨hsmall (by simp) i x hx.1 (hSK hx.2), hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
          exact (mem_closedBall_zero_iff.1 hx.1.2).trans_lt hr.2
        rw [e]
        refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
          ((hpre i _ hSc).isClosed.preimage (continuous_const.prodMk continuous_id)) fun x hx => ?_
        exact hx.1.2
      obtain ⟨t, hts, htc⟩ := hs.elim_nhds_subcover (fun x => ball x (δ (i, x)))
        fun x hx => ball_mem_nhds x (hsheet _ hx).pos.2
      refine t.finite_toSet.subset fun y hy => ?_
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (htc hy)
      have := ((hsheet _ (hts x hxt)).carrier_iff 0 (mem_ball_self (hsheet _ (hts x hxt)).pos.1)
        y hyx).1 hy.2
      rw [this, (hsheet _ (hts x hxt)).apply_zero]
      exact hxt
    refine (Set.toFinite (univ : Set (Fin m))).biUnion (t := fun i => Prod.mk i '' {x | (i, x) ∈ P})
      (fun i _ => (hsl i).image _) |>.subset fun p hp => ?_
    exact mem_iUnion₂.2 ⟨p.1, mem_univ _, p.2, hp, rfl⟩
  have : Finite P := hfin.to_subtype
  obtain ⟨k, e, he₁, he₂⟩ := exists_strand_equiv (fun p : P => p.1.1) (fun p : P => d p.1)
    fun p => (hsheet _ p.2).sign
  have hs : ∀ a : Strand k, H.IsSheetAt a.1 F.surface (e a).1.2 (ε (e a).1) (δ (e a).1)
      a.direction (z (e a).1) (ν (e a).1) := fun a => by
    have h := hsheet _ (e a).2
    rwa [he₁ a, he₂ a] at h
  -- the conditions on the radius
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a, w ∈ ball (0 : ℂ) (ε (e a).1) :=
    eventually_all.2 fun a => ball_mem_nhds _ (hs a).pos.1
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a b : Strand k, a.1 = b.1 → z (e a).1 w = z (e b).1 w → a = b :=
    eventually_all.2 fun a => eventually_all.2 fun b => by
      by_cases hab : a.1 = b.1 ∧ a ≠ b
      · have hne : z (e a).1 0 ≠ z (e b).1 0 := by
          rw [(hs a).apply_zero, (hs b).apply_zero]
          exact fun h => hab.2 (e.injective (Subtype.ext (Prod.ext
            ((he₁ a).trans (hab.1.trans (he₁ b).symm)) h)))
        have hc := fun c => ((hs c).contDiffOn.continuousOn.continuousAt
          (ball_mem_nhds _ (hs c).pos.1))
        filter_upwards [((hc a).sub (hc b)).eventually_ne (sub_ne_zero.2 hne)] with w hw _ h
        exact absurd (sub_eq_zero.2 h) hw
      · exact Eventually.of_forall fun w hab' _ => by_contra fun hne => hab ⟨hab', hne⟩
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i, ∀ x : ℂ,
      (w, x) ∉ (Q ∩ H i ⁻¹' F.surface.carrier) \ ⋃ (a : Strand k) (_ : a.1 = i),
        ball (0 : ℂ) (ε (e a).1) ×ˢ ball (e a).1.2 (δ (e a).1) :=
    eventually_all.2 fun i => eventually_slice_notMem
      ((hpre i _ hSc).diff (isOpen_iUnion fun a => isOpen_iUnion fun _ =>
        isOpen_ball.prod isOpen_ball)) fun x hx => by
      obtain ⟨p, hp⟩ : ∃ p : P, p.1 = (i, x) :=
        ⟨⟨(i, x), (mem_closedBall_zero_iff.1 hx.1.1.2).trans_lt hr.2, hx.1.2⟩, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective p
      refine hx.2 (mem_iUnion₂.2 ⟨a, ?_, mem_ball_self (hs a).pos.1, ?_⟩)
      · exact (he₁ a).symm.trans (congrArg Prod.fst hp)
      · rw [show x = (e a).1.2 from (congrArg Prod.snd hp).symm]
        exact mem_ball_self (hs a).pos.2
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j i, ∀ x : ℂ, (w, x) ∉ Q ∩ H i ⁻¹' (F.ball j).image :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_slice_notMem
      (hpre i _ (F.ball j).isCompact_image.isClosed) fun x hx =>
        hnb i x ((mem_closedBall_zero_iff.1 hx.1.2).trans_lt hr.2) j hx.2
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 ((((h1.and h2).and h3).and h4).and
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
  set ρ := min ε₀ 1
  have hmem : ∀ w ∈ ball (0 : ℂ) ρ, dist w 0 < ε₀ := fun w hw =>
    (mem_ball.1 hw).trans_le (min_le_left _ _)
  have hsub : ∀ a, ball (0 : ℂ) ρ ⊆ ball 0 (ε (e a).1) := fun a w hw =>
    (hball (hmem w hw)).1.1.1.1 a
  refine ⟨k, ρ, fun a => z (e a).1, fun a => ν (e a).1,
    ⟨lt_min hε₀ one_pos, min_le_right _ _, fun a => (hs a).contDiffOn.mono (hsub a),
      fun a => (hs a).contDiffOn_field.mono (hsub a),
      fun a w hw => mem_ball_zero_iff.1 ((hs a).ball_subset.2 ((hs a).mem_ball w (hsub a hw))),
      fun a b w hw => (hball (hmem w hw)).1.1.1.2 a b,
      fun a w hw => (hs a).field_ne w (hsub a hw),
      fun i w hw x hx => ⟨fun hc => ?_, ?_⟩,
      fun a w hw => (hs a).frames_iff w (hsub a hw),
      fun a w hw => (hs a).normal_iff w (hsub a hw)⟩, fun j i q hq hqb => ?_⟩
  · have hQ := hsmall (mem_ball_zero_iff.1 (hball (hmem w hw)).2) i x hx (hSK hc)
    have := (hball (hmem w hw)).1.1.2 i x
    rw [Set.mem_sdiff, not_and, not_not] at this
    obtain ⟨a, ha, hwa, hxa⟩ := mem_iUnion₂.1 (this ⟨hQ, hc⟩)
    exact ⟨a, ha, (((hs a).carrier_iff w hwa x hxa).1 (by rw [ha]; exact hc)).symm⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ((hs a).carrier_iff w (hsub a hw) _ ((hs a).mem_ball w (hsub a hw))).2 rfl
  · have hw := hball (hmem q.1 hq.1)
    exact hw.1.2 j i q.2 ⟨hsmall (mem_ball_zero_iff.1 hw.2) i q.2 (mem_ball_zero_iff.1 hq.2)
      (hBK j hqb), hqb⟩

end HandleChart

end Lasagna

end
