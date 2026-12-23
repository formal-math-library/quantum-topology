/-
The new end of a four-manifold to which a two-handle is attached.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Refilling

/-!
# The new end

Let `Y'` be another filling of the exterior of a solid torus in `Y`: the next one in a triangle of
surgeries.  If a handle is attached to a four-manifold with the end `Y` along this solid torus, the
new manifold has the end `Y'` instead.  The two cylinders `ℝ × Y` and `ℝ × Y'` agree outside the
solid tori, and the other ends remain.

## Main definitions

* `FurtherProofs.InstantonKnot.nextExit`: the new end.

## Main results

* `FurtherProofs.InstantonKnot.nextExit_apply`, `FurtherProofs.InstantonKnot.nextExit_turn`: the
  cylinders agree off the solid tori, and in them up to a shift of the time.
* `FurtherProofs.InstantonKnot.isExit_nextExit`, `FurtherProofs.InstantonKnot.isRest_nextExit`:
  it is an end, and with the other ends of the given manifold these are all.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y Y' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  {κ : ℝ × Y → X} (hκ : IsExit κ) (h : IsRefilling τ ψ τ') {d : ℝ} (hd : 0 < d)

open Classical in
/-- **The new end.** -/
def nextExit (p : ℝ × Y') : Attached hκ h.left hd :=
  if hp : p.2 ∈ range τ' then Attached.handle hκ h.left hd ((outgoing hd).symm (p.1, hp.choose))
  else Attached.old hκ h.left hd (κ (p.1, ψ.symm p.2))

theorem nextExit_tube (t : ℝ) (q : Circle × ℂ) : nextExit hκ h hd (t, τ' q) =
    Attached.handle hκ h.left hd ((outgoing hd).symm (t, q)) := by
  have h1 : τ' q ∈ range τ' := mem_range_self q
  rw [nextExit, dif_pos h1, h.right.injective h1.choose_spec]

theorem handle_eq_nextExit {p : ℂ × ℂ} (hp : p.1 ≠ 0) : Attached.handle hκ h.left hd p =
    nextExit hκ h hd (Prod.map id τ' (outgoing hd p)) := by
  refine (Eq.trans (nextExit_tube hκ h hd _ _) (congrArg _ ?_)).symm
  exact (outgoing hd).left_inv (outgoing_source hd ▸ hp)

/-- The points of the tube off its core, in the new end. -/
theorem nextExit_turn (t : ℝ) {q : Circle × ℂ} (hq : q.2 ≠ 0) : nextExit hκ h hd (t, τ' (turn q)) =
    Attached.old hκ h.left hd (κ (t + d * lag ‖q.2‖, τ q)) := by
  obtain ⟨h1, h2⟩ := incoming_outgoing_symm hd t hq
  rw [nextExit_tube, Attached.handle_eq_old _ _ _ h1, h2]
  rfl

/-- The other points, in the new end. -/
theorem nextExit_apply (t : ℝ) {y : Y} (hy : y ∈ ψ.source) (hy' : ∀ q, τ q = y → 1 ≤ ‖q.2‖) :
    nextExit hκ h hd (t, ψ y) = Attached.old hκ h.left hd (κ (t, y)) := by
  by_cases h1 : ψ y ∈ range τ'
  · obtain ⟨q, hq⟩ := h1
    have h2 : q.2 ≠ 0 := h.tube_mem_target_iff.1 (hq ▸ ψ.map_source hy)
    have h3 := turn_snd_ne_zero_iff.2 (turn_snd_ne_zero_iff.2 h2)
    have h4 : τ (turn (turn q)) = y := ψ.injOn (h.tube_mem_source_iff.2 h3) hy (by
      rw [h.apply_tube _ h3, turn_turn_turn h2, hq])
    rw [← hq, ← turn_turn_turn h2, nextExit_turn _ _ _ _ h3, lag_of_one_le (hy' _ h4), mul_zero,
      add_zero, h4]
  · rw [nextExit, dif_neg h1]
    exact congrArg (fun x => Attached.old hκ h.left hd (κ (t, x))) (ψ.left_inv hy)

/-- Near the other points the new end is the given one. -/
theorem eventually_nextExit_apply [T2Space Y] (t : ℝ) {y : Y} (hy : y ∈ ψ.source)
    (hy' : y ∉ range τ) : ∀ᶠ p : ℝ × Y in 𝓝 (t, y),
      nextExit hκ h hd (p.1, ψ p.2) = Attached.old hκ h.left hd (κ p) := by
  have h1 : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
      h.left.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have h2 : y ∈ ψ.source ∩ (τ '' (univ ×ˢ Metric.closedBall 0 1))ᶜ :=
    ⟨hy, fun ⟨q, _, hq⟩ => hy' ⟨q, hq⟩⟩
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((ψ.open_source.inter h1.isOpen_compl).mem_nhds h2)] with p hp
  exact nextExit_apply hκ h hd p.1 hp.1 fun q hq => le_of_not_ge fun h3 =>
    hp.2 ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 h3⟩, hq⟩

theorem injective_nextExit : Function.Injective (nextExit hκ h hd) := by
  have h1 (t : ℝ) {y : Y} (hy : y ∈ ψ.source) (hy' : y ∉ range τ) :
      nextExit hκ h hd (t, ψ y) = Attached.old hκ h.left hd (κ (t, y)) :=
    nextExit_apply hκ h hd t hy fun q hq => absurd ⟨q, hq⟩ hy'
  have h2 (s t : ℝ) (q : Circle × ℂ) {y : Y} (hy : y ∈ ψ.source) (hy' : y ∉ range τ) :
      nextExit hκ h hd (s, τ' q) ≠ nextExit hκ h hd (t, ψ y) := fun h3 => by
    rw [h1 t hy hy', nextExit_tube, Attached.handle_eq_old_iff] at h3
    exact hy' ⟨_, congrArg Prod.snd (hκ.injective h3.2)⟩
  rintro ⟨s, x'⟩ ⟨t, y'⟩ h3
  obtain ⟨q, rfl⟩ | ⟨x, hx, hx', rfl⟩ := h.exists_tube_or_apply x' <;>
    obtain ⟨q', rfl⟩ | ⟨y, hy, hy', rfl⟩ := h.exists_tube_or_apply y'
  · rw [nextExit_tube, nextExit_tube] at h3
    have h4 := congrArg (outgoing hd) (Attached.injective_handle hκ h.left hd h3)
    rw [(outgoing_symm hd _).2, (outgoing_symm hd _).2] at h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    rfl
  · exact absurd h3 (h2 s t q hy hy')
  · exact absurd h3.symm (h2 t s q' hx hx')
  · rw [h1 s hx hx', h1 t hy hy'] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hκ.injective (Attached.injective_old hκ h.left hd h3))
    rfl

theorem isLocalDiffeomorph_nextExit [IsManifold (𝓡 4) ∞ X] [T2Space Y] :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (nextExit hκ h hd) := by
  rintro ⟨t, y'⟩
  obtain ⟨q, rfl⟩ | ⟨y, hy, hy', rfl⟩ := h.exists_tube_or_apply y'
  · have h1 := (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph).prodMap
      h.right.isLocalDiffeomorph) (t, q)
    have h2 := ((outgoing hd).symm.isLocalDiffeomorphAt _ _ _ (x := (t, q))
      (show (t, q) ∈ (outgoing hd).target from outgoing_target hd ▸ mem_univ _)).comp _ _
      (Attached.isLocalDiffeomorph_handle hκ h.left hd _)
    have h3 := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := nextExit hκ h hd) h1 h2
      (Eventually.of_forall fun p => nextExit_tube hκ h hd p.1 p.2)
    exact h3
  · have h1 := (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) t).prodMap
      (ψ.isLocalDiffeomorphAt _ _ _ hy)
    have h2 := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := nextExit hκ h hd) h1
      ((hκ.isLocalDiffeomorph _).comp _ _ (Attached.isLocalDiffeomorph_old hκ h.left hd _))
      (eventually_nextExit_apply hκ h hd t hy hy')
    exact h2

/-- The new end meets the given manifold in points of the given end, at later times. -/
theorem exists_of_nextExit_eq_old {t : ℝ} {y' : Y'} {x : X}
    (hx : nextExit hκ h hd (t, y') = Attached.old hκ h.left hd x) :
    ∃ s y, t ≤ s ∧ κ (s, y) = x := by
  obtain ⟨q, rfl⟩ | ⟨y, hy, hy', rfl⟩ := h.exists_tube_or_apply y'
  · obtain ⟨h1, h2⟩ := outgoing_symm hd (t, q)
    rw [nextExit_tube, Attached.handle_eq_old_iff] at hx
    refine ⟨_, _, ?_, hx.2⟩
    show t ≤ (incoming hd _).1
    rw [incoming_fst hd h1 hx.1, h2]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (lag_nonneg (norm_nonneg _)))
  · rw [nextExit_apply hκ h hd t hy fun q hq => absurd ⟨q, hq⟩ hy'] at hx
    exact ⟨t, y, le_rfl, Attached.injective_old hκ h.left hd hx⟩

/-- The new end meets the handle off the plane `z = 0`. -/
theorem eq_of_nextExit_eq_handle {t : ℝ} {y' : Y'} {p : ℂ × ℂ}
    (hp : nextExit hκ h hd (t, y') = Attached.handle hκ h.left hd p) :
    p.1 ≠ 0 ∧ t = d * Real.log ‖p.1‖ := by
  obtain ⟨q, rfl⟩ | ⟨y, hy, hy', rfl⟩ := h.exists_tube_or_apply y'
  · obtain ⟨h1, h2⟩ := outgoing_symm hd (t, q)
    rw [nextExit_tube] at hp
    rw [← Attached.injective_handle hκ h.left hd hp]
    exact ⟨h1, (congrArg Prod.fst h2).symm⟩
  · rw [nextExit_apply hκ h hd t hy fun q hq => absurd ⟨q, hq⟩ hy', eq_comm,
      Attached.handle_eq_old_iff] at hp
    exact absurd ⟨_, congrArg Prod.snd (hκ.injective hp.2)⟩ hy'

section Ends

variable [IsManifold (𝓡 4) ∞ X] [T2Space X] [T2Space Y]

theorem isExit_nextExit : IsExit (nextExit hκ h hd) where
  injective := injective_nextExit hκ h hd
  isLocalDiffeomorph := isLocalDiffeomorph_nextExit hκ h hd
  tendsto := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨A, B, hA, hB, rfl⟩ := Attached.exists_isCompact hκ h.left hd hK
    obtain ⟨c, hc⟩ := hκ.exists_notMem hA
    obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max c (d * Real.log R)))]
    rintro ⟨t, y'⟩ ht (⟨x, hx, hx'⟩ | ⟨p, hp, hp'⟩)
    · obtain ⟨s, y, hs, rfl⟩ := exists_of_nextExit_eq_old hκ h hd hx'.symm
      exact hc (s, y) ((le_max_left _ _).trans_lt (ht.trans_le hs)) hx
    · obtain ⟨h1, rfl⟩ := eq_of_nextExit_eq_handle hκ h hd hp'.symm
      exact (((le_max_right _ _).trans_lt ht).not_ge (mul_le_mul_of_nonneg_left
        (Real.log_le_log (norm_pos_iff.2 h1) ((norm_fst_le p).trans (hR p hp))) hd.le))

theorem isRest_nextExit [CompactSpace Y] {F : Filter X} (hF : IsRest F κ) :
    IsRest (map (Attached.old hκ h.left hd) F) (nextExit hκ h hd) := by
  obtain ⟨S, hS, S', hS', hSS'⟩ := Filter.disjoint_iff.1 hF.disjoint
  obtain ⟨c, hc⟩ := eventually_atTop.1 (eventually_comap.1 (mem_map.1 hS'))
  constructor
  · refine le_antisymm (sup_le ?_ (isExit_nextExit hκ h hd).tendsto) fun U hU => ?_
    · refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
      obtain ⟨A, B, hA, hB, rfl⟩ := Attached.exists_isCompact hκ h.left hd hK
      obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
      have h1 : IsCompact (κ '' (Icc (d * (-Real.log 2 - Real.log R)) c ×ˢ univ)) :=
        (isCompact_Icc.prod isCompact_univ).image hκ.isLocalDiffeomorph.contMDiff.continuous
      have h2 : F ≤ cocompact X := hF.sup_eq ▸ le_sup_left
      filter_upwards [hS, h2 hA.compl_mem_cocompact, h2 h1.compl_mem_cocompact]
      rintro x hxS hxA hx (⟨x', hx', hxx'⟩ | ⟨p, hp, hp'⟩)
      · exact hxA (Attached.injective_old hκ h.left hd hxx' ▸ hx')
      · rw [Attached.handle_eq_old_iff] at hp'
        obtain ⟨h3, rfl⟩ := hp'
        refine hx (mem_image_of_mem κ ⟨⟨?_, le_of_not_ge fun h4 => ?_⟩, mem_univ _⟩)
        · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log (norm_pos_iff.2 h3)
            ((norm_snd_le p).trans (hR p hp))) _) hd.le).trans (le_incoming_fst hd p)
        · exact disjoint_left.1 hSS' hxS (hc _ h4 _ rfl)
    · obtain ⟨c', hc'⟩ := eventually_atTop.1 (eventually_comap.1 (mem_map.1 hU.2))
      have h1 : Attached.old hκ h.left hd ⁻¹' U ∪ κ '' {p | c' ≤ p.1} ∈ cocompact X := by
        rw [← hF.sup_eq]
        exact ⟨mem_of_superset hU.1 subset_union_left, mem_of_superset
          (image_mem_map (preimage_mem_comap (Ici_mem_atTop c'))) subset_union_right⟩
      obtain ⟨A, hA, hAU⟩ := mem_cocompact.1 h1
      set B : Set (ℂ × ℂ) := Metric.closedBall 0 (Real.exp (c' / d)) ×ˢ
        Metric.closedBall 0 (Real.exp (-(c' / d)))
      have h2 {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ Real.exp (-(c' / d))) (hp' : p ∉ B) :
          Attached.handle hκ h.left hd p ∈ U := by
        have h3 : Real.exp (c' / d) < ‖p.1‖ := not_le.1 fun h3 => hp'
          ⟨mem_closedBall_zero_iff.2 h3, mem_closedBall_zero_iff.2 hp⟩
        have h4 := (Real.exp_pos _).trans h3
        rw [handle_eq_nextExit hκ h hd (norm_pos_iff.1 h4)]
        exact hc' _ ((div_le_iff₀' hd).1 ((Real.lt_log_iff_exp_lt h4).2 h3).le) _ rfl
      refine mem_cocompact.2 ⟨Attached.old hκ h.left hd '' A ∪ Attached.handle hκ h.left hd '' B,
        (hA.image (Attached.isOpenEmbedding_old _ _ _).continuous).union
          (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
            (Attached.isOpenEmbedding_handle _ _ _).continuous), fun x hx => ?_⟩
      rw [mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨x, rfl⟩ | ⟨z, rfl⟩ := Attached.exists_old_or_handle hκ h.left hd x
      · obtain hxU | ⟨⟨t, y⟩, ht, rfl⟩ := hAU fun hxA => hx.1 (mem_image_of_mem _ hxA)
        · exact hxU
        · by_cases hy : ∃ q, τ q = y ∧ ‖q.2‖ ≤ 1
          · obtain ⟨q, rfl, hq⟩ := hy
            obtain ⟨h3, h4⟩ := incoming_symm hd (t, q)
            have h5 := Attached.handle_eq_old hκ h.left hd h3
            rw [h4] at h5
            have h6 : Attached.old hκ h.left hd (κ (t, τ q)) =
              Attached.handle hκ h.left hd ((incoming hd).symm (t, q)) := h5.symm
            rw [h6] at hx ⊢
            exact h2 (norm_le_of_le_incoming_fst hd h3 (by rwa [h4]) (by rw [h4]; exact ht))
              fun hp => hx.2 (mem_image_of_mem _ hp)
          · rw [← nextExit_apply hκ h hd t (h.source_eq ▸ fun ⟨a, ha⟩ => hy ⟨_, ha, by simp⟩)
              fun q hq => le_of_not_ge fun h3 => hy ⟨q, hq, h3⟩]
            exact hc' t ht _ rfl
      · exact h2 (by simpa using (Real.exp_pos _).le) fun hz => hx.2 (mem_image_of_mem _ hz)
  · refine Filter.disjoint_iff.2 ⟨_, image_mem_map hS, nextExit hκ h hd '' {p | c ≤ p.1},
      image_mem_map (preimage_mem_comap (Ici_mem_atTop c)), disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨⟨t, y'⟩, ht, hx'⟩
    obtain ⟨s, y, hs, rfl⟩ := exists_of_nextExit_eq_old hκ h hd hx'
    exact disjoint_left.1 hSS' hx (hc s (ht.trans hs) (s, y) rfl)

end Ends

end FurtherProofs.InstantonKnot
