/-
The fibre of a map that was made constant on a side is connected.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapGraph
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Connected fibres of maps made constant on a side

The fibre over `1` of a map that was made constant on a side consists of the level `-1` of the old
map away from the side and of a graph over a part of the edge.  So it is connected if this level is
and if the components of that part of the edge meet the level.

## Main results

* `MonopoleKnot.Sides.IsSwapBand.isConnected`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h X κ : N → ℝ} {E : N → ℂ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
  {V : (x : N) → TangentSpace (𝓡 3) x}

/-- Next to the side the map is `-1` where its angle vanishes. -/
theorem IsSwapBand.eq_neg_one_iff (B : IsSwapBand h X E ρ δ η M Φ V) {x : N} (hx : -δ ≤ h x) :
    E x = -1 ↔ X x = 0 := by
  obtain ⟨h1, h2⟩ := B.apply_eq x hx
  rw [h2, neg_inj]
  refine ⟨fun h3 => ?_, fun h3 => by simp [h3]⟩
  have h4 := congrArg Complex.re h3
  have h5 := abs_lt.1 h1
  rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h4

/-- Away from the side the fibre is the level `-1`. -/
theorem IsSwapBand.swapped_eq_one_iff_of_le (B : IsSwapBand h X E ρ δ η M Φ V) {x : N}
    (hx : h x ≤ -δ) : swapped h X E ρ κ x = 1 ↔ E x = -1 := by
  rw [swapped, if_pos (hx.trans (neg_nonpos.2 B.pos.le)), B.eq_zero _ hx, zero_mul,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_eq_iff_eq_neg]

/-- The level `-1` away from the side is connected if the whole level is. -/
theorem IsSwapBand.isConnected_level (B : IsSwapBand h X E ρ δ η M Φ V) (hh : Continuous h)
    (hA : IsConnected {x | h x < 0 ∧ E x = -1}) : IsConnected {x | h x ≤ -δ ∧ E x = -1} := by
  have h1 : (fun x => Φ (min 0 (-δ - h x)) x) '' {x | h x < 0 ∧ E x = -1} =
      {x | h x ≤ -δ ∧ E x = -1} := by
    refine Subset.antisymm ?_ fun x hx => ⟨x, ⟨hx.1.trans_lt (neg_lt_zero.2 B.pos), hx.2⟩, ?_⟩
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      rcases le_total (h x) (-δ) with h3 | h3
      · simpa [min_eq_left (sub_nonneg.2 h3), B.map_zero] using ⟨h3, h2⟩
      · have h4 : |h x| ≤ δ := abs_le.2 ⟨h3, by linarith [B.pos]⟩
        have h5 : |h x + (-δ - h x)| ≤ δ := by simp [abs_of_pos B.pos]
        have h6 := B.height x _ h4 h5
        simp only [min_eq_right (sub_nonpos.2 h3)]
        refine ⟨h6.trans_le (le_sub_iff_add_le'.1 le_rfl),
            (B.eq_neg_one_iff ((sub_le_iff_le_add'.1 le_rfl).trans_eq h6.symm)).2
            ?_⟩
        simpa using B.turn x _ 0 h4 h5 (by simpa using (B.eq_neg_one_iff h3).1 h2)
    · simp only [min_eq_left (sub_nonneg.2 hx.1), B.map_zero]
  exact h1 ▸ hA.image _ (B.continuous.comp
    ((continuous_const.min (continuous_const.sub hh)).prodMk continuous_id)).continuousOn

/-- **The fibre is connected.** -/
theorem IsSwapBand.isConnected [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1)
    (hA : IsConnected {x | h x < 0 ∧ E x = -1})
    (hedge : ∀ x, h x = 0 → κ x * X x ≤ 0 →
      (connectedComponentIn {y | h y = 0 ∧ κ y * X y ≤ 0} x ∩ {y | X y = 0}).Nonempty) :
    IsConnected {x | swapped h X E ρ κ x = 1} := by
  have hL := B.isConnected_level H.isCompactSide.contMDiff.continuous hA
  have hLZ : {x | h x ≤ -δ ∧ E x = -1} ⊆ {x | swapped h X E ρ κ x = 1} := fun x hx =>
    (B.swapped_eq_one_iff_of_le hx.1).2 hx.2
  obtain ⟨e, he⟩ := B.exists_homeomorph_edge H hκ
  obtain ⟨a, ha⟩ := hL.nonempty
  refine ⟨⟨a, hLZ ha⟩, isPreconnected_of_forall a fun y hy => ?_⟩
  rcases le_or_gt (h y) (-δ) with h1 | h1
  · exact ⟨_, hLZ, ha, ⟨h1, (B.swapped_eq_one_iff_of_le h1).1 hy⟩, hL.isPreconnected⟩
  · obtain ⟨p, hp⟩ := e.symm.surjective ⟨y, h1.le, hy⟩
    obtain ⟨z, hz, hz0⟩ := hedge p p.2.1 p.2.2
    let C := (fun x => (e.symm x : N)) '' (Subtype.val ⁻¹'
      connectedComponentIn {y | h y = 0 ∧ κ y * X y ≤ 0} (p : N))
    have hC : IsPreconnected C := by
      refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    have hyC : y ∈ C := ⟨p, mem_connectedComponentIn (x := (p : N)) p.2, congrArg Subtype.val hp⟩
    let w := e.symm ⟨z, connectedComponentIn_subset _ _ hz⟩
    have hw : h w ≤ -δ := by
      by_contra! h2
      have h3 := (he w).2 h2
      rw [e.apply_symm_apply, show X z = 0 from hz0, mul_zero] at h3
      exact h3.false
    exact ⟨_ ∪ C, union_subset hLZ (image_subset_iff.2 fun x _ => (e.symm x).2.2), .inl ha,
      .inr hyC, hL.isPreconnected.union'
        ⟨w, ⟨hw, (B.swapped_eq_one_iff_of_le hw).1 w.2.2⟩, _, hz, rfl⟩ hC⟩

end FurtherProofs.MonopoleKnot.Sides
