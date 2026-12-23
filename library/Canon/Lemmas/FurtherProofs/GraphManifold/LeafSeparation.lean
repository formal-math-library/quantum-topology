/-
The leaves of the universal cover of a foliation have two sides.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSides
import Canon.Lemmas.Topology.GermContinuation

/-!
# The leaves of the universal cover separate it

Let `F` be a cooriented foliation of codimension one of a three-manifold, such that no upward path
of the universal cover returns to its leaf.  Since the universal cover is simply connected, every
leaf of it is then the boundary of its upper side.

## Main results

* `LeafSpace.exists_side`: the upper side of a leaf.
-/

open Set Filter Topology Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold.LeafSpace

open UniversalCover

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {x : Y}

/-- **The upper side of a leaf.**  If no upward path returns to its leaf, then for every leaf `m` of
the universal cover there is a set that lies above `m` near `m` and whose boundary lies in `m`. -/
theorem exists_side [PathConnectedSpace Y] (hS : IsCoorientation F S)
    (h₁ : ∀ l : LeafSpace F x, ¬ IsBelow S l l) (m : LeafSpace F x) :
    ∃ A : Set (UniversalCover Y x),
      (∀ z, mk F z.2 = m → ∀ᶠ w in 𝓝 z, w ∈ A ↔ IsBelow S m (mk F w.2)) ∧
        ∀ z, mk F z.2 ≠ m → ∀ᶠ w in 𝓝 z, w ∈ A ↔ z ∈ A := by
  classical
  have := locallyPathConnectedSpace_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  have := simplyConnectedSpace (x₀ := x) hsc
  have : LocallyPathConnectedSpace (UniversalCover Y x) :=
    (isCoveringMap_proj hsc).isLocalHomeomorph.locallyPathConnectedSpace
  -- the jumps of a function that counts how often `m` has been crossed upwards
  let d (z w : UniversalCover Y x) : ℤ :=
    if mk F z.2 = m ∧ IsBelow S m (mk F w.2) then 1 else 0
  have hbox : ∀ z, ∃ U : Set (UniversalCover Y x), IsOpen U ∧ z ∈ U ∧ IsPreconnected U ∧
      ∃ h : UniversalCover Y x → ℤ, ∀ v ∈ U, ∀ᶠ w in 𝓝 v, h w = h v + d v w := fun z => by
    obtain ⟨B, hB, hβ, hz, -⟩ := exists_isBox hS hsc z univ_mem
    refine ⟨range B, hB.isOpen_range, hz, isPreconnected_range hB.continuous, ?_⟩
    by_cases hm : ∃ u, mk F (B u).2 = m
    · obtain ⟨u, rfl⟩ := hm
      have hlt : ∀ v, IsBelow S (mk F (B u).2) (mk F (B v).2) ↔ u.2 < v.2 := fun v => by
        refine ⟨fun h => not_le.1 fun hv => ?_, isBelow_of_isBox hsc hB.continuous hβ⟩
        rcases hv.lt_or_eq with hv | hv
        · exact h₁ _ (h.trans hS (isBelow_of_isBox hsc hB.continuous hβ hv))
        · exact h₁ _ (mk_eq_of_isBox (F := F) hS hsc hB.continuous hβ hv ▸ h)
      refine ⟨fun w => if IsBelow S (mk F (B u).2) (mk F w.2) then 1 else 0, ?_⟩
      rintro _ ⟨v, rfl⟩
      by_cases hv : v.2 = u.2
      · exact .of_forall fun w => by
          simp [d, mk_eq_of_isBox (F := F) hS hsc hB.continuous hβ hv, h₁]
      · have hne : mk F (B v).2 ≠ mk F (B u).2 := fun h => by
          rcases lt_or_gt_of_ne hv with hv | hv
          · exact h₁ _ (h ▸ isBelow_of_isBox hsc hB.continuous hβ hv)
          · exact h₁ _ (h ▸ (hlt v).2 hv)
        have he : ∀ᶠ w : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 v, u.2 < w.2 ↔ u.2 < v.2 := by
          rcases lt_or_gt_of_ne hv with hv | hv
          · exact (continuous_snd.continuousAt.eventually_lt_const hv).mono fun w hw =>
              iff_of_false hw.not_gt hv.not_gt
          · exact (continuous_snd.continuousAt.eventually_const_lt hv).mono fun w hw =>
              iff_of_true hw hv
        rw [← hB.map_nhds_eq, eventually_map]
        filter_upwards [he] with w hw
        simp [d, hne, hlt, hw]
    · refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact .of_forall fun w => by simp [d, not_exists.1 hm v]
  obtain ⟨z₀, rfl⟩ : ∃ z₀ : UniversalCover Y x, mk F z₀.2 = m := Quot.exists_rep m
  obtain ⟨U, -, hU, -, h, hh⟩ := hbox z₀
  obtain ⟨f, hf, -⟩ := GermContinuation.exists_continuation
    (P := fun z f => ∀ᶠ w in 𝓝 z, f w = f z + d z w) (fun z f g hfg hf => by
      filter_upwards [hfg, hf] with w h h'
      rw [← h, ← hfg.self_of_nhds, h']) (fun z => by
      obtain ⟨U, hUo, hz, hUc, h, hh⟩ := hbox z
      refine ⟨U, hUo, hz, fun v hv f hf => ⟨fun w => h w + (f v - h v), ?_, fun w hw => ?_⟩,
        fun f g hf hg v hv hfg w hw => sub_eq_zero.1 ?_⟩
      · filter_upwards [hf, hh v hv] with w h h'
        rw [h, h']
        ring
      · filter_upwards [hh w hw] with u hu
        rw [hu]
        ring
      · refine (hUc.constant (f := f - g) (fun w hw => ?_) hw hv).trans
          (sub_eq_zero.2 hfg.self_of_nhds)
        refine (tendsto_nhds_of_eventually_eq ?_).mono_left nhdsWithin_le_nhds
        filter_upwards [hf w hw, hg w hw] with u h h'
        rw [Pi.sub_apply, Pi.sub_apply, h, h', add_sub_add_right_eq_sub]) (hh _ hU)
  have hconst : ∀ z : UniversalCover Y x, mk F z.2 = mk F z₀.2 → f z = f z₀ := fun z hz => by
    obtain ⟨δ, hδ, he⟩ := mk_eq_mk_iff.1 hz.symm
    obtain ⟨c, hc⟩ := exists_lift hsc he
    have hcl : IsLeafMap F fun r => (c r).proj := by simpa only [hc] using hδ
    have hm : ∀ r, mk F (c r).2 = mk F z₀.2 := fun r => by
      rw [← mk_eq_of_isLeafMap hsc (c.subpath 0 r) fun s φ hφ hs =>
        (Icc.continuous_convexComb 0 r).continuousAt.eventually (hcl _ φ hφ hs), c.source]
    have hl : IsLocallyConstant (f ∘ c) := (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      filter_upwards [c.continuous.continuousAt.eventually (hf (c r))] with s hs
      simpa [d, hm, h₁] using hs
    simpa using hl.apply_eq_of_preconnectedSpace 1 0
  refine ⟨{z | f z ≠ f z₀}, fun z hz => ?_, fun z hz => ?_⟩
  · filter_upwards [hf z] with w hw
    simp [hw, d, hz, hconst z hz]
  · filter_upwards [hf z] with w hw
    simp [hw, d, hz]

end FurtherProofs.GraphManifold.LeafSpace
