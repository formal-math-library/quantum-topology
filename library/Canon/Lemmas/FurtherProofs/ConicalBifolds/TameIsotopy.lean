/-
Homeomorphisms from families of coordinates along a line.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SlowIsotopy
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TameFamilies

/-!
# Isotopies along a line

A tame family of coordinates along an interval of the line `0` which does not change near the ends
gives a homeomorphism of space-time: near the interval it carries the first coordinates to the last
ones, and it moves only points near the interval.

## Main result

* `FoamBifolds.exists_homeomorph_of_isTameAt`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

/-- **Families of coordinates along a line give homeomorphisms.**  The maps `D t` are coordinates
along the line `0` with inverses `D' t`; near the ends `a` and `b` they do not depend on `t`. -/
theorem exists_homeomorph_of_isTameAt {D D' : ℝ → SpaceTime → SpaceTime} {S₀ S O : Set SpaceTime}
    {a b : ℝ} (hO : IsOpen O) (hab : Icc a b ×ˢ {0} ⊆ O)
    (hD : ∀ s ∈ Icc a b, IsTameAt D s ∧ IsTameAt D' s)
    (hi : ∀ s ∈ Icc a b, ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1,
      D' t (D t x) = x ∧ D t (D' t x) = x ∧ (D t x ∈ S ↔ x ∈ S₀))
    (hs : ∀ s ∈ Icc a b, ∀ᶠ x in 𝓝 (s, 0), x.2 ≠ 0 → ContDiffAt ℝ ∞ (D' 0) x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => D q.1 q.2) (t, x))
    (hc : ∀ s ∈ Icc a b, s ∉ Ioo a b → ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, D t x = D 0 x) :
    ∃ H : SpaceTime ≃ₜ SpaceTime, (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x, x ∉ O ∩ Icc a b ×ˢ univ → H x = x) ∧
      (∀ x, x.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ s ∈ Icc a b, H (s, 0) = (s, 0) ∧ ∀ᶠ x in 𝓝 (s, 0), H (D 0 x) = D 1 x := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let h (t : ℝ) : SpaceTime → SpaceTime := D t ∘ D' 0
  have hh (s) (hs : s ∈ Icc a b) : IsTameAt h s := (hD s hs).1.comp ((hD s hs).2.const h01)
  have hk (s) (hs : s ∈ Icc a b) : IsTameAt (fun t => D 0 ∘ D' t) s :=
    ((hD s hs).1.const h01).comp (hD s hs).2
  -- near the interval the maps are as they should be
  let Q (x : SpaceTime) : Prop := (x ∈ O ∧ ‖x.2‖ < 1) ∧ h 0 x = x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    (h t x ∈ S ↔ x ∈ S) ∧
      (x.2 ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => h q.1 q.2) (t, x))
  have hQ (s) (h1 : s ∈ Icc a b) : ∀ᶠ x in 𝓝 (s, 0), Q x := by
    have h2 := ((hD s h1).2.const h01).eventually (p := fun _ x => ∀ t ∈ Icc (0 : ℝ) 1,
      (D t x ∈ S ↔ x ∈ S₀) ∧ D 0 (x.1, 0) = (x.1, 0) ∧
        (x.2 ≠ 0 → ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => D q.1 q.2) (t, x))) (by
      filter_upwards [hi s h1, hs s h1, (continuous_fst.tendsto (s, 0)).eventually
        (hD s h1).1.eventually_eq] with x h3 h4 h5 _ _ t ht
      exact ⟨(h3 t ht).2.2, h5 0 h01, fun h6 => (h4 h6).2 t ht⟩)
    filter_upwards [h2, hi s h1, hs s h1, hO.mem_nhds (hab ⟨h1, rfl⟩),
      (continuous_snd.norm.tendsto' ((s, 0) : SpaceTime) 0 norm_zero).eventually_lt_const one_pos]
      with x h3 h4 h5 h6 h7
    refine ⟨⟨h6, h7⟩, (h4 0 h01).2.1, fun t ht => ⟨?_, fun h8 => ?_⟩⟩
    · have h8 := (h3 0 h01 t ht).1.trans (h3 0 h01 0 h01).1.symm
      rwa [(h4 0 h01).2.1] at h8
    · have h9 : (D' 0 x).2 ≠ 0 := fun e => h8 (by
        have h10 := (h3 0 h01 t ht).2.1
        rw [show ((D' 0 x).1, (0 : Space)) = D' 0 x from Prod.ext rfl e.symm, (h4 0 h01).2.1] at h10
        rw [h10, e])
      exact ((h3 0 h01 t ht).2.2 h9).comp (f := fun q : ℝ × SpaceTime => (q.1, D' 0 q.2)) (t, x)
        (contDiffAt_fst.prodMk ((h5 h8).1.comp (t, x) contDiffAt_snd))
  let N (x : SpaceTime) : Prop := ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, h t y = y
  let O' : Set SpaceTime := {x | ∀ᶠ y in 𝓝 x, Q y} ∩ {x | x.1 ∈ Ioo a b ∨ N x}
  have hO' : IsOpen O' := isOpen_setOfPred_eventually_nhds.inter
    ((isOpen_Ioo.preimage continuous_fst).union isOpen_setOfPred_eventually_nhds)
  have hQO (x) (hx : x ∈ O') : Q x := hx.1.self_of_nhds
  set K : Set SpaceTime := Icc a b ×ˢ Metric.closedBall 0 1 with hK
  have hZ (x : SpaceTime) (hx : x ∈ {x : SpaceTime | x.2 = 0} ∩ K) : ∃ s ∈ Icc a b, x = (s, 0) :=
    ⟨x.1, hx.2.1, Prod.ext rfl hx.1⟩
  have hKO : {x : SpaceTime | x.2 = 0} ∩ K ⊆ O' := fun x hx => by
    obtain ⟨s, h1, rfl⟩ := hZ x hx
    refine ⟨(hQ s h1).eventually_nhds.self_of_nhds, or_iff_not_imp_left.2 fun h2 => ?_⟩
    have h3 := ((hD s h1).2.const h01).eventually
      (p := fun _ x => ∀ t ∈ Icc (0 : ℝ) 1, D t x = D 0 x) ((hc s h1 h2).mono fun x hx _ _ => hx)
    filter_upwards [h3, hi s h1] with y h4 h5 t ht
    exact (h4 0 h01 t ht).trans (h5 0 h01).2.1
  have hid (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ O') (hxK : x ∉ K) : h t x = x := by
    have h1 : x.1 ∉ Icc a b := fun h1 => hxK ⟨h1, by simpa using (hQO x hx).1.2.le⟩
    exact (hx.2.resolve_left fun h2 => h1 (Ioo_subset_Icc_self h2)).self_of_nhds t ht
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_homeomorph_slow (r := fun x : SpaceTime => ‖x.2‖) (h := h)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hO' hKO (by fun_prop) (fun _ => norm_nonneg _)
    (fun _ => norm_eq_zero) (fun x hx => (hQO x hx).2.1) hid
    (fun x hx hxZ => ⟨contDiffAt_snd.norm ℝ hxZ, fun t ht => ((hQO x hx).2.2 t ht).2 hxZ⟩) (by
      intro z hz
      obtain ⟨s, h1, rfl⟩ := hZ z hz
      have h2 := ((hD s h1).2.const h01).eventually (p := fun _ x => ∀ t ∈ Icc (0 : ℝ) 1,
        D' t (D t x) = x) ((hi s h1).mono fun x hx _ _ t ht => (hx t ht).1)
      obtain ⟨d, hd, h3⟩ := hk s h1
      rw [nhds_prod_eq] at h3
      obtain ⟨U, hU, h3⟩ := mem_prod_self_iff.1 h3
      have h4 : ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, h t x ∈ U ∧ D 0 (D' t (h t x)) = x := by
        filter_upwards [(hh s h1).eventually (p := fun _ x => x ∈ U)
          (eventually_of_mem hU fun x hx _ _ => hx), h2, hi s h1] with x h4 h5 h6 t ht
        exact ⟨h4 t ht, (congrArg (D 0) (h5 0 h01 t ht)).trans (h6 0 h01).2.1⟩
      obtain ⟨c, hc, h5⟩ := hh s h1
      refine ⟨1 + c + d, eventually_prod_self_iff.1 ?_⟩
      rw [← nhds_prod_eq]
      filter_upwards [h4.prod_inl_nhds (s, 0), h4.prod_inr_nhds (s, 0),
        ((tendsto_id.prodMk_nhds tendsto_id).eventually h5).prod_inl_nhds (s, 0)]
        with ⟨x, y⟩ hx hy hxx
      refine ⟨?_, fun t ht => ⟨?_, fun u hu => ?_⟩⟩
      · exact ((abs_norm_sub_norm_le _ _).trans (norm_snd_le (x - y))).trans
          (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
      · have h6 := (h3 (mk_mem_prod (hx t ht).1 (hy t ht).1) t ht).2 t ht
        simp only [Function.comp_apply, (hx t ht).2, (hy t ht).2, sub_self, abs_zero, zero_mul,
          add_zero] at h6
        exact h6.trans (by gcongr; linarith)
      · have h6 := (hxx t ht).2 u hu
        simp only [id, sub_self, norm_zero, zero_add] at h6
        rw [mul_assoc]
        exact h6.trans (by gcongr; linarith))
  refine ⟨H, fun x => ?_, fun x hx => h2 x fun h => hx ⟨(hQO x h.1).1.1, h.2.1, mem_univ _⟩, h4,
    fun s hs => ?_⟩
  · by_cases hx : x ∈ O'
    · obtain ⟨t, ht, h5⟩ := h3 x hx
      rw [h5]
      exact ((hQO x hx).2.2 t ht).1
    · rw [h2 x fun h => hx h.1]
  · have h5 := h1 (s, 0) ⟨rfl, hs, by simp⟩
    refine ⟨h5.self_of_nhds.trans ((hh s hs).eventually_eq.self_of_nhds 1 h11), ?_⟩
    have h6 := ((hD s hs).1.const h01).eventually (p := fun _ x => H x = h 1 x)
      (h5.mono fun x hx _ _ => hx)
    filter_upwards [h6, hi s hs] with x h7 h8
    rw [h7 0 h01]
    exact congrArg (D 1) (h8 0 h01).1

end FoamBifolds
