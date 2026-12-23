/-
Pushing the points of an orbit space of hyperbolic space into its cusps.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Links2.Cusp.Push
import Canon.Published2.Cusp.TruncatedSpace
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Pushing points into the cusps of an orbit space

Let `Γ` be a group of isometries of hyperbolic 3-space and let `g i` be Möbius coordinates of horoballs
any two translates of which are equal or disjoint.  The map `CuspPush.push` of hyperbolic space, for all
translates of the horoballs, induces a map of the orbit space.

## Main definitions

* `Published2.CuspPush.HasDisjointTranslates Γ g`: any two translates are equal or disjoint.
* `Published2.CuspPush.quotientPush h φ`: the map of the orbit space.
* `Published2.CuspPush.stretch φ`, `Published2.CuspPush.shrink φ`: the functions of the heights for an
  order isomorphism `φ` of `[1, r)` with `[1, ∞)`.
-/

open Hyperbolic Set Topology Filter MulAction

noncomputable section

namespace Published2.CuspPush

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {ι : Type*}
  {g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- Any two translates of the open horoballs with coordinates `g i` under the group `Γ` are equal or
disjoint. -/
def HasDisjointTranslates (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ i j, γ '' horoball (g i) = horoball (g j) ∨ Disjoint (γ '' horoball (g i)) (horoball (g j))

/-- The isometries that carry the translates of the horoballs to the points of height more than one. -/
def coordinates (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ) : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  {T | ∃ γ ∈ Γ, ∃ i, T = (moebius (g i))⁻¹ * γ}

theorem mul_mem_coordinates_iff {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ Γ)
    (T : UpperHalfSpace ≃ᵢ UpperHalfSpace) : T * γ ∈ coordinates Γ g ↔ T ∈ coordinates Γ g := by
  constructor
  · rintro ⟨δ, hδ, i, h⟩
    exact ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), i, by rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
  · rintro ⟨δ, hδ, i, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, i, mul_assoc _ _ _⟩

theorem mem_horoball_iff (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    p ∈ horoball h ↔ 1 < ((moebius h)⁻¹ p).t := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact lt_of_lt_of_eq hq (congrArg UpperHalfSpace.t ((moebius h).symm_apply_apply q).symm)
  · exact fun hp => ⟨_, hp, (moebius h).apply_symm_apply p⟩

theorem HasDisjointTranslates.isDisjoint (hg : HasDisjointTranslates Γ g) :
    IsDisjoint (coordinates Γ g) := by
  rintro _ ⟨γ, hγ, i, rfl⟩ _ ⟨δ, hδ, j, rfl⟩ p hp hp' q
  have key : ∀ (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (i : ι) (x : UpperHalfSpace),
      1 < (((moebius (g i))⁻¹ * γ) x).t ↔ γ x ∈ horoball (g i) := fun γ i x =>
    (mem_horoball_iff (g i) (γ x)).symm
  rw [key] at hp hp' ⊢
  rw [key]
  have h1 : ∀ x, γ x ∈ horoball (g i) ↔ δ x ∈ (δ * γ⁻¹) '' horoball (g i) := fun x => by
    constructor
    · exact fun h => ⟨_, h, congrArg δ (γ.symm_apply_apply x)⟩
    · rintro ⟨y, hy, h⟩
      have h2 : γ.symm y = x := δ.injective h
      rwa [← h2, γ.apply_symm_apply]
  rw [h1] at hp ⊢
  rcases hg (δ * γ⁻¹) (mul_mem hδ (inv_mem hγ)) i j with h | h
  · rw [h]
  · exact (disjoint_left.1 h hp hp').elim

/-- The map of the orbit space that moves the points of the horoballs from the height `t` to the height
`φ t`, and fixes all other points. -/
def quotientPush (hg : HasDisjointTranslates Γ g) {φ : ℝ → ℝ} (hφ : ∀ t, 1 < t → 1 < φ t) :
    orbitRel.Quotient Γ UpperHalfSpace → orbitRel.Quotient Γ UpperHalfSpace :=
  Quotient.map (push (coordinates Γ g) φ) (by
    rintro _ q ⟨γ, rfl⟩
    exact ⟨γ, (push_apply hg.isDisjoint hφ (fun T => mul_mem_coordinates_iff γ.2 T) q).symm⟩)

/-- The map of the orbit space is continuous at the classes of the points at which the map of hyperbolic
space is. -/
theorem continuousAt_quotientPush (hg : HasDisjointTranslates Γ g) {φ : ℝ → ℝ}
    (hφ : ∀ t, 1 < t → 1 < φ t) {p : UpperHalfSpace}
    (hp : ContinuousAt (push (coordinates Γ g) φ) p) :
    ContinuousAt (quotientPush hg hφ) (Quotient.mk (orbitRel Γ UpperHalfSpace) p) := by
  have : ContinuousConstSMul Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous⟩
  have h : IsOpenQuotientMap (Quotient.mk (orbitRel Γ UpperHalfSpace)) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact h.continuousAt_comp_iff.1 (h.continuous.continuousAt.comp hp)

section Heights

variable {r : ℝ} (φ : Ico (1 : ℝ) r ≃o Ici (1 : ℝ))

open Classical in
/-- The function of the heights that is `φ` on `[1, r)` and the identity elsewhere. -/
def stretch (t : ℝ) : ℝ := if h : t ∈ Ico 1 r then φ ⟨t, h⟩ else t

open Classical in
/-- The function of the heights that is the inverse of `φ` on `[1, ∞)` and the identity elsewhere. -/
def shrink (t : ℝ) : ℝ := if h : t ∈ Ici 1 then φ.symm ⟨t, h⟩ else t

theorem stretch_of_mem {t : ℝ} (h : t ∈ Ico 1 r) : stretch φ t = φ ⟨t, h⟩ := dif_pos h

theorem shrink_of_mem {t : ℝ} (h : t ∈ Ici 1) : shrink φ t = φ.symm ⟨t, h⟩ := dif_pos h

theorem one_lt_stretch (t : ℝ) (ht : 1 < t) : 1 < stretch φ t := by
  by_cases h : t ∈ Ico 1 r
  · rw [stretch_of_mem φ h]
    exact lt_of_le_of_lt (φ ⟨1, le_rfl, h.1.trans_lt h.2⟩).2
      (φ.strictMono (show (⟨1, le_rfl, h.1.trans_lt h.2⟩ : Ico 1 r) < ⟨t, h⟩ from ht))
  · rwa [stretch, dif_neg h]

theorem one_lt_shrink (t : ℝ) (ht : 1 < t) : 1 < shrink φ t := by
  rw [shrink_of_mem φ ht.le]
  exact lt_of_le_of_lt (φ.symm ⟨1, self_mem_Ici⟩).2.1
    (φ.symm.strictMono (show (⟨1, self_mem_Ici⟩ : Ici (1 : ℝ)) < ⟨t, ht.le⟩ from ht))

theorem shrink_stretch {t : ℝ} (h : t ∈ Ico 1 r) : shrink φ (stretch φ t) = t := by
  rw [stretch_of_mem φ h, shrink_of_mem φ (φ ⟨t, h⟩).2]
  exact congrArg Subtype.val (φ.symm_apply_apply ⟨t, h⟩)

theorem stretch_shrink {t : ℝ} (h : 1 ≤ t) : stretch φ (shrink φ t) = t := by
  rw [shrink_of_mem φ h, stretch_of_mem φ (φ.symm ⟨t, h⟩).2]
  exact congrArg Subtype.val (φ.apply_symm_apply ⟨t, h⟩)

theorem continuousOn_stretch : ContinuousOn (stretch φ) (Ico 1 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp φ.continuous).congr fun t => (stretch_of_mem φ t.2).symm

theorem continuousOn_shrink : ContinuousOn (shrink φ) (Ici 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp φ.symm.continuous).congr fun t => (shrink_of_mem φ t.2).symm

theorem stretch_one : stretch φ 1 = 1 := by
  by_cases h : (1 : ℝ) ∈ Ico 1 r
  · rw [stretch_of_mem φ h]
    refine le_antisymm ?_ (φ ⟨1, h⟩).2
    have h1 : (⟨1, h⟩ : Ico 1 r) ≤ φ.symm ⟨1, self_mem_Ici⟩ := (φ.symm ⟨1, self_mem_Ici⟩).2.1
    exact φ.le_symm_apply.1 h1
  · rw [stretch, dif_neg h]

theorem tendsto_stretch : Tendsto (stretch φ) (𝓝[>] 1) (𝓝 1) := by
  have hr : (1 : ℝ) ∈ Ico 1 r := by
    have h := (φ.symm ⟨1, self_mem_Ici⟩).2
    exact ⟨le_rfl, h.1.trans_lt h.2⟩
  have h := continuousOn_stretch φ 1 hr
  rw [ContinuousWithinAt, stretch_one] at h
  exact h.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hr.2) Ioo_subset_Ico_self))

theorem tendsto_shrink : Tendsto (shrink φ) (𝓝[>] 1) (𝓝 1) := by
  have h := continuousOn_shrink φ 1 self_mem_Ici
  have h1 : shrink φ 1 = 1 := by
    have hr : (1 : ℝ) ∈ Ico 1 r := by
      have h := (φ.symm ⟨1, self_mem_Ici⟩).2
      exact ⟨le_rfl, h.1.trans_lt h.2⟩
    conv_lhs => rw [← stretch_one φ]
    exact shrink_stretch φ hr
  rw [ContinuousWithinAt, h1] at h
  exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

end Heights

/-- The heights `[1, r)` are stretched to `[1, ∞)` by the function `t ↦ (r - 1) / (r - t)`. -/
def heights {r : ℝ} (hr : 1 < r) : Ico (1 : ℝ) r ≃o Ici (1 : ℝ) where
  toFun t := ⟨(r - 1) / (r - t), (one_le_div (sub_pos.2 t.2.2)).2 (by linarith [t.2.1])⟩
  invFun s := ⟨r - (r - 1) / s, by
    have hs : (1 : ℝ) ≤ s := s.2
    have h1 : (r - 1) / s ≤ r - 1 := div_le_self (by linarith) hs
    have h2 : 0 < (r - 1) / s := div_pos (by linarith) (one_pos.trans_le hs)
    exact ⟨by linarith, by linarith⟩⟩
  left_inv t := Subtype.ext (by
    have h1 : r - t ≠ 0 := (sub_pos.2 t.2.2).ne'
    have h2 : r - 1 ≠ 0 := (sub_pos.2 hr).ne'
    change r - (r - 1) / ((r - 1) / (r - t)) = t
    field_simp
    ring)
  right_inv s := Subtype.ext (by
    have hs : (s : ℝ) ≠ 0 := (one_pos.trans_le s.2).ne'
    have h2 : r - 1 ≠ 0 := (sub_pos.2 hr).ne'
    change (r - 1) / (r - (r - (r - 1) / s)) = s
    rw [sub_sub_cancel]
    field_simp)
  map_rel_iff' {a b} := by
    change (r - 1) / (r - a) ≤ (r - 1) / (r - b) ↔ (a : ℝ) ≤ b
    rw [div_le_div_iff_of_pos_left (sub_pos.2 hr) (sub_pos.2 a.2.2) (sub_pos.2 b.2.2),
      sub_le_sub_iff_left]

/-- The points outside the translates of the closed horoballs of the height `r` have a height less than
`r` in all coordinates. -/
theorem mem_truncatedSpace_iff {r : ℝ} {p : UpperHalfSpace} :
    p ∈ Cusp.truncatedSpace Γ (fun i => (fun p => g i • p) '' {p | r ≤ p.t}) ↔
      ∀ T ∈ coordinates Γ g, (T p).t < r := by
  constructor
  · rintro h _ ⟨γ, hγ, i, rfl⟩
    refine not_le.1 fun h1 => h γ⁻¹ (inv_mem hγ) i ⟨γ p, ⟨_, h1, ?_⟩, γ.symm_apply_apply p⟩
    exact (moebius (g i)).apply_symm_apply (γ p)
  · rintro h γ hγ i ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine (h _ ⟨γ⁻¹, inv_mem hγ, i, rfl⟩).not_ge (le_of_le_of_eq hq (congrArg UpperHalfSpace.t ?_))
    refine ((moebius (g i)).symm_apply_eq.2 ?_).symm
    exact γ.symm_apply_apply _

/-- The class of a point is in the image of this set only if the point is in it. -/
theorem mk_mem_image_iff {r : ℝ} {p : UpperHalfSpace} :
    Quotient.mk (orbitRel Γ UpperHalfSpace) p ∈ Quotient.mk (orbitRel Γ UpperHalfSpace) ''
        Cusp.truncatedSpace Γ (fun i => (fun p => g i • p) '' {p | r ≤ p.t}) ↔
      ∀ T ∈ coordinates Γ g, (T p).t < r := by
  constructor
  · rintro ⟨q, hq, h⟩ T hT
    obtain ⟨γ, rfl⟩ := Quotient.exact h
    have h1 := mem_truncatedSpace_iff.1 hq (T * γ⁻¹)
      ((mul_mem_coordinates_iff (inv_mem γ.2) T).2 hT)
    exact lt_of_eq_of_lt (congrArg (fun q => (T q).t) (γ.1.symm_apply_apply p).symm) h1
  · exact fun h => ⟨p, mem_truncatedSpace_iff.2 h, rfl⟩

variable {r : ℝ} (hg : HasDisjointTranslates Γ g) (φ : Ico (1 : ℝ) r ≃o Ici (1 : ℝ))

/-- The set of the classes of the points whose heights are less than `r`. -/
abbrev lowPart (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ) (r : ℝ) : Set (orbitRel.Quotient Γ UpperHalfSpace) :=
  Quotient.mk (orbitRel Γ UpperHalfSpace) ''
    Cusp.truncatedSpace Γ fun i => (fun p => g i • p) '' {p | r ≤ p.t}

include hg in
/-- The interior of the truncated orbit space consists of the classes of the points whose heights are
less than `r`. -/
theorem interior_truncation (hr : 1 < r) :
    interior (Quotient.mk (orbitRel Γ UpperHalfSpace) ''
        Cusp.truncatedSpace Γ fun i => (fun p => g i • p) '' {p | r < p.t}) = lowPart Γ g r := by
  have : ContinuousConstSMul Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous⟩
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Γ UpperHalfSpace)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hdisj := HasDisjointTranslates.isDisjoint hg
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal ?_ ?_)
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    refine mk_mem_image_iff.2 ?_
    rintro _ ⟨γ, hγ, i, rfl⟩
    refine not_le.1 fun h1 => ?_
    generalize hT : (moebius (g i))⁻¹ * γ = T at h1
    -- the points vertically above `p` are not in the truncation
    have hc : Continuous fun s : ℝ => Quotient.mk (orbitRel Γ UpperHalfSpace)
        (T.symm (raise (· + s) (T p))) := by
      refine hq.continuous.comp (T.symm.continuous.comp ?_)
      exact UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2
        (continuous_const.prodMk (continuous_const.max (continuous_const.add continuous_id)))
    have h0 : T.symm (raise (· + 0) (T p)) = p := T.symm_apply_eq.2 <| UpperHalfSpace.ext rfl <| by
      change max 1 ((T p).t + 0) = _
      rw [add_zero, max_eq_right (hr.le.trans h1)]
    have h2 := hc.continuousAt.eventually_mem (x := 0) (by rw [h0]; exact mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨s, ⟨y, hy, h3⟩, hs : 0 < s⟩ :=
      ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨δ, rfl⟩ := Quotient.exact h3
    refine hy (δ * γ⁻¹) (mul_mem δ.2 (inv_mem hγ)) i ⟨g i • raise (· + s) (T p), ⟨_, ?_, rfl⟩, ?_⟩
    · exact (lt_add_of_le_of_pos h1 hs).trans_le (le_max_right _ _)
    · rw [← hT]
      rfl
  · refine image_mono fun p hp γ hγ i h => hp γ hγ i (image_mono (image_mono ?_) h)
    exact fun q (hq : r < q.t) => hq.le
  · refine hq.isQuotientMap.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have hp' := mk_mem_image_iff.1 hp
    suffices ∀ᶠ q in 𝓝 p, ∀ T ∈ coordinates Γ g, (T q).t < r from
      this.mono fun q hq => mk_mem_image_iff.2 hq
    by_cases h : ∃ T ∈ coordinates Γ g, 1 < (T p).t
    · obtain ⟨T, hT, h1⟩ := h
      have hc : Continuous fun q => (T q).t :=
        UpperHalfSpace.isOpenEmbedding_coords.continuous.snd.comp T.continuous
      filter_upwards [hc.continuousAt.eventually_const_lt h1, hc.continuousAt.eventually_lt_const (hp' T hT)]
        with q h2 h3 S hS
      by_cases h4 : 1 < (S q).t
      · rwa [t_eq_of_one_lt hdisj hS hT h4 h2]
      · exact (not_lt.1 h4).trans_lt hr
    · push Not at h
      filter_upwards [Metric.ball_mem_nhds p (Real.log_pos hr)] with q hq T hT
      have h1 := (le_abs_self _).trans (UpperHalfSpace.abs_log_t_sub_log_t_le (T q) (T p))
      rw [T.dist_eq] at h1
      have h2 := Real.log_nonpos (T p).t_pos.le (h T hT)
      exact (Real.log_lt_log_iff (T q).t_pos (one_pos.trans hr)).1 (by linarith [Metric.mem_ball.1 hq])

theorem quotientPush_shrink_mem (y : orbitRel.Quotient Γ UpperHalfSpace) :
    quotientPush hg (one_lt_shrink φ) y ∈ lowPart Γ g r := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  refine mk_mem_image_iff.2 fun T hT => ?_
  have hr : 1 < r := (φ.symm ⟨1, self_mem_Ici⟩).2.1.trans_lt (φ.symm ⟨1, self_mem_Ici⟩).2.2
  by_cases h : 1 < (T p).t
  · rw [t_apply_push hg.isDisjoint (one_lt_shrink φ) hT h, shrink_of_mem φ h.le]
    exact (φ.symm _).2.2
  · exact (not_lt.1 ((one_lt_t_push_iff hg.isDisjoint (one_lt_shrink φ) hT p).not.2 h)).trans_lt hr

theorem quotientPush_shrink_stretch {x : orbitRel.Quotient Γ UpperHalfSpace} (hx : x ∈ lowPart Γ g r) :
    quotientPush hg (one_lt_shrink φ) (quotientPush hg (one_lt_stretch φ) x) = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  refine congrArg (Quotient.mk _) ((push_push hg.isDisjoint (one_lt_stretch φ) (one_lt_shrink φ) p).trans
    (push_eq_self hg.isDisjoint (fun t ht => one_lt_shrink φ _ (one_lt_stretch φ t ht)) fun T hT h => ?_))
  exact shrink_stretch φ ⟨h.le, mk_mem_image_iff.1 hx T hT⟩

theorem quotientPush_stretch_shrink (y : orbitRel.Quotient Γ UpperHalfSpace) :
    quotientPush hg (one_lt_stretch φ) (quotientPush hg (one_lt_shrink φ) y) = y := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  refine congrArg (Quotient.mk _) ((push_push hg.isDisjoint (one_lt_shrink φ) (one_lt_stretch φ) p).trans
    (push_eq_self hg.isDisjoint (fun t ht => one_lt_stretch φ _ (one_lt_shrink φ t ht)) fun T hT h => ?_))
  exact stretch_shrink φ h.le

theorem continuousOn_quotientPush_stretch :
    ContinuousOn (quotientPush hg (one_lt_stretch φ)) (lowPart Γ g r) := by
  intro x hx
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  refine (continuousAt_quotientPush hg _ (continuousAt_push hg.isDisjoint (one_lt_stretch φ)
    (tendsto_stretch φ) fun T hT h => ?_)).continuousWithinAt
  exact ((continuousOn_stretch φ).mono Ioo_subset_Ico_self).continuousAt
    (Ioo_mem_nhds h (mk_mem_image_iff.1 hx T hT))

theorem continuous_quotientPush_shrink : Continuous (quotientPush hg (one_lt_shrink φ)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  refine continuousAt_quotientPush hg _ (continuousAt_push hg.isDisjoint (one_lt_shrink φ)
    (tendsto_shrink φ) fun T hT h => ?_)
  exact (continuousOn_shrink φ).continuousAt (Ici_mem_nhds h)

end Published2.CuspPush
