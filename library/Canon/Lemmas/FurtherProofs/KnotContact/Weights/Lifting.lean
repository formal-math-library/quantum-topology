/-
Lifts of paths to the angles of a periodic map.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ExtendFrom

/-!
# Lifts to angles

A continuous map from the space of `n` angles, with fibres the classes of a group of periods
between the whole turns and the double turns, is a covering of its image.  So paths in the image
lift, on intervals and on the whole line with limits at both ends.  Piecewise continuous paths with
one-sided limits have lifts of the same kind.

## Main definitions

* `KnotContact.IsAngleMap Φ Λ`: the map `Φ` has the group of periods `Λ`.

## Main results

* `KnotContact.IsAngleMap.isCoveringMap`: it is a covering of its image.
* `KnotContact.IsAngleMap.exists_lift`: paths on intervals lift.
* `KnotContact.IsAngleMap.exists_lifts`: piecewise continuous paths on the line lift.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

/-- The continuous map `Φ` of the space of `n` angles has the group of periods `Λ`, which consists
of whole turns and contains all double turns. -/
structure IsAngleMap {n : ℕ} {X : Type*} [TopologicalSpace X] (Φ : (Fin n → ℝ) → X)
    (Λ : AddSubgroup (Fin n → ℝ)) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous Φ
  /-- Its fibres are the classes of the group. -/
  eq_iff : ∀ {v w}, Φ v = Φ w ↔ w - v ∈ Λ
  /-- The periods are whole turns. -/
  exists_int : ∀ v ∈ Λ, ∀ j, ∃ m : ℤ, v j = m * (2 * Real.pi)
  /-- All double turns are periods. -/
  mem : ∀ m : Fin n → ℤ, (fun j ↦ m j * (4 * Real.pi)) ∈ Λ

namespace IsAngleMap

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Φ : (Fin n → ℝ) → X}
  {Λ : AddSubgroup (Fin n → ℝ)} (h : IsAngleMap Φ Λ)

include h

/-- All values are taken on a compact box. -/
theorem exists_mem_Icc (v : Fin n → ℝ) :
    ∃ w ∈ Icc (0 : Fin n → ℝ) fun _ ↦ 4 * Real.pi, Φ w = Φ v := by
  have hp : 0 < 4 * Real.pi := by positivity
  refine ⟨fun j ↦ v j - ⌊v j / (4 * Real.pi)⌋ * (4 * Real.pi), ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    h.eq_iff.2 ?_⟩
  · exact sub_nonneg.2 ((le_div_iff₀ hp).1 (Int.floor_le _))
  · have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (v j / (4 * Real.pi)))
    simp only
    linarith
  · convert h.mem fun j ↦ ⌊v j / (4 * Real.pi)⌋ using 1
    funext j
    simp

/-- The group of periods is discrete. -/
theorem isDiscrete : IsDiscrete (Λ : Set (Fin n → ℝ)) := by
  refine ⟨.of_forall_le_dist (r := 2 * Real.pi) (by positivity) fun v w hvw ↦ ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (Subtype.val_injective.ne hvw)
  obtain ⟨m, hm⟩ := h.exists_int _ (Λ.sub_mem v.2 w.2) j
  refine le_trans ?_ (dist_le_pi_dist v.1 w.1 j)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hj (sub_eq_zero.1 (by simpa using hm))
  rw [Real.dist_eq, ← Pi.sub_apply, hm, abs_mul, abs_of_pos (a := 2 * Real.pi) (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hm0)

variable [T2Space X]

/-- **The map is a covering of its image.** -/
theorem isCoveringMap : IsCoveringMap (rangeFactorization Φ) := by
  have hc : Continuous (rangeFactorization Φ) := h.continuous.subtype_mk _
  have hq : IsQuotientMap (rangeFactorization Φ) := by
    have hb : Continuous (rangeFactorization Φ ∘
        ((↑) : Icc (0 : Fin n → ℝ) (fun _ ↦ 4 * Real.pi) → Fin n → ℝ)) :=
      hc.comp continuous_subtype_val
    refine .of_comp continuous_subtype_val hc (hb.isClosedMap.isQuotientMap hb ?_)
    rintro ⟨_, v, rfl⟩
    obtain ⟨w, hw, hwv⟩ := h.exists_mem_Icc v
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩
  refine (hq.isAddQuotientCoveringMap_of_addSubgroup Λ h.isDiscrete fun {v w} ↦ ?_).isCoveringMap
  rw [← sub_eq_add_neg, ← h.eq_iff]
  exact Subtype.ext_iff

/-- The image is closed. -/
theorem isClosed_range : IsClosed (range Φ) := by
  have e : range Φ = Φ '' Icc (0 : Fin n → ℝ) fun _ ↦ 4 * Real.pi := by
    refine (image_subset_range _ _).antisymm' ?_
    rintro _ ⟨v, rfl⟩
    exact h.exists_mem_Icc v
  rw [e]
  exact (isCompact_Icc.image h.continuous).isClosed

/-- **Paths in the image lift.** -/
theorem exists_lift {S : Set ℝ} (hS : S.OrdConnected) {f : ℝ → X} (hf : ContinuousOn f S)
    (hr : ∀ s ∈ S, f s ∈ range Φ) :
    ∃ L : ℝ → Fin n → ℝ, ContinuousOn L S ∧ ∀ s ∈ S, Φ (L s) = f s := by
  classical
  obtain rfl | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, continuousOn_empty _, by simp⟩
  have hS' : Convex ℝ S := hS.convex
  have := hS'.contractibleSpace ⟨a, ha⟩
  have := hS'.locallyPathConnectedSpace
  let F : C(S, range Φ) := ⟨fun s ↦ ⟨f s, hr s s.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩
  obtain ⟨v, hv⟩ := hr a ha
  obtain ⟨L, ⟨-, hL⟩, -⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts F ⟨a, ha⟩ v
    (Subtype.ext hv)
  refine ⟨fun s ↦ if hs : s ∈ S then L ⟨s, hs⟩ else 0, ?_, fun s hs ↦ ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (L.continuous.congr fun s ↦ ?_)
    simp
  · simp only [dif_pos hs]
    exact congrArg Subtype.val (congrFun hL ⟨s, hs⟩)

/-- Paths in the image with limits at both ends lift to paths with limits. -/
theorem exists_lift_tendsto [RegularSpace X] {f : ℝ → X} (hf : Continuous f)
    (hr : ∀ s, f s ∈ range Φ) {a b : X} (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    ∃ (L : ℝ → Fin n → ℝ) (v w : Fin n → ℝ), Continuous L ∧ (∀ s, Φ (L s) = f s) ∧
      Tendsto L atBot (𝓝 v) ∧ Tendsto L atTop (𝓝 w) := by
  let I := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hI : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hc : ContinuousOn (f ∘ Real.tan) I :=
    hf.comp_continuousOn Real.continuousOn_tan_Ioo
  have hl : Tendsto (f ∘ Real.tan) (𝓝[>] (-(Real.pi / 2))) (𝓝 a) :=
    ha.comp Real.tendsto_tan_neg_pi_div_two
  have hu : Tendsto (f ∘ Real.tan) (𝓝[<] (Real.pi / 2)) (𝓝 b) :=
    hb.comp Real.tendsto_tan_pi_div_two
  obtain ⟨g, hg, hga, hgb, hgI⟩ : ∃ g : ℝ → X, ContinuousOn g (Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      g (-(Real.pi / 2)) = a ∧ g (Real.pi / 2) = b ∧ ∀ t ∈ I, g t = f (Real.tan t) :=
    ⟨_, continuousOn_Icc_extendFrom_Ioo hc hl hu, eq_lim_at_left_extendFrom_Ioo hI hl,
      eq_lim_at_right_extendFrom_Ioo hI hu, fun t ht ↦ extendFrom_extends hc t ht⟩
  have hat (s : ℝ) : g (Real.arctan s) = f s := by
    rw [hgI _ ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩, Real.tan_arctan]
  obtain ⟨G, hG, hG'⟩ := h.exists_lift ordConnected_Icc hg fun t ht ↦ by
    obtain rfl | h₁ := ht.1.eq_or_lt
    · rw [hga]
      exact h.isClosed_range.mem_of_tendsto ha (.of_forall hr)
    obtain rfl | h₂ := ht.2.eq_or_lt
    · rw [hgb]
      exact h.isClosed_range.mem_of_tendsto hb (.of_forall hr)
    rw [hgI t ⟨h₁, h₂⟩]
    exact hr _
  have hmem (s : ℝ) : Real.arctan s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan s).le, (Real.arctan_lt_pi_div_two s).le⟩
  refine ⟨fun s ↦ G (Real.arctan s), G (-(Real.pi / 2)), G (Real.pi / 2),
    hG.comp_continuous Real.continuous_arctan hmem, fun s ↦ (hG' _ (hmem s)).trans (hat s), ?_, ?_⟩
  · exact (hG _ (left_mem_Icc.2 hI.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot, .of_forall hmem⟩)
  · exact (hG _ (right_mem_Icc.2 hI.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop, .of_forall hmem⟩)

/-- **Piecewise continuous paths in the image lift**, with one-sided limits at the breaks. -/
theorem exists_lifts [RegularSpace X] : ∀ {k : ℕ} {x : Fin k → ℝ}, StrictMono x → ∀ {f : ℝ → X}
    {a b : X} {l r : Fin k → X}, (∀ s, (∀ i, s ≠ x i) → ContinuousAt f s ∧ f s ∈ range Φ) →
    Tendsto f atBot (𝓝 a) → Tendsto f atTop (𝓝 b) →
    (∀ i, Tendsto f (𝓝[<] x i) (𝓝 (l i)) ∧ Tendsto f (𝓝[>] x i) (𝓝 (r i))) →
    ∃ (L : ℝ → Fin n → ℝ) (top bot : Fin n → ℝ) (left right : Fin k → Fin n → ℝ),
      (∀ s, (∀ i, s ≠ x i) → ContinuousAt L s ∧ Φ (L s) = f s) ∧
      Tendsto L atTop (𝓝 top) ∧ Tendsto L atBot (𝓝 bot) ∧
      ∀ i, Tendsto L (𝓝[<] x i) (𝓝 (left i)) ∧ Tendsto L (𝓝[>] x i) (𝓝 (right i)) := by
  intro k
  induction k with
  | zero =>
    intro x _ f a b l r hf ha hb _
    obtain ⟨L, v, w, hL, hL', hv, hw⟩ := h.exists_lift_tendsto (f := f)
      (continuous_iff_continuousAt.2 fun s ↦ (hf s fun i ↦ i.elim0).1)
      (fun s ↦ (hf s fun i ↦ i.elim0).2) ha hb
    exact ⟨L, w, v, fun i ↦ i.elim0, fun i ↦ i.elim0, fun s _ ↦ ⟨hL.continuousAt, hL' s⟩, hw, hv,
      fun i ↦ i.elim0⟩
  | succ k ih =>
    intro x hx f a b l r hf ha hb hlr
    set p := x (Fin.last k)
    obtain ⟨hl, hr⟩ := hlr (Fin.last k)
    have hlt (i : Fin k) : x i.castSucc < p := hx (Fin.castSucc_lt_last i)
    have hle (i : Fin (k + 1)) : x i ≤ p := hx.monotone (Fin.le_last i)
    have hf' (s : ℝ) (hs : s ≠ p) (hs' : ∀ i : Fin k, s ≠ x i.castSucc) := hf s fun i ↦ by
      induction i using Fin.lastCases with
      | last => exact hs
      | cast i => exact hs' i
    have hrange {F : Filter ℝ} [F.NeBot] {c : X} (hF : Tendsto f F (𝓝 c))
        (hF' : ∀ᶠ s in F, ∀ i, s ≠ x i) : c ∈ range Φ :=
      h.isClosed_range.mem_of_tendsto hF (hF'.mono fun s hs ↦ (hf s hs).2)
    have hr' : r (Fin.last k) ∈ range Φ := hrange hr <| by
      filter_upwards [self_mem_nhdsWithin] with s (hs : p < s) i using ((hle i).trans_lt hs).ne'
    have hl' : l (Fin.last k) ∈ range Φ := hrange hl <| by
      refine eventually_all.2 fun i ↦ ?_
      obtain hi | hi := (hle i).lt_or_eq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hi)] with s hs using hs.ne'
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < p) using hi ▸ hs.ne
    set f₁ : ℝ → X := fun s ↦ if s < p then f s else l (Fin.last k) with hf₁
    set f₂ : ℝ → X := fun s ↦ if s ≤ p then r (Fin.last k) else f s with hf₂
    have e₁ {s : ℝ} (hs : s < p) : f₁ =ᶠ[𝓝 s] f :=
      mem_of_superset (Iio_mem_nhds hs) fun _ ht ↦ if_pos ht
    have e₁' {s : ℝ} (hs : p < s) : f₁ =ᶠ[𝓝 s] fun _ ↦ l (Fin.last k) :=
      mem_of_superset (Ioi_mem_nhds hs) fun _ (ht : p < _) ↦ if_neg ht.not_gt
    have e₂ {s : ℝ} (hs : p < s) : f₂ =ᶠ[𝓝 s] f :=
      mem_of_superset (Ioi_mem_nhds hs) fun _ (ht : p < _) ↦ if_neg ht.not_ge
    have e₂' {s : ℝ} (hs : s < p) : f₂ =ᶠ[𝓝 s] fun _ ↦ r (Fin.last k) :=
      mem_of_superset (Iio_mem_nhds hs) fun _ (ht : _ < p) ↦ if_pos ht.le
    have hp₁ : ContinuousAt f₁ p := by
      have e : f₁ p = l (Fin.last k) := if_neg (lt_irrefl p)
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩ <;> rw [ContinuousWithinAt, e]
      · exact hl.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (if_pos hs).symm)
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : p < s) using (if_neg hs.not_gt).symm)
    have hp₂ : ContinuousAt f₂ p := by
      have e : f₂ p = r (Fin.last k) := if_pos le_rfl
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩ <;> rw [ContinuousWithinAt, e]
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < p) using (if_pos hs.le).symm)
      · exact hr.congr' (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : p < s) using (if_neg hs.not_ge).symm)
    obtain ⟨L₁, top₁, bot₁, left₁, right₁, hL₁, -, hbot, hlr₁⟩ := ih (x := fun i ↦ x i.castSucc)
      (fun i j hij ↦ hx (Fin.castSucc_lt_castSucc_iff.2 hij)) (f := f₁) (a := a)
      (b := l (Fin.last k)) (l := fun i ↦ l i.castSucc) (r := fun i ↦ r i.castSucc) (fun s hs ↦ by
        obtain hsp | rfl | hsp := lt_trichotomy s p
        · exact ⟨(hf' s hsp.ne hs).1.congr (e₁ hsp).symm,
            (e₁ hsp).eq_of_nhds ▸ (hf' s hsp.ne hs).2⟩
        · exact ⟨hp₁, by simpa [hf₁] using hl'⟩
        · exact ⟨continuousAt_const.congr (e₁' hsp).symm, (e₁' hsp).eq_of_nhds ▸ hl'⟩)
      (ha.congr' (by filter_upwards [eventually_lt_atBot p] with s hs using (if_pos hs).symm))
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop p] with s hs using (if_neg hs.not_gt).symm))
      fun i ↦ ⟨(hlr i.castSucc).1.congr' ((e₁ (hlt i)).symm.filter_mono nhdsWithin_le_nhds),
        (hlr i.castSucc).2.congr' ((e₁ (hlt i)).symm.filter_mono nhdsWithin_le_nhds)⟩
    obtain ⟨L₂, bot₂, top₂, hc₂, hL₂, -, htop⟩ := h.exists_lift_tendsto (f := f₂)
      (a := r (Fin.last k)) (b := b) (continuous_iff_continuousAt.2 fun s ↦ by
        obtain hsp | rfl | hsp := lt_trichotomy s p
        · exact continuousAt_const.congr (e₂' hsp).symm
        · exact hp₂
        · exact (hf s fun i ↦ ((hle i).trans_lt hsp).ne').1.congr (e₂ hsp).symm)
      (fun s ↦ by
        obtain hsp | hsp := le_or_gt s p
        · rwa [show f₂ s = r (Fin.last k) from if_pos hsp]
        · exact (e₂ hsp).eq_of_nhds ▸ (hf s fun i ↦ ((hle i).trans_lt hsp).ne').2)
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot p] with s hs using (if_pos hs.le).symm))
      (hb.congr' (by
        filter_upwards [eventually_gt_atTop p] with s hs using (if_neg hs.not_ge).symm))
    let L : ℝ → Fin n → ℝ := fun t ↦ if t < p then L₁ t else L₂ t
    have E {s : ℝ} (hs : s < p) : L =ᶠ[𝓝 s] L₁ :=
      mem_of_superset (Iio_mem_nhds hs) fun _ ht ↦ if_pos ht
    have E' {s : ℝ} (hs : p < s) : L =ᶠ[𝓝 s] L₂ :=
      mem_of_superset (Ioi_mem_nhds hs) fun _ (ht : p < _) ↦ if_neg ht.not_gt
    refine ⟨L, top₂, bot₁, Fin.snoc left₁ (L₁ p),
      Fin.snoc right₁ (L₂ p), fun s hs ↦ ?_, htop.congr' ?_, hbot.congr' ?_, fun i ↦ ?_⟩
    · obtain hsp | hsp := (hs (Fin.last k)).lt_or_gt
      · have h' := hL₁ s fun i ↦ hs i.castSucc
        exact ⟨h'.1.congr (E hsp).symm, by
          rw [(E hsp).eq_of_nhds, h'.2, (e₁ hsp).eq_of_nhds]⟩
      · exact ⟨hc₂.continuousAt.congr (E' hsp).symm, by
          rw [(E' hsp).eq_of_nhds, hL₂, (e₂ hsp).eq_of_nhds]⟩
    · filter_upwards [eventually_gt_atTop p] with s hs using (if_neg hs.not_gt).symm
    · filter_upwards [eventually_lt_atBot p] with s hs using (if_pos hs).symm
    · induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        refine ⟨((hL₁ p fun i ↦ (hlt i).ne').1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
          (hc₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with s (hs : s < p) using (if_pos hs).symm
        · filter_upwards [self_mem_nhdsWithin] with s (hs : p < s) using (if_neg hs.not_gt).symm
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ⟨(hlr₁ i).1.congr' ((E (hlt i)).symm.filter_mono nhdsWithin_le_nhds),
          (hlr₁ i).2.congr' ((E (hlt i)).symm.filter_mono nhdsWithin_le_nhds)⟩

end IsAngleMap

end KnotContact

