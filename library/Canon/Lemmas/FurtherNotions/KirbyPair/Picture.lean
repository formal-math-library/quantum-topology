/-
The picture of a cancelling pair.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbyPair.Position
import Canon.Lemmas.FurtherNotions.KirbyRoute.OtherFoot
import Canon.Lemmas.FurtherNotions.KirbyRoute.Shown

/-!
# The picture of a cancelling pair

The bands without the cancelling pair have the same picture in both front boundaries, apart from the
two coupons of the new 1-handle, which have no legs.  The band of the new 2-handle adds one leg to
each of them.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPairPosition.isPicturePoint_iff`: the picture of the bands
  without the pair, in both front boundaries.
* `FurtherNotions.RelativeHandlebody.IsPairPosition.isPicturePoint_right_iff`: the picture without the
  core of the new 2-handle.
* `FurtherNotions.RelativeHandlebody.IsPairPosition.legCount_append`: the legs at the new 1-handle.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The frames of two families of bands together. -/
theorem Region.isFrame_append_iff {R : Region} {m n : ℕ} {g : Fin m → ℝ × ℝ → R.Front}
    {g' : Fin n → ℝ × ℝ → R.Front} {f : Space → Space} {v τ ν : Space} :
    R.IsFrame f (Fin.append g g') v τ ν ↔ R.IsFrame f g v τ ν ∨ R.IsFrame f g' v τ ν := by
  constructor
  · rintro ⟨i, s, k, hk, h, h'⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at h
      exact Or.inl ⟨i, s, k, hk, h, h'⟩
    | right i =>
      rw [Fin.append_right] at h
      exact Or.inr ⟨i, s, k, hk, h, h'⟩
  · rintro (⟨i, s, k, hk, h, h'⟩ | ⟨i, s, k, hk, h, h'⟩)
    · exact ⟨i.castAdd n, s, k, hk, by rwa [Fin.append_left], h'⟩
    · exact ⟨i.natAdd m, s, k, hk, by rwa [Fin.append_right], h'⟩

namespace IsPairPosition

variable {s t n : ℕ} {V V' : OneHandlebody s t} {φ : AttachingMap} {c : ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {k : ℝ × ℝ → V'.region.Front} {p v τ ν : Space}

section

variable (h : IsPairPosition V V' φ c g g' k)
include h

/-- The bands without the pair have the same frames in both front boundaries. -/
theorem isFrame_iff {f : Space → Space} :
    V'.region.IsFrame f g' v τ ν ↔ V.region.IsFrame f g v τ ν := by
  refine exists_congr fun i => exists_congr fun s => exists_congr fun κ => and_congr_right fun _ =>
    and_congr_left fun _ => Filter.eventually_congr ?_
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| < 1 :=
    (continuous_snd.abs.continuousAt (x := (s, (0 : ℝ)))).eventually_lt_const (by simp)
  filter_upwards [h2] with q hq
  rw [h.trace_eq i q.1 q.2 hq.le]

/-- The bands without the pair do not run through the new 1-handle. -/
theorem not_isFrame {e : Bool} (hv : ‖v‖ ≤ 2) : ¬ V'.region.IsFrame (φ e) g' v τ ν := by
  rintro ⟨i, s, κ, -, hκ, rfl, -⟩
  exact disjoint_left.1 (h.disjoint i s 0 (by simp)) hκ.self_of_nhds
    ⟨φ, rfl, e, _, mem_closedBall_zero_iff.2 hv, rfl⟩

/-- The bands without the pair have the same picture in both front boundaries. -/
theorem isPicturePoint_iff : V'.IsPicturePoint (cutRadius fun _ => c) g' p τ ν ↔
    V.IsPicturePoint (cutRadius fun _ => c) g p τ ν := by
  have hh := h.isAttached.height_eq
  constructor
  · intro hp
    cases hp with
    | outside hf hp =>
      exact .outside (h.isFrame_iff.1 hf) fun ψ hψ =>
        hp ψ (h.isAttached.feet_eq.ge (mem_insert_of_mem _ hψ))
    | floor hi hz hz' => exact .floor hi hz hz'
    | ceiling hi hz hz' =>
      rw [hh] at hz ⊢
      exact .ceiling hi hz hz'
  · intro hp
    cases hp with
    | outside hf hp =>
      have hf' := h.isFrame_iff.2 hf
      refine .outside hf' fun ψ hψ e => ?_
      obtain rfl | hψ := h.isAttached.feet_eq.le hψ
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨i, s, κ, -, hκ, h1, -⟩ := hf'
        have h2 := hκ.self_of_nhds
        rw [id, h1] at h2
        refine disjoint_left.1 (h.disjoint i s 0 (by simp)) h2 ⟨ψ, rfl, e, v, ?_, rfl⟩
        exact ball_subset_closedBall (ball_subset_ball (cutRadius_mem (φ := ψ) h.mem_Ioo e).2.le hv)
      · exact hp ψ hψ e
    | floor hi hz hz' => exact .floor hi hz hz'
    | ceiling hi hz hz' =>
      rw [← hh] at hz ⊢
      exact .ceiling hi hz hz'

/-- The bands without the pair are straight in the front boundary with the new 1-handle. -/
theorem isStraight_right : V'.IsStraight (cutRadius fun _ => c) g' := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, hc, δ, hδ, hr⟩, -⟩ := h.isStraightUp
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j s s' e => ?_, fun i => ?_⟩, hc, δ, hδ,
    fun ψ hψ e v τ ν hv hf => hr ψ hψ e v τ ν hv (Region.isFrame_append_iff.2 (Or.inl hf))⟩
  · simpa using h1 (i.castAdd 1)
  · simpa using h2 (i.castAdd 1)
  · exact Fin.append_left g' (fun _ : Fin 1 => k) i ▸ h3 (i.castAdd 1)
  · simpa using h4 (i.castAdd 1) (j.castAdd 1) s s' (by simpa using e)
  · simpa using h5 (i.castAdd 1)

/-- The bands without the pair have the same numbers of legs in both front boundaries. -/
theorem legCount_eq {ρ : AttachingMap → Bool → ℝ} (ψ : AttachingMap) (e top : Bool) :
    V'.legCount ρ g' ψ e top = V.legCount ρ g ψ e top := by
  simp only [OneHandlebody.legCount, OneHandlebody.legs, h.isFrame_iff]
  rw [h.isAttached.height_eq]

/-- The attaching map of the new 1-handle is not among the standard feet of either page. -/
theorem notMem_standardFeet (top : Bool) :
    φ ∉ if top then standardFeet t V'.height else standardFeet s 0 := by
  intro h1
  refine h.isAttached.notMem_feet ?_
  rw [h.isAttached.height_eq] at h1
  cases top
  exacts [Or.inl (Or.inl h1), Or.inr h1]

/-- The bands without the pair have no legs at the new 1-handle. -/
theorem legCount_eq_zero (e top : Bool) : V'.legCount (cutRadius fun _ => c) g' φ e top = 0 := by
  have h1 : V'.legs (cutRadius fun _ => c) g' φ e top = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro v ⟨hv, -, τ, ν, hf⟩
    exact h.not_isFrame (hv.trans_le (cutRadius_mem (φ := φ) h.mem_Ioo e).2.le) hf
  rw [OneHandlebody.legCount, h1, if_neg (h.notMem_standardFeet top), ncard_empty]

/-- The core of the new 2-handle crosses the page in the new 1-handle. -/
theorem exists_crossing (e : Bool) :
    ∃ v, ‖v‖ = cutRadius (fun _ => c) φ e ∧ φ e v ∈ V'.region.trace {k (0, 0)} := by
  obtain ⟨v, hv, h1⟩ := (h.exists_iff 0).2 ⟨0, by simp⟩
  cases e
  · exact ⟨v, hv, h1⟩
  · refine ⟨invert v, by rw [norm_invert, hv]; rfl, ?_⟩
    have h2 := (h.isStraightUp.1.isPicturePoint_invert (i := Fin.natAdd n 0) (y := 0)
      h.isAttached.mem_feet (e := false) hv (by rwa [Fin.append_right])).1
    rwa [Fin.append_right] at h2

/-- **The crossing.**  No other core runs through the new 1-handle, and the core of the new 2-handle
crosses the page only once. -/
theorem mem_trace_of_norm_eq {e : Bool} {i : Fin (n + 1)} {s : ℝ}
    (hv : ‖v‖ = cutRadius (fun _ => c) φ e)
    (hs : φ e v ∈ V'.region.trace {Fin.append g' (fun _ : Fin 1 => k) i (s, 0)}) :
    φ e v ∈ V'.region.trace {k (0, 0)} := by
  obtain ⟨w, hw, h1⟩ : ∃ w, ‖w‖ = c ∧
      φ false w ∈ V'.region.trace {Fin.append g' (fun _ : Fin 1 => k) i (s, 0)} := by
    cases e
    · exact ⟨v, hv, hs⟩
    · exact ⟨invert v, by rw [norm_invert, hv]; exact inv_inv c,
        (h.isStraightUp.1.isPicturePoint_invert h.isAttached.mem_feet hv hs).1⟩
  have hper := h.isStraightUp.1.isBandGerm.2.1 (Fin.natAdd n 0)
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left] at h1
    exact absurd ⟨φ, rfl, false, w, mem_closedBall_zero_iff.2 (hw.trans_le h.mem_Ioo.2.le), rfl⟩
      (disjoint_left.1 (h.disjoint i s 0 (by simp)) h1)
  | right i =>
    simp only [Fin.append_right] at h1 hs hper
    obtain ⟨m, rfl⟩ := (h.exists_iff s).1 ⟨w, hw, h1⟩
    have h2 : k (m, 0) = k (0, 0) := by
      simpa using apply_add_int_of_periodic hper m 0 0
    rwa [h2] at hs

/-- The band of the new 2-handle has one leg at each foot of the new 1-handle, above its coupon. -/
theorem legCount_append (e top : Bool) : V'.legCount (cutRadius fun _ => c)
    (Fin.append g' fun _ : Fin 1 => k) φ e top = if top then 1 else 0 := by
  have h3 := h.isStraightUp.2 φ (Or.inr (h.isAttached.handles_eq ▸ mem_insert _ _)) e
  rw [OneHandlebody.legCount, if_neg (h.notMem_standardFeet top), add_zero]
  cases top
  · rw [h3, ncard_empty]
    rfl
  · obtain ⟨w₀, h4, h5⟩ := h.exists_crossing false
    obtain ⟨v, hv, h6⟩ := h.exists_crossing e
    have hb : ∀ {w : Space} {e}, ‖w‖ = cutRadius (fun _ => c) φ e → w ∈ closedBall 0 2 :=
      fun {_ e} hw => mem_closedBall_zero_iff.2
        (hw.trans_le (cutRadius_mem (φ := φ) h.mem_Ioo e).2.le)
    have key : ∀ {w}, ‖w‖ = cutRadius (fun _ => c) φ e → φ e w ∈ V'.region.trace {k (0, 0)} →
        w = if e then invert w₀ else w₀ := fun hw h7 =>
      (Region.eq_or_eq_invert h.isAttached.mem_feet h.isAttached.mem_feet (hb hw) (hb h4) h7 h5).2
    refine (ncard_eq_one).2 ⟨v, eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · have h7 : φ e v ∈ V'.region.trace
          {Fin.append g' (fun _ : Fin 1 => k) (Fin.natAdd n 0) (0, 0)} := by rwa [Fin.append_right]
      obtain ⟨τ, ν, hf⟩ := OneHandlebody.exists_isFrame h.isStraightUp.1.isBandGerm
        h.isAttached.mem_feet (hb hv) h7
      obtain ⟨δ, hδ, h7⟩ := h.isStraightUp.1.exists_radial
      have h8 := (h7 φ h.isAttached.mem_feet e v τ ν (by simpa [hv] using hδ) hf).2.1
      refine ⟨hv, lt_of_not_ge fun h9 => ?_, τ, ν, hf⟩
      refine h3.le ⟨hv, ?_, τ, ν, hf⟩
      have h10 : v 2 ≠ 0 := fun h10 => (abs_nonneg (v 0)).not_gt (by simpa [h10] using h8)
      have h11 : v 2 ≤ 0 := by simpa [outward] using h9
      simpa [outward] using lt_of_le_of_ne h11 h10
    · rintro w ⟨hw, -, τ, ν, i, s, κ, -, hκ, rfl, -⟩
      rw [key hw (h.mem_trace_of_norm_eq hw hκ.self_of_nhds), key hv h6]

/-- The band of the new 2-handle adds its core to the picture. -/
theorem isPicturePoint_right_iff : V'.IsPicturePoint (cutRadius fun _ => c) g' p τ ν ↔
    V'.IsPicturePoint (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k) p τ ν ∧
      toCube V'.height p ∉ V'.coreSet (Fin.append g' fun _ : Fin 1 => k) (Fin.natAdd n 0) := by
  constructor
  · refine fun hp => ⟨?_, fun h1 => ?_⟩
    · cases hp with
      | outside hf hp => exact .outside (Region.isFrame_append_iff.2 (Or.inl hf)) hp
      | floor hi hz hz' => exact .floor hi hz hz'
      | ceiling hi hz hz' => exact .ceiling hi hz hz'
    · obtain ⟨y, hy⟩ := OneHandlebody.toCube_mem_coreSet_iff.1 h1
      obtain ⟨⟨i, s, κ, -, hκ, rfl, -⟩, -⟩ := hp.isFrame h.isStraight_right.isCut
        (V'.mem_region_carrier.1 hy.1.1)
      have h2 := h.isStraightUp.1.isBandGerm.2.2.2.1 (i.castAdd 1) (Fin.natAdd n 0) s y (by
        rw [Fin.append_left]
        exact hκ.self_of_nhds.2.symm.trans hy.2)
      exact absurd (congrArg Fin.val h2.1) (by simpa using i.2.ne)
  · rintro ⟨hp, h1⟩
    cases hp with
    | outside hf hp =>
      refine .outside ((Region.isFrame_append_iff.1 hf).resolve_right ?_) hp
      rintro ⟨i, s, κ, -, hκ, rfl, -⟩
      refine h1 (OneHandlebody.toCube_mem_coreSet_iff.2 ⟨s, ?_⟩)
      rw [Fin.append_right]
      exact hκ.self_of_nhds
    | floor hi hz hz' => exact .floor hi hz hz'
    | ceiling hi hz hz' => exact .ceiling hi hz hz'

end

end IsPairPosition

end FurtherNotions.RelativeHandlebody

end
