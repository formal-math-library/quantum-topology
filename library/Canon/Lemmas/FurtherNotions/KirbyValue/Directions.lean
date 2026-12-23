/-
The value of a family of bands does not depend on the directions of the bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.Turn
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedBands

/-!
# The value of bands with other directions

The picture of a straight family of bands with other directions of the cores is the picture of the
given family with some ribbons run backwards.  So both families have the same value.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.turn`: the statement above.
-/

open Set Metric CategoryTheory RibbonGraphB

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyValue

variable {s t n : ℕ} {κ : Fin n → ℝ}

namespace OneHandlebody

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}

namespace ArcSystem

variable (S : V.ArcSystem ρ g) (κ)

/-- The points of the arcs whose cores are run backwards. -/
def turned : Set (ℝ × ℝ × ℝ) :=
  ⋃ r ∈ {r | κ (S.core r) = -1}, S.strand r '' Icc 0 1

/-- The points of the other arcs, and the points below and above the slab. -/
def kept : Set (ℝ × ℝ × ℝ) :=
  (⋃ r ∈ {r | κ (S.core r) ≠ -1}, S.strand r '' Icc 0 1) ∪
    {q | q.2.2 ≤ 1 / (V.height + 2) ∨ (V.height + 1) / (V.height + 2) ≤ q.2.2}

/-- The two parts of the picture are closed and disjoint, and the arcs that are turned lie in the
open cube. -/
theorem isPair : IsPair (S.turned κ) (S.kept κ) := by
  have h1 := S.finite
  have h2 (A : Set S.ι) : IsClosed (⋃ r ∈ A, S.strand r '' Icc 0 1) :=
    (toFinite A).isClosed_biUnion fun r _ =>
      (isCompact_Icc.image (S.contDiff_strand r).continuous).isClosed
  refine ⟨h2 _, (h2 _).union ?_, ?_, ?_⟩
  · exact (isClosed_le (continuous_snd.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
  · refine disjoint_left.2 fun q hq hq' => ?_
    simp only [turned, mem_iUnion] at hq
    obtain ⟨r, hr, σ, hσ, rfl⟩ := hq
    have h3 := S.mem_carrier (S.param_mem (r := r) hσ)
    have h4 : 0 < V.height + 2 := by linarith [V.height_pos]
    obtain hq' | hq' | hq' := hq'
    · simp only [mem_iUnion] at hq'
      obtain ⟨r', hr', σ', hσ', h5⟩ := hq'
      exact hr' ((S.eq_of_eq r' r _ (S.param_mem hσ') _ (S.param_mem hσ)
        (V.injective_toCube h5)).1 ▸ hr)
    · have h5 := (div_le_div_iff_of_pos_right h4).1 hq'
      linarith [h3.1]
    · have h5 := (div_le_div_iff_of_pos_right h4).1 hq'
      linarith [h3.2]
  · simp only [turned, iUnion_subset_iff]
    rintro r - _ ⟨σ, hσ, rfl⟩
    have h3 := S.mem_carrier (S.param_mem (r := r) hσ)
    exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The points below and above the slab belong to the second part. -/
theorem toCube_mem_kept {p : Space} (hp : p 2 ≤ 0 ∨ V.height ≤ p 2) :
    toCube V.height p ∈ S.kept κ := by
  have h1 : 0 < V.height + 2 := by linarith [V.height_pos]
  exact Or.inr (hp.imp (fun h => (div_le_div_iff_of_pos_right h1).2 (by linarith))
    fun h => (div_le_div_iff_of_pos_right h1).2 (by linarith))

/-- Every point of an arc lies on its strand in the cube. -/
theorem exists_strand_eq {r : S.ι} {y : ℝ} (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    ∃ σ ∈ Icc (0 : ℝ) 1, S.strand r σ = toCube V.height (S.curve r y) := by
  have h1 := sub_pos.2 (S.lt r)
  refine ⟨(y - S.stop r false) / (S.stop r true - S.stop r false),
    ⟨div_nonneg (sub_nonneg.2 hy.1) h1.le, (div_le_one h1).2 (by linarith [hy.2])⟩, ?_⟩
  rw [strand, param, div_mul_cancel₀ _ h1.ne', add_sub_cancel]

/-- A visible point of a core lies in the first set when the core is run backwards. -/
theorem mem_turned_iff (hg : V.IsStraight ρ g) {p τ ν : Space} (h : V.region.IsFrame id g p τ ν)
    (hp : ∀ φ ∈ V.region.feet, ∀ d, p ∉ φ d '' ball 0 (ρ φ d)) {i : Fin n} {x : ℝ}
    (hx : p ∈ V.region.trace {g i (x, 0)}) :
    toCube V.height p ∈ S.turned κ ↔ κ i = -1 := by
  obtain ⟨r, y, hy, rfl, -⟩ := S.exists_eq_of_isFrame hg h hp
  obtain ⟨rfl, -⟩ := hg.isBandGerm.2.2.2.1 _ _ _ _ (hx.2.symm.trans (S.mem_trace hy).2)
  simp only [turned, mem_iUnion]
  constructor
  · rintro ⟨r', hr', σ, hσ, h1⟩
    rwa [← (S.eq_of_eq r' r _ (S.param_mem hσ) _ hy (V.injective_toCube h1)).1]
  · exact fun h1 => ⟨r, h1, S.exists_strand_eq hy⟩

end ArcSystem

/-- The points of a picture lie on the cores, or on the legs below and above the slab, which do not
depend on the bands. -/
theorem IsPicturePoint.isFrame_or (hρ : V.IsCut ρ) {p τ ν : Space}
    (h : V.IsPicturePoint ρ g p τ ν) :
    (V.region.IsFrame id g p τ ν ∧ ∀ φ ∈ V.region.feet, ∀ d, p ∉ φ d '' ball 0 (ρ φ d)) ∨
      (p 2 ≤ 0 ∨ V.height ≤ p 2) ∧ ∀ g' : Fin n → ℝ × ℝ → V.region.Front,
        V.IsPicturePoint ρ g' p τ ν := by
  cases h with
  | outside h hp => exact Or.inl ⟨h, hp⟩
  | @floor i hi d z hz hz' =>
    have h1 := (hρ.mem (standardFoot i 0) (Or.inl (Or.inl ⟨i, hi, rfl⟩)) d).1
    refine Or.inr ⟨Or.inl ?_, fun _ => .floor hi hz hz'⟩
    rw [raise_apply_two, standardFoot_apply_two, PiLp.zero_apply]
    linarith
  | @ceiling i hi d z hz hz' =>
    have h1 := (hρ.mem (standardFoot i V.height) (Or.inr ⟨i, hi, rfl⟩) d).1
    refine Or.inr ⟨Or.inr ?_, fun _ => .ceiling hi hz hz'⟩
    rw [raise_apply_two, standardFoot_apply_two, PiLp.zero_apply]
    linarith

variable {C : Type*} [Category C] (X : C) (u : AttachingMap → Bool → Arrow C)

/-- The points of the picture of bands with other directions. -/
theorem picture_turn_subset (hρ : V.IsCut ρ) (hκ : ∀ i, κ i = 1 ∨ κ i = -1) {P : Set (ℝ × ℝ × ℝ)}
    (h1 : ∀ p τ ν i x, V.region.IsFrame id g p τ ν →
      (∀ φ ∈ V.region.feet, ∀ d, p ∉ φ d '' ball 0 (ρ φ d)) → p ∈ V.region.trace {g i (x, 0)} →
        (toCube V.height p ∈ P ↔ κ i = -1))
    (h2 : ∀ p : Space, p 2 ≤ 0 ∨ V.height ≤ p 2 → toCube V.height p ∉ P) :
    (V.picture ρ (fun i q => g i (κ i * q.1, q.2)) X u).1 ⊆
      (turnFigure P (V.picture ρ g X u)).1 := by
  classical
  rintro _ ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
  obtain ⟨h, hp⟩ | ⟨h3, hp⟩ := hp.isFrame_or hρ
  · obtain ⟨i, x, hx, h3⟩ := h.exists_core (Equiv.refl _) hκ
    have h4 := h1 p _ _ i x h3 hp hx
    refine ⟨p, κ i • τ, ν, .outside h3 hp, a, ha, b, hb, κ i * k,
      Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · change (if toCube V.height p ∈ P then _ else _) = _
      obtain h5 | h5 := hκ i
      · rw [if_neg fun h6 => by linarith [h4.1 h6], h5, one_smul]
      · rw [if_pos (h4.2 h5), h5, neg_one_smul, map_neg, smul_neg]
    · obtain h5 | h5 := hκ i <;> simp [h5]
  · exact ⟨_, _, _, hp g, a, ha, b, hb, k, Prod.ext rfl (Prod.ext (if_neg (h2 _ h3)) rfl)⟩

/-- The picture of bands with other directions is the picture of the given bands with some ribbons
run backwards. -/
theorem picture_turn (hg : V.IsStraight ρ g) (hκ : ∀ i, κ i = 1 ∨ κ i = -1)
    (S : V.ArcSystem ρ g) : V.picture ρ (fun i q => g i (κ i * q.1, q.2)) X u =
      turnFigure (S.turned κ) (V.picture ρ g X u) := by
  classical
  have h1 (p : Space) (hp : p 2 ≤ 0 ∨ V.height ≤ p 2) : toCube V.height p ∉ S.turned κ := fun h =>
    (S.isPair κ).disjoint.le_bot ⟨h, S.toCube_mem_kept κ hp⟩
  refine Prod.ext (Subset.antisymm ?_ fun z hz => ?_) rfl
  · exact picture_turn_subset X u hg.isCut hκ
      (fun _ _ _ _ _ h hp hx => S.mem_turned_iff κ hg h hp hx) h1
  · have h2 : (fun i q => (fun i q => g i (κ i * q.1, q.2)) i (κ i * q.1, q.2)) = g := by
      funext i q
      obtain h | h := hκ i <;> simp [h]
    have h3 := picture_turn_subset (g := fun i q => g i (κ i * q.1, q.2)) X u hg.isCut hκ
      (P := S.turned κ) (fun p τ ν i x h hp hx => by
        obtain ⟨_, _, -, h4⟩ := h.exists_core (Equiv.refl _) hκ
        exact S.mem_turned_iff κ hg h4 hp hx) h1
    rw [h2] at h3
    have h4 := h3 hz
    change (z.1, if z.1 ∈ S.turned κ then -(if z.1 ∈ S.turned κ then -z.2.1 else z.2.1) else
      if z.1 ∈ S.turned κ then -z.2.1 else z.2.1, z.2.2) ∈
        (V.picture ρ (fun i q => g i (κ i * q.1, q.2)) X u).1 at h4
    split_ifs at h4
    · rwa [neg_neg] at h4
    · exact h4

/-- **The value does not depend on the directions of the bands.** -/
theorem HasValue.turn {a : Combination s t} (ha : V.HasValue ρ g a) (hg : V.IsStraight ρ g)
    (hup : ∀ φ ∈ V.handles, IsUpright φ) (hκ : ∀ i, κ i = 1 ∨ κ i = -1) :
    V.HasValue ρ (fun i q => g i (κ i * q.1, q.2)) a := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  have hu' : V.IsPlugged ρ (fun i q => g i (κ i * q.1, q.2)) ι u := ⟨hu.1, hu.2, fun j e => by
    have h1 (top : Bool) : V.legCount ρ (fun i q => g i (κ i * q.1, q.2)) (ι j) e top =
        V.legCount ρ g (ι j) e top := by
      rw [legCount, legCount]
      exact congrArg (fun A => ncard A + _) (legs_turn ρ (Equiv.refl _) hκ _ _ _)
    rw [hu.colour_eq, h1, h1]⟩
  obtain ⟨D', hD'⟩ := (hg.turn (Equiv.refl _) hκ).exists_isDrawn hup rfl hu'.isColouring
  refine ⟨N, ι, u, D', hu', hD', ?_⟩
  obtain ⟨S⟩ := hg.nonempty_arcSystem (V.isUpright_of_mem_feet hup)
  have h1 : D'.figure = turnFigure (S.turned κ) D.figure := by
    rw [hD, ← picture_turn _ _ hg hκ S]
    exact hD'
  have h2 : IsSplit (KirbyPlug.strands 1) (S.turned κ) (S.kept κ) D := by
    constructor
    · rw [hD]
      rintro _ ⟨p, τ, ν, -, a, -, b, -, k, rfl⟩
      rfl
    · rw [hD]
      rintro _ ⟨p, τ, ν, hp, a, -, b, -, k, rfl⟩
      obtain ⟨h, hp⟩ | ⟨h, -⟩ := hp.isFrame_or hg.isCut
      · obtain ⟨r, y, hy, rfl, -⟩ := S.exists_eq_of_isFrame hg h hp
        by_cases h3 : κ (S.core r) = -1
        · exact Or.inl ((S.mem_turned_iff κ hg h hp (S.mem_trace hy)).2 h3)
        · exact Or.inr (Or.inl (mem_biUnion (x := r) h3 (S.exists_strand_eq hy)))
      · exact Or.inr (S.toCube_mem_kept κ h)
  rw [closedVal, closedVal, presentedVal_eq_of_turnFigure h2 (S.isPair κ) h1]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
