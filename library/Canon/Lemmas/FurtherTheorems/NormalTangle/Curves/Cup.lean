/-
Cups in every dimension.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.RegularCurve
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Strands
import Canon.Lemmas.Tangle.CupArc

/-!
# Cups

A planar arc with both ends at the top of the cube is a framed tangle from no points to two points
of opposite signs, in every dimension.

## Main results

* `FurtherTheorems.FramedCurves.isCup_cup`: it is a cup.
-/

open Set Filter Topology HigherBord TangleB.Curve
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ}

/-- The curve of a cup: it comes down on the left and goes up on the right. -/
def cupCurve (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (k + 2)) :=
  place (1 / 4 + 1 / 2 * smoothStep t) (1 - smoothHump t)

theorem cupCurve_eq : cupCurve k = fun t => place 0 0 + (1 / 4 + 1 / 2 * smoothStep t) • along k +
    (1 - smoothHump t) • up k :=
  funext fun _ => place_eq _ _

theorem contDiff_cupCurve : ContDiff ℝ ∞ (cupCurve k) := by
  rw [cupCurve_eq]
  exact (contDiff_const.add ((contDiff_const.add (contDiff_const.mul smoothStep_contDiff)).smul
    contDiff_const)).add ((contDiff_const.sub smoothHump_contDiff).smul contDiff_const)

theorem deriv_cupCurve (t : ℝ) : deriv (cupCurve k) t =
    (1 / 2 * deriv smoothStep t) • along k - deriv smoothHump t • up k := by
  rw [cupCurve_eq]
  have h1 := (((smoothStep_differentiableAt t).hasDerivAt.const_mul (1 / 2 : ℝ)).const_add
    (1 / 4 : ℝ)).smul_const (along k)
  have h2 := ((smoothHump_hasDerivAt t).differentiableAt.hasDerivAt.const_sub (1 : ℝ)).smul_const
    (up k)
  refine ((h1.const_add (place 0 0)).add h2).deriv.trans ?_
  rw [neg_smul, sub_eq_add_neg]

theorem inner_along_up : ⟪along k, up k⟫ = 0 := by
  rw [along, EuclideanSpace.inner_single_left, up, PiLp.single_apply,
    if_neg (Fin.castSucc_lt_last (Fin.last k)).ne, mul_zero]

theorem inner_along_along : ⟪along k, along k⟫ = 1 := by
  simp [along]

theorem inner_up_up : ⟪up k, up k⟫ = 1 := by
  simp [up]

theorem injective_cupCurve : Function.Injective (cupCurve k) := fun s t h => by
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) h
  simp only [cupCurve, place_row, place_height] at h1 h2
  exact smoothStep_smoothHump_injective (by linarith) (by linarith)

theorem isClosedEmbedding_cupCurve : IsClosedEmbedding (cupCurve k) := by
  refine .of_continuous_injective_isClosedMap contDiff_cupCurve.continuous injective_cupCurve ?_
  have hh : Continuous fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height := by fun_prop
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨contDiff_cupCurve.continuous,
    (tendsto_comap_iff.2 ?_).mono_right (comap_cocompact_le hh)⟩).isClosedMap
  have h : (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) ∘ cupCurve k =
      fun t => 1 - smoothHump t := funext fun t => place_height _ _
  rw [h]
  refine Tendsto.mono_right (y := atTop) ?_ atTop_le_cocompact
  rw [cocompact_eq_atBot_atTop]
  refine tendsto_sup.2 ⟨?_, ?_⟩
  · refine (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot (1 / 3 : ℝ)] with t ht
    rw [smoothHump_of_le ht, sub_eq_add_neg]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (2 / 3 : ℝ)] with t ht
    rw [smoothHump_of_ge ht, sub_sub_cancel]
    rfl

theorem deriv_cupCurve_ne_zero (t : ℝ) : deriv (cupCurve k) t ≠ 0 := fun h => by
  rw [deriv_cupCurve] at h
  have h1 := congrArg (fun x => ⟪along k, x⟫) h
  have h2 := congrArg (fun x => ⟪up k, x⟫) h
  simp only [inner_sub_right, real_inner_smul_right, inner_along_along, inner_up_up,
    inner_along_up, real_inner_comm (along k) (up k), inner_zero_right] at h1 h2
  rcases deriv_smoothStep_or_smoothHump_ne_zero t with h3 | h3
  · exact h3 (by linarith)
  · exact h3 (by linarith)

/-- The bases along a cup that starts at a point of the sign `s`. -/
def cupFrame (k : ℕ) (s : Bool) (t : ℝ) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  Fin.snoc (fun j => EuclideanSpace.single (depth j) 1) ((bif s then 1 else -1 : ℝ) •
    (deriv smoothHump t • along k + (1 / 2 * deriv smoothStep t) • up k))

variable (s : Bool) (t : ℝ)

theorem cupFrame_castSucc (j : Fin k) :
    cupFrame k s t j.castSucc = EuclideanSpace.single (depth j) 1 := by
  simp [cupFrame]

theorem cupFrame_last : cupFrame k s t (Fin.last k) = (bif s then 1 else -1 : ℝ) •
    (deriv smoothHump t • along k + (1 / 2 * deriv smoothStep t) • up k) := by
  simp [cupFrame]

theorem continuous_cupFrame : Continuous (cupFrame k s) := by
  refine continuous_pi fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    simp_rw [cupFrame_last]
    have h1 := smoothHump_contDiff.continuous_deriv (by simp)
    have h2 := smoothStep_contDiff.continuous_deriv (by simp)
    fun_prop
  | cast j =>
    simp_rw [cupFrame_castSucc]
    exact continuous_const

theorem inner_depth_along (j : Fin k) :
    ⟪(EuclideanSpace.single (depth j) 1 : EuclideanSpace ℝ (Fin (k + 2))), along k⟫ = 0 := by
  rw [along, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg, mul_zero]
  exact fun h => (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)

theorem inner_depth_up (j : Fin k) :
    ⟪(EuclideanSpace.single (depth j) 1 : EuclideanSpace ℝ (Fin (k + 2))), up k⟫ = 0 := by
  rw [up, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg, mul_zero]
  exact (Fin.castSucc_lt_last j.castSucc).ne

theorem inner_cupFrame (j : Fin (k + 1)) : ⟪deriv (cupCurve k) t, cupFrame k s t j⟫ = 0 := by
  rw [deriv_cupCurve, real_inner_comm]
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last]
    simp only [real_inner_smul_left, inner_add_left, inner_sub_right, real_inner_smul_right,
      inner_along_along, inner_up_up, inner_along_up, real_inner_comm (along k) (up k)]
    ring
  | cast j =>
    rw [cupFrame_castSucc, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_depth_along, inner_depth_up, mul_zero, mul_zero, sub_zero]

theorem linearIndependent_cupFrame : LinearIndependent ℝ (cupFrame k s t) := by
  have hs : (bif s then 1 else -1 : ℝ) ≠ 0 := by cases s <;> simp
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun j => ?_) fun i j hij => ?_
  · induction j using Fin.lastCases with
    | last =>
      rw [cupFrame_last]
      refine smul_ne_zero hs fun h => ?_
      have h1 := congrArg (fun x => ⟪along k, x⟫) h
      have h2 := congrArg (fun x => ⟪up k, x⟫) h
      simp only [inner_add_right, real_inner_smul_right, inner_along_along, inner_up_up,
        inner_along_up, real_inner_comm (along k) (up k), inner_zero_right] at h1 h2
      rcases deriv_smoothStep_or_smoothHump_ne_zero t with h3 | h3
      · exact h3 (by linarith)
      · exact h3 (by linarith)
    | cast j => simp [cupFrame_castSucc]
  · have key : ∀ j : Fin k, ⟪cupFrame k s t j.castSucc, cupFrame k s t (Fin.last k)⟫ = 0 :=
      fun j => by
        rw [cupFrame_castSucc, cupFrame_last, real_inner_smul_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, inner_depth_along, inner_depth_up]
        simp
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => exact (real_inner_comm _ _).trans (key j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact key i
      | cast j =>
        change ⟪cupFrame k s t i.castSucc, cupFrame k s t j.castSucc⟫ = 0
        have h : depth i ≠ depth j := fun h =>
          hij (congrArg _ (Fin.castSucc_injective _ (Fin.castSucc_injective _ h)))
        rw [cupFrame_castSucc, cupFrame_castSucc, EuclideanSpace.inner_single_left,
          PiLp.single_apply, if_neg h, mul_zero]

theorem cupFrame_of_le (ht : t ≤ 0) : cupFrame k s t = signFrame s := by
  have h : smoothHump =ᶠ[𝓝 t] id := by
    filter_upwards [Iio_mem_nhds (show t < 1 / 3 by linarith)] with r hr
    exact smoothHump_of_le (le_of_lt hr)
  have h' : smoothStep =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show t < 1 / 3 by linarith)] with r hr
    exact smoothStep_of_le (le_of_lt hr)
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last, signFrame_row, h.deriv_eq, h'.deriv_eq, deriv_id, deriv_const]
    simp [along]
  | cast j => rw [cupFrame_castSucc, signFrame_depth]

theorem cupFrame_of_ge (ht : 1 ≤ t) : cupFrame k s t = signFrame (!s) := by
  have h : smoothHump =ᶠ[𝓝 t] fun r => 1 - r := by
    filter_upwards [Ioi_mem_nhds (show 2 / 3 < t by linarith)] with r hr
    exact smoothHump_of_ge (le_of_lt hr)
  have h' : smoothStep =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds (show 2 / 3 < t by linarith)] with r hr
    exact smoothStep_of_ge (le_of_lt hr)
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last, signFrame_row, h.deriv_eq, h'.deriv_eq, deriv_const_sub, deriv_id'',
      deriv_const]
    cases s <;> simp [along]
  | cast j => rw [cupFrame_castSucc, signFrame_depth]

/-- The trivialisation of the normal bundle of a cup. -/
def cupFraming (k : ℕ) (s : Bool) : NormalFraming (k + 1) (range (cupCurve k)) :=
  .ofCurve contDiff_cupCurve isClosedEmbedding_cupCurve deriv_cupCurve_ne_zero (by simp)
    (continuous_cupFrame s) (linearIndependent_cupFrame s) (inner_cupFrame s)

theorem cupFraming_frame :
    (cupFraming k s).frame ⟨cupCurve k t, mem_range_self t⟩ = cupFrame k s t :=
  NormalFraming.ofCurve_frame ..

theorem cupCurve_of_le (ht : t ≤ 0) : cupCurve k t = place (1 / 4) (1 - t) := by
  rw [cupCurve, smoothStep_of_le (by linarith), smoothHump_of_le (by linarith), mul_zero, add_zero]

theorem cupCurve_of_ge (ht : 1 ≤ t) : cupCurve k t = place (3 / 4) t := by
  rw [cupCurve, smoothStep_of_ge (by linarith), smoothHump_of_ge (by linarith), sub_sub_cancel]
  norm_num

section Ends

variable {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Above the cube a cup consists of two vertical half-lines. -/
theorem isStandard_cup
    (hg : ∀ x (hx : x ∈ range (cupCurve k)), g x = (cupFraming k s).frame ⟨x, hx⟩) :
    IsStandard (range (cupCurve k)) g (Ici 1) [s, !s] := by
  have hg' : ∀ t, g (cupCurve k t) = cupFrame k s t := fun t =>
    (hg _ (mem_range_self t)).trans (cupFraming_frame s t)
  have h0 : ∀ {x : EuclideanSpace ℝ (Fin (k + 2))}, x height ∈ Ici 1 →
      x = place (1 / 4) (x height) → x = cupCurve k (1 - x height) := fun {x} hx e => by
    rw [cupCurve_of_le _ (sub_nonpos.2 hx), sub_sub_cancel]
    exact e
  have h1 : ∀ {x : EuclideanSpace ℝ (Fin (k + 2))}, x height ∈ Ici 1 →
      x = place (3 / 4) (x height) → x = cupCurve k (x height) := fun {x} hx e => by
    rw [cupCurve_of_ge _ hx]
    exact e
  refine ⟨[(1 / 4, s), (3 / 4, !s)], rfl, by norm_num, fun x hx => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    rcases le_or_gt t 0 with h | h
    · exact ⟨(1 / 4, s), by simp, by rw [cupCurve_of_le _ h, place_height]⟩
    rcases le_or_gt 1 t with h' | h'
    · exact ⟨(3 / 4, !s), by simp, by rw [cupCurve_of_ge _ h', place_height]⟩
    · have h2 : 1 ≤ 1 - smoothHump t := by simpa [cupCurve] using hx
      linarith [smoothHump_pos h h']
  · rintro ⟨p, hp, e⟩
    rcases List.mem_pair.1 hp with rfl | rfl
    · exact ⟨_, (h0 hx e).symm⟩
    · exact ⟨_, (h1 hx e).symm⟩
  · intro p hp e
    rcases List.mem_pair.1 hp with rfl | rfl
    · rw [h0 hx e, hg', cupFrame_of_le _ _ (sub_nonpos.2 hx)]
    · rw [h1 hx e, hg', cupFrame_of_ge _ _ hx]

/-- A cup does not reach the bottom of the cube. -/
theorem isStandard_cup_bottom : IsStandard (range (cupCurve k)) g (Iic 0) [] := by
  refine ⟨[], rfl, .nil, fun x hx => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    have h1 : 1 - smoothHump t ≤ 0 := by simpa [cupCurve] using hx
    rcases eq_or_ne t (1 / 2) with rfl | h2
    · rw [smoothHump_half] at h1
      norm_num at h1
    · linarith [smoothHump_lt_half h2]
  · rintro ⟨p, hp, -⟩
    exact absurd hp List.not_mem_nil
  · exact fun p hp => absurd hp List.not_mem_nil

end Ends

theorem exists_extension {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (F : NormalFraming (k + 1) S) :
    ∃ g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)),
      ∀ x (hx : x ∈ S), g x = F.frame ⟨x, hx⟩ := by
  classical
  exact ⟨fun x => if hx : x ∈ S then F.frame ⟨x, hx⟩ else 0, fun x hx => dif_pos hx⟩

/-- A cup whose left end has the sign `s`. -/
def cup (k : ℕ) (s : Bool) : FramedCurves k [] [s, !s] where
  carrier := range (cupCurve k)
  isClosed_carrier := isClosedEmbedding_cupCurve.isClosed_range
  mem_Ioo := by
    rintro _ ⟨t, rfl⟩ i
    induction i using Fin.lastCases with
    | last =>
      change cupCurve k t row ∈ _
      rw [cupCurve, place_row]
      constructor <;> linarith [smoothStep_nonneg t, smoothStep_le_one t]
    | cast j =>
      change cupCurve k t (depth j) ∈ _
      rw [cupCurve, place_depth]
      norm_num
  framing := cupFraming k s
  isUpright_bottom := isStandard_cup_bottom.isUpright (exists_extension _).choose_spec
  isUpright_top := (isStandard_cup s (exists_extension _).choose_spec).isUpright
    (exists_extension _).choose_spec
  hasSigns_bottom := isStandard_cup_bottom.hasSigns (exists_extension _).choose_spec self_mem_Iic
  hasSigns_top := (isStandard_cup s (exists_extension _).choose_spec).hasSigns
    (exists_extension _).choose_spec self_mem_Ici

theorem cup_frameAt : (cup k s).frameAt (cupCurve k t) = cupFrame k s t :=
  ((cup k s).frameAt_eq (x := cupCurve k t) ⟨t, rfl⟩).trans (cupFraming_frame s t)

/-- **Cups exist.** -/
theorem isCup_cup : (cup k s).IsCup := by
  have hm : ∀ x ∈ (cup k s).carrier, ∃ t, cupCurve k t = x := fun _ hx => hx
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ j
    obtain ⟨t, rfl⟩ := hm x hx
    have h : (cup k s).framing.frame ⟨cupCurve k t, hx⟩ = cupFrame k s t := cupFraming_frame s t
    rw [h, cupFrame_castSucc, sub_self]
    exact Submodule.zero_mem _
  · intro x hx j
    obtain ⟨t, rfl⟩ := hm x hx
    rw [cupCurve, place_depth]
  · have key : ∀ t, (∀ v ∈ tangentSpace (cup k s).carrier (cupCurve k t), v height = 0) ↔
        t = 1 / 2 := fun t => by
      change (∀ v ∈ tangentSpace (range (cupCurve k)) (cupCurve k t), v height = 0) ↔ _
      have hh : deriv (cupCurve k) t height = -deriv smoothHump t := by
        rw [deriv_cupCurve]
        simp [along, up, row, height, (Fin.castSucc_lt_last (Fin.last k)).ne']
      rw [tangentSpace_range contDiff_cupCurve isClosedEmbedding_cupCurve deriv_cupCurve_ne_zero]
      constructor
      · intro h
        have h1 := h _ (Submodule.mem_span_singleton_self _)
        rw [hh, neg_eq_zero] at h1
        by_contra h2
        rcases lt_or_gt_of_ne h2 with h2 | h2
        · exact (TangleB.deriv_smoothHump_pos h2).ne' h1
        · exact (TangleB.deriv_smoothHump_neg h2).ne h1
      · rintro rfl v hv
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
        have h1 : IsLocalMax smoothHump (1 / 2) := .of_forall fun r => by
          rcases eq_or_ne r (1 / 2) with rfl | h2
          · exact le_rfl
          · exact (smoothHump_lt_half h2).le.trans_eq smoothHump_half.symm
        rw [PiLp.smul_apply, hh, h1.deriv_eq_zero, neg_zero, smul_zero]
    refine ⟨cupCurve k (1 / 2), ⟨⟨_, rfl⟩, (key _).2 rfl⟩, ?_⟩
    rintro x ⟨hx, h⟩
    obtain ⟨t, rfl⟩ := hm x hx
    rw [(key t).1 h]

end FurtherTheorems.FramedCurves
