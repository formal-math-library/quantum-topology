/-
A crossing of pairs of strands under the arcs exchanges the handles of what is dug.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.ExchangeClass
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugComposite

/-!
# A crossing is an exchange of handles

Digging along framed tangles turns the braiding of two rows of pairs of strands into the exchange of
the two rows of handles of the bottom surface.

Route: the bottom arcs of a tangle with straight ends are slid along near the floor, while an
isotopy of the bottom square exchanges the feet.  The new tangle is the old one above the braid of
the feet.

## Main result

* `FurtherTheory.dugClass_braiding_comp`
-/

open CategoryTheory MonoidalCategory TangleB FiniteTypeFoundations StatementNotions Set
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheory

namespace FootSlide

/-- The times of the three parts of an exchange which ends at the height `ζ`. -/
def stage (ζ : ℝ) (k : Fin 3) (z : ℝ) : ℝ :=
  Real.smoothTransition (4 * z / ζ - ((k : ℕ) + 1))

theorem stage_of_le {ζ : ℝ} (hζ : 0 < ζ) (k : Fin 3) {z : ℝ} (hz : z ≤ ζ / 4) :
    stage ζ k z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 4 * z / ζ ≤ 1 := by
    rw [div_le_one hζ]
    linarith
  have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  linarith

theorem stage_of_ge {ζ : ℝ} (hζ : 0 < ζ) (k : Fin 3) {z : ℝ} (hz : ζ ≤ z) : stage ζ k z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : 4 ≤ 4 * z / ζ := by
    rw [le_div_iff₀ hζ]
    linarith
  have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
  linarith

theorem stage_mem (ζ : ℝ) (k : Fin 3) (z : ℝ) : stage ζ k z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_stage (ζ : ℝ) (k : Fin 3) : ContDiff ℝ ∞ (stage ζ k) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

theorem areStages_stage {ζ ζ' : ℝ} (hζ : 0 < ζ) (h : ζ ≤ ζ') : AreStages ζ' (stage ζ) where
  contDiff := contDiff_stage ζ
  mem := stage_mem ζ
  bot k z hz := stage_of_le hζ k (by linarith)
  top k z hz := stage_of_ge hζ k (h.trans hz)
  next k z hz := by
    refine Real.smoothTransition.one_of_one_le ?_
    by_contra hc
    refine hz (Real.smoothTransition.zero_of_nonpos ?_)
    rw [Fin.val_succ]
    rw [Fin.val_castSucc] at hc
    push_cast
    linarith

/-- The time, at the height `z + 1` over the floor, of an exchange which ends at the height `ζ`. -/
def exchangeTime (ζ : ℝ) : C(ℝ, I) where
  toFun z := ⟨(stage ζ 0 (z + 1) + stage ζ 1 (z + 1) + stage ζ 2 (z + 1)) / 3, by
    have h0 := stage_mem ζ 0 (z + 1)
    have h1 := stage_mem ζ 1 (z + 1)
    have h2 := stage_mem ζ 2 (z + 1)
    constructor <;> linarith [h0.1, h1.1, h2.1, h0.2, h1.2, h2.2]⟩
  continuous_toFun := by
    have h := fun k => (contDiff_stage ζ k).continuous
    fun_prop

theorem exchangeTime_of_le {ζ : ℝ} (hζ : 0 < ζ) {z : ℝ} (hz : z + 1 ≤ ζ / 4) :
    exchangeTime ζ z = 0 := by
  refine Subtype.ext ?_
  show (stage ζ 0 (z + 1) + stage ζ 1 (z + 1) + stage ζ 2 (z + 1)) / 3 = 0
  rw [stage_of_le hζ _ hz, stage_of_le hζ _ hz, stage_of_le hζ _ hz]
  norm_num

theorem exchangeTime_of_ge {ζ : ℝ} (hζ : 0 < ζ) {z : ℝ} (hz : ζ ≤ z + 1) :
    exchangeTime ζ z = 1 := by
  refine Subtype.ext ?_
  show (stage ζ 0 (z + 1) + stage ζ 1 (z + 1) + stage ζ 2 (z + 1)) / 3 = 1
  rw [stage_of_ge hζ _ hz, stage_of_ge hζ _ hz, stage_of_ge hζ _ hz]
  norm_num

/-- **The parts of the exchange** are its stages. -/
theorem partTime_exchangeTime {ζ : ℝ} (hζ : 0 < ζ) (z : ℝ) :
    partTime 0 (exchangeTime ζ z) = stage ζ 0 (z + 1) ∧
      partTime 1 (exchangeTime ζ z) = stage ζ 1 (z + 1) ∧
        partTime 2 (exchangeTime ζ z) = stage ζ 2 (z + 1) := by
  have e : 3 * (exchangeTime ζ z : ℝ) =
      stage ζ 0 (z + 1) + stage ζ 1 (z + 1) + stage ζ 2 (z + 1) := by
    show 3 * ((stage ζ 0 (z + 1) + stage ζ 1 (z + 1) + stage ζ 2 (z + 1)) / 3) = _
    ring
  have h0 := stage_mem ζ 0 (z + 1)
  have h1 := stage_mem ζ 1 (z + 1)
  have h2 := stage_mem ζ 2 (z + 1)
  have n0 : stage ζ 1 (z + 1) ≠ 0 → stage ζ 0 (z + 1) = 1 :=
    (areStages_stage hζ le_rfl).next 0 (z + 1)
  have n1 : stage ζ 2 (z + 1) ≠ 0 → stage ζ 1 (z + 1) = 1 :=
    (areStages_stage hζ le_rfl).next 1 (z + 1)
  -- a number is cut off at `0` and at `1`
  have cut : ∀ {x y : ℝ}, y ∈ Icc (0 : ℝ) 1 → (x = y ∨ x ≤ 0 ∧ y = 0 ∨ 1 ≤ x ∧ y = 1) →
      max 0 (min 1 x) = y := by
    rintro x y hy (rfl | ⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · rw [min_eq_right hy.2, max_eq_right hy.1]
    · rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]
    · rw [min_eq_left hx, max_eq_right zero_le_one]
  simp only [partTime, e, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  generalize stage ζ 0 (z + 1) = a at *
  generalize stage ζ 1 (z + 1) = b at *
  generalize stage ζ 2 (z + 1) = c at *
  have key : b = 0 ∧ c = 0 ∨ a = 1 ∧ c = 0 ∨ a = 1 ∧ b = 1 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · exact Or.inl ⟨hb, hc⟩
      · exact Or.inr (Or.inl ⟨n0 hb, hc⟩)
    · exact Or.inr (Or.inr ⟨n0 (by rw [n1 hc]; exact one_ne_zero), n1 hc⟩)
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨cut h0 (Or.inl (by ring)), cut h1 (Or.inr (Or.inl ⟨by linarith [h0.2], rfl⟩)),
      cut h2 (Or.inr (Or.inl ⟨by linarith [h0.2], rfl⟩))⟩
  · exact ⟨cut h0 (Or.inr (Or.inr ⟨by linarith [h1.1], rfl⟩)), cut h1 (Or.inl (by ring)),
      cut h2 (Or.inr (Or.inl ⟨by linarith [h1.2], rfl⟩))⟩
  · exact ⟨cut h0 (Or.inr (Or.inr ⟨by linarith [h2.1], rfl⟩)),
      cut h1 (Or.inr (Or.inr ⟨by linarith [h2.1], rfl⟩)), cut h2 (Or.inl (by ring))⟩

/-- The exchange at its time. -/
theorem exchangePath_exchangeTime {ζ : ℝ} (hζ : 0 < ζ) {s t : ℕ} (i : Fin (s + t)) (z : ℝ) :
    exchangePath s t i (exchangeTime ζ z) =
      if (i : ℕ) < s then
        (t * stage ζ 1 (z + 1), (stage ζ 2 (z + 1) - stage ζ 0 (z + 1)) / 2)
      else (-(s * stage ζ 1 (z + 1)), 0) := by
  obtain ⟨h0, h1, h2⟩ := partTime_exchangeTime hζ z
  rw [exchangePath, h0, h1, h2]

theorem contDiff_exchangePath_exchangeTime {ζ : ℝ} (hζ : 0 < ζ) {s t : ℕ} (i : Fin (s + t)) :
    ContDiff ℝ ∞ fun z => exchangePath s t i (exchangeTime ζ z) := by
  simp only [exchangePath_exchangeTime hζ]
  have h := fun k => (contDiff_stage ζ k).comp (contDiff_id.add (contDiff_const (c := (1 : ℝ))))
  split_ifs
  · exact (contDiff_const.mul (h 1)).prodMk (((h 2).sub (h 0)).div_const 2)
  · exact (contDiff_const.mul (h 1)).neg.prodMk contDiff_const

/-- The strands of the exchange follow the feet. -/
theorem slidStrand_exchangePath {ζ : ℝ} (hζ : 0 < ζ) {s t : ℕ} (i : Fin (s + t)) (b : Bool) :
    slidStrand (exchangePath s t) (exchangeTime ζ) i b = exchangeStrand s t (stage ζ) i (!b) := by
  funext z
  rw [slidStrand, exchangePath_exchangeTime hζ, exchangeStrand, sub_add_cancel]
  split_ifs <;> rfl

/-- **The exchange ends** with the two rows exchanged. -/
theorem exchangePath_one {s t : ℕ} (i : Fin (s + t)) :
    exchangePath s t i 1 = (((finAddFlip i : Fin (t + s)) : ℕ) - ((i : ℕ) : ℝ), 0) := by
  have h : ∀ k : ℕ, k ≤ 2 → partTime k 1 = 1 := fun k hk => by
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    rw [partTime, Set.Icc.coe_one, min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [exchangePath, h 0 (by norm_num), h 1 (by norm_num), h 2 le_rfl]
  obtain ⟨i, hi⟩ := i
  split_ifs with hs
  · rw [finAddFlip_apply_mk_left hs]
    simp
  · rw [finAddFlip_apply_mk_right (not_lt.1 hs) hi]
    simp [Nat.cast_sub (not_lt.1 hs)]

end FootSlide

open FootSlide

/-- **A crossing is an exchange of handles.**  Putting the braiding of two rows of pairs of strands
under a framed tangle exchanges the two rows of handles of the bottom surface of what is dug. -/
theorem dugClass_braiding_comp {s t g : ℕ} {v w u : FT} {F : w ⊗ v ⟶ u}
    (hv : v = FT.of (List.replicate s [true, false]).flatten)
    (hw : w = FT.of (List.replicate t [true, false]).flatten) {M : Cobordism g (t + s)}
    (hM : DugClass F (CobordismClass.mk M)) {φ : standardSurface (s + t) ≃ₜ standardSurface (s + t)}
    (hφ : SlidesHandles (exchangePath s t) φ) {N : Cobordism g (s + t)}
    {H : N.carrier ≃ₜ M.carrier} (ht : ∀ x, H (N.top x) = M.top x)
    (hs : ∀ p, H (N.side p) = M.side p)
    (hb : ∀ (x : standardSurface (s + t)) (y : standardSurface (t + s)), (y : Space) = φ x →
      H (N.bottom x) = M.bottom y) :
    DugClass ((β_ v w).hom ≫ F) (CobordismClass.mk N) := by
  subst hv hw
  obtain ⟨Φ, h1, h2, h3, h4, hφ⟩ := hφ
  have hΦ : SlidesFeet Φ (exchangePath s t) finAddFlip := ⟨⟨h1, h2, h3⟩, h4, exchangePath_one⟩
  -- a member with straight tubes, and what is dug from it evidently
  have hM' := hM
  obtain ⟨k, S, B, -, hF, hS, -⟩ := hM'
  obtain ⟨S, B, M', j, hF, hh, hS, hj⟩ := exists_straight hF hS.hasStandardEnds
  have hMM := hM.unique
    ⟨k, S, B, M', hF, hS.isSurgeryPresentation, isDugFrom_iff_isEvidentDig.2 ⟨j, hj⟩, rfl⟩
  obtain ⟨E, hE, -⟩ := Cobordism.equivalent_of_mk_eq hMM
  obtain ⟨hw, -, K, J, δ, hδ, hT, hK, hf, hfill⟩ := hS
  obtain ⟨ζ, hζδ, hζ⟩ := exists_hasStraightFloor hT hδ hK
  have hζ0 := hζ.pos
  -- the slide near the floor
  have hζ3 : 0 < ζ / 3 := by linarith
  have h0 : ∀ z < ζ / 12 - 1, exchangeTime (ζ / 3) z = 0 := fun z hz =>
    exchangeTime_of_le hζ3 (by linarith)
  have h1 : ∀ z, ζ / 3 - 1 ≤ z → exchangeTime (ζ / 3) z = 1 := fun z hz =>
    exchangeTime_of_ge hζ3 (by linarith)
  have h0' : exchangeTime (ζ / 3) (-1) = 0 := h0 _ (by linarith)
  have h1' : exchangeTime (ζ / 3) 1 = 1 := h1 _ (by linarith [hζ.lt_half])
  obtain ⟨S', hS', hT'⟩ := hΦ.exists_isSlidAlong hw hh hT hζ (ζ' := ζ / 3) (by linarith) h0' h1
    (contDiff_exchangePath_exchangeTime hζ3)
    fun i t ht h => hf i t ht (h.imp (fun h => h.trans hζδ) fun h => by linarith)
  have hsurg : IsSurgeryOn S' (hΦ.slidTangle h0' h1' B) :=
    ⟨_, J, hT', hΦ.isFilledBy hT hζ h0' h1' (fun z hz => h1 z (by linarith)) hfill⟩
  have hdug : IsDugFrom N (hΦ.slidTangle h0' h1' B) :=
    hΦ.isDugFrom h0' h1' (isDugFrom_iff_isEvidentDig.2 ⟨j, hj⟩) hφ (H := H.trans E)
      (fun x => (congrArg E (ht x)).trans (hE _)) (fun p => (congrArg E (hs p)).trans (hE _))
      fun x y hxy => (congrArg E (hb x y hxy)).trans (hE _)
  refine ⟨k, S', _, N, ?_, hsurg, hdug, rfl⟩
  -- the class of the slid tangle
  have hends : S'.HasEnds ((FT.of (List.replicate s [true, false]).flatten ⊗
      FT.of (List.replicate t [true, false]).flatten : FT)) u := by
    obtain ⟨ht, hb⟩ := boundary_signs_of_isSurgeryPresentation hsurg
    refine ⟨hb.trans ?_, ht.trans hM.signs_eq.2.symm⟩
    rw [List.replicate_add, List.flatten_append]
    rfl
  refine hS'.isMember_comp hΦ.first exchangePath_one (contDiff_exchangePath_exchangeTime hζ3) hw hh
    (hasVerticalEnds_of_straight hw hh hT hδ hK) (fun i => ⟨ζ, hζ0, fun t ht => ?_⟩)
    (hasFloorStrands_of_straight hw hh hT hζ hζδ hf) (η := ζ / 12) (ζ₀ := ζ / 3) (ζ₁ := ζ / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) h0 h1 hF hends
    fun X hXw hXh hoc hfr => isMember_braiding_of_exchangeStrand (half_pos hζ0)
      (areStages_stage hζ3 (by linarith)) hXw hXh (hoc.trans ?_) (hfr.trans ?_)
  · rcases ht with ht | ht
    · exact hf i t ⟨ht.1, by linarith [ht.2, hζ.lt_half]⟩ (Or.inl (ht.2.trans_lt hζδ))
    · exact hf i t ⟨by linarith [ht.1, hζ.lt_half], ht.2⟩ (Or.inr (by linarith [ht.1]))
  · refine iUnion_congr fun i => ?_
    rw [← Bool.involutive_not.surjective.iUnion_comp]
    exact iUnion_congr fun b => by rw [slidStrand_exchangePath hζ3, Bool.not_not]
  · refine iUnion_congr fun i => ?_
    rw [← Bool.involutive_not.surjective.iUnion_comp]
    exact iUnion_congr fun b => by rw [slidStrand_exchangePath hζ3, Bool.not_not]

end FurtherTheory

end
