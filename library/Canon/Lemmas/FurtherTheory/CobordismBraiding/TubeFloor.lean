/-
The tubes of a tangle near the bottom of the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StraightPresentation
import Canon.Lemmas.Knot.GaussLinking

/-!
# The floor of the cube

When the tubes of a tangle go straight into the cube at their ends, a thin layer at the bottom of
the cube contains nothing of them but the straight ends of the bottom components.
-/

open Set FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f k : ℕ}

/-- A point of a box of width and height two is read from the cube. -/
theorem coords3_boxToCube {S : TangleB (g + f) k} (hw : S.width = 2) (hh : S.height = 2)
    (q : ℝ × ℝ × ℝ) : Knot.coords3 (boxToCube S q) + (1, 0, 1) = q := by
  refine Prod.ext ?_ (Prod.ext (add_zero _) ?_)
  · show 2 * q.1 / S.width - 1 + 1 = q.1
    rw [hw]
    ring
  · show 2 * q.2.2 / S.height - 1 + 1 = q.2.2
    rw [hh]
    ring

/-- Below the height `ζ` over the bottom of the cube the tubes `K` and `J` consist of **straight
ends** of the tubes of bottom components. -/
structure HasStraightFloor (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space)
    (ζ : ℝ) : Prop where
  pos : 0 < ζ
  lt_half : ζ < 1 / 2
  straight : ∀ (i : Fin f) (w : ℂ), ∀ t ∈ Icc 0 ζ,
    K (.inr i) (t, w) = flatEnd (.inr i : ArcIndex g f) false w + t • vertical ∧
      K (.inr i) (1 - t, w) = flatEnd (.inr i : ArcIndex g f) true w + t • vertical
  arc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) 2 < ζ - 1 →
    (∃ i, a = .inr i) ∧ (t ∈ Ico 0 ζ ∨ 1 - t ∈ Ico 0 ζ)
  circle : ∀ j t w, ‖w‖ ≤ 2 → ζ - 1 ≤ J j (t, w) 2

/-- **There is a straight floor** under tubes which go straight into the cube. -/
theorem exists_hasStraightFloor {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
    {J : Fin k → ℝ × ℂ → Space} (hT : AreTubesOf S K J) {δ : ℝ} (hδ : 0 < δ)
    (hK : TubesStraight K (fun _ => 1) δ) : ∃ ζ < δ, HasStraightFloor K J ζ := by
  let η : ℝ := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  let C : Set Space := (⋃ a, K a '' (Icc η (1 - η) ×ˢ Metric.closedBall 0 2)) ∪
    ⋃ j, J j '' (Icc 0 1 ×ˢ Metric.closedBall 0 2)
  have hC : IsCompact C :=
    (isCompact_iUnion fun a => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (hT.1 a).1.continuous).union
    (isCompact_iUnion fun j => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (hT.2.1 j).1.continuous)
  have hC' : ∀ q ∈ C, -1 < q 2 := by
    rintro q (hq | hq) <;> obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hq
    · exact (abs_lt.1 (hT.2.2.2.1 a t ⟨hη.trans_le ht.1, by linarith [ht.2]⟩ w
        (mem_closedBall_zero_iff.1 hw)).2.2).1
    · exact (abs_lt.1 (hT.2.2.2.2.1 a t w (mem_closedBall_zero_iff.1 hw)).1.2.2).1
  obtain ⟨m, hm, hmC⟩ := hC.exists_forall_le'
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn hC'
  have hs : ∀ (i : Fin f) (w : ℂ) (t : ℝ), |t| < δ →
      K (.inr i) (t, w) = flatEnd (.inr i : ArcIndex g f) false w + t • vertical ∧
        K (.inr i) (1 - t, w) = flatEnd (.inr i : ArcIndex g f) true w + t • vertical :=
    fun i w t ht => by
      have e : inward (.inr i : ArcIndex g f) = vertical :=
        space_ext rfl rfl (neg_neg (1 : ℝ))
      obtain ⟨h1, -⟩ := hK (.inr i) w t ht
      obtain ⟨-, h2⟩ := hK (.inr i) w (-t) (by rwa [abs_neg])
      rw [e, one_mul] at h1 h2
      refine ⟨h1, h2.trans ?_⟩
      rw [neg_smul, sub_neg_eq_add]
  -- near its ends a tube stands on the floor or hangs from the ceiling
  have hend : ∀ (a : ArcIndex g f) (b : Bool) (w : ℂ) (t : ℝ), t < η →
      (flatEnd a b w + t • inward a : Space) 2 < min η (m + 1) - 1 →
        (∃ i, a = .inr i) ∧ t < min η (m + 1) := fun a b w t ht hz => by
    have hη' := min_le_left η (m + 1)
    rcases a with a | i
    · have hz' : 1 + t * -1 < min η (m + 1) - 1 := hz
      linarith
    · have hz' : -1 + t * - -1 < min η (m + 1) - 1 := hz
      exact ⟨⟨i, rfl⟩, by linarith⟩
  have hζ := min_le_right η (m + 1)
  refine ⟨min η (m + 1), (min_le_left _ _).trans_lt hηδ, lt_min hη (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun i w t ht => hs i w t ?_,
    fun a t ht w hw hz => ?_, fun j t w hw => ?_⟩
  · rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt hηδ)
  · rcases lt_or_ge t η with h0 | h0
    · obtain ⟨h1, -⟩ := hK a w t (by rw [abs_of_nonneg ht.1]; exact h0.trans hηδ)
      rw [h1, one_mul] at hz
      obtain ⟨hi, ht'⟩ := hend a false w t h0 hz
      exact ⟨hi, Or.inl ⟨ht.1, ht'⟩⟩
    rcases lt_or_ge (1 - η) t with h1 | h1
    · obtain ⟨-, h2⟩ := hK a w (t - 1) (by
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith)
      rw [add_sub_cancel, one_mul, sub_eq_add_neg, ← neg_smul, neg_sub] at h2
      rw [h2] at hz
      obtain ⟨hi, ht'⟩ := hend a true w (1 - t) (by linarith) hz
      exact ⟨hi, Or.inr ⟨by linarith [ht.2], ht'⟩⟩
    · have := hmC (K a (t, w)) (Or.inl (mem_iUnion.2
        ⟨a, (t, w), ⟨⟨h0, h1⟩, mem_closedBall_zero_iff.2 hw⟩, rfl⟩))
      have h2 : m ≤ K a (t, w) 2 := this
      linarith
  · have h2 : m ≤ J j (Int.fract t, w) 2 := hmC _ (Or.inr (mem_iUnion.2
      ⟨j, (Int.fract t, w), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        mem_closedBall_zero_iff.2 hw⟩, rfl⟩))
    rw [hT.periodic j hw t] at h2
    linarith

end FurtherTheory.FootSlide

end
