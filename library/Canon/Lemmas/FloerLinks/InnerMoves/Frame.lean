/-
A frame round the centre of a disc.
-/
import Canon.Lemmas.FloerLinks.SameLink.Grid
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# A frame round the centre of a disc

For finitely many points outside the interior of a round disc and finitely many others there are a
tilt and a small band round the centre with the following properties.  The band lies inside the
disc.  A small copy of the disc lies in the open band, and the tilt separates the first points and
the small copies of the others.  A radius to one of the first points leaves the band through a
level side.

## Main results

* `FloerLinks.InnerMoves.exists_frame`: the tilt and the band.
-/

open Set Filter Topology FoamCat

namespace FloerLinks.InnerMoves

open SameLink

/-- The band round the centre of the disc for the fixed points `F` and the shrunk points `S`. -/
theorem exists_frame {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (F S : Finset (ℝ × ℝ))
    (hF : ∀ z ∈ F, z ∉ interior (roundDisc o ρ)) :
    ∃ ε A M r₀ : ℝ, 0 < A ∧ 0 < M ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ x, x - o ∈ closedRegion (band ε (-A) A M) → x ∈ interior (roundDisc o ρ)) ∧
      (∀ p ∈ F, ∀ x ∈ segment ℝ o p,
        x - o ∈ closedRegion (band ε (-A) A M) → (x - o).2 ∈ Ioo (-M) M) ∧
      ∀ r ∈ Ioo 0 r₀,
        (∀ x ∈ roundDisc o ρ,
          AffineMap.homothety o r x - o ∈ openRegion (band ε (-A) A M)) ∧
        InjOn (tilt ε) ↑(F ∪ S.image (AffineMap.homothety o r)) := by
  classical
  have ho : o ∈ interior (roundDisc o ρ) := lt_mem_interior (by nlinarith [pow_pos hρ 2])
  obtain ⟨ε, hε⟩ := exists_tilt (insert o (F ∪ S))
  have hne : ∀ z ∈ F, tilt ε z - tilt ε o ≠ 0 := fun z hz h => hF z hz (by
    rw [hε (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) (Finset.mem_insert_self o _)
      (sub_eq_zero.1 h)]
    exact ho)
  -- the slopes of the radii
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ F, |p.2 - o.2| ≤ K * |tilt ε p - tilt ε o| := by
    refine ⟨∑ p ∈ F, |p.2 - o.2| / |tilt ε p - tilt ε o|,
      Finset.sum_nonneg fun p _ => div_nonneg (abs_nonneg _) (abs_nonneg _), fun p hp => ?_⟩
    exact (div_le_iff₀ (abs_pos.2 (hne p hp))).1 (Finset.single_le_sum
      (f := fun p => |p.2 - o.2| / |tilt ε p - tilt ε o|)
      (fun p _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hp)
  set M := ρ / (2 * (2 + |ε|)) with hMdef
  have hM : 0 < M := by positivity
  have hMρ : M * (2 + |ε|) < ρ := by
    rw [hMdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg ε]
  set A := M / (K + 2) with hAdef
  have hA : 0 < A := by positivity
  have hAK : A * (K + 2) = M := by rw [hAdef]; field_simp
  have hAM : A ≤ M := by nlinarith
  have hinside : ∀ x, x - o ∈ closedRegion (band ε (-A) A M) → x ∈ interior (roundDisc o ρ) := by
    intro x hx
    rw [mem_closedRegion_band, tilt_apply, mem_Icc, mem_Icc, Prod.fst_sub, Prod.snd_sub] at hx
    have h2 : |x.2 - o.2| ≤ M := abs_le.2 ⟨hx.2.1, hx.2.2⟩
    have hεy : |ε * (x.2 - o.2)| ≤ |ε| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)
    have h1 : |x.1 - o.1| ≤ A + |ε| * M := by
      rw [abs_le] at hεy ⊢
      exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    refine lt_mem_interior ?_
    nlinarith [sq_abs (x.1 - o.1), sq_abs (x.2 - o.2), abs_nonneg (x.1 - o.1),
      abs_nonneg (x.2 - o.2)]
  -- small radii separate and stay in the band
  have hsep : ∀ᶠ r in 𝓝 (0 : ℝ), r * (ρ * (1 + |ε|)) < A ∧ ∀ z ∈ F, ∀ v ∈ S,
      tilt ε o + r * (tilt ε v - tilt ε o) ≠ tilt ε z := by
    refine (Tendsto.eventually_lt_const (by simpa using hA)
      ((continuous_id.mul continuous_const).tendsto 0)).and ?_
    refine (Finset.eventually_all _).2 fun z hz => (Finset.eventually_all _).2 fun v _ =>
      (Continuous.tendsto (f := fun r : ℝ => tilt ε o + r * (tilt ε v - tilt ε o))
        (by fun_prop) 0).eventually_ne ?_
    simpa using fun h => hne z hz (sub_eq_zero.2 h.symm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsep
  refine ⟨ε, A, M, min δ 1, hA, hM, lt_min hδ one_pos, min_le_right _ _, hinside, ?_,
    fun r hr => ?_⟩
  · intro p hp x hx hxB
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hx
    rw [add_sub_cancel_left] at hxB ⊢
    rw [mem_closedRegion_band, map_smul, map_sub, smul_eq_mul] at hxB
    have ht : t * |tilt ε p - tilt ε o| ≤ A := by
      have := abs_le.2 ⟨hxB.1.1, hxB.1.2⟩
      rwa [abs_mul, abs_of_nonneg ht0] at this
    have hy : |t * (p.2 - o.2)| < M := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [mul_le_mul_of_nonneg_left (hK p hp) ht0, mul_le_mul_of_nonneg_left ht hK0]
    rw [mem_Ioo, ← abs_lt]
    simpa using hy
  · obtain ⟨hr0, hrδ⟩ := hr
    obtain ⟨hrA, hrz⟩ := hball (show dist r 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrδ.trans_le (min_le_left _ _))
    have htilt : ∀ v, tilt ε (AffineMap.homothety o r v) =
        tilt ε o + r * (tilt ε v - tilt ε o) := fun v => by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
        smul_eq_mul, add_comm]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        mem_openRegion_band, map_smul, tilt_apply, smul_eq_mul]
      simp only [Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, mem_Ioo]
      have hx' : (x.1 - o.1) ^ 2 + (x.2 - o.2) ^ 2 ≤ ρ ^ 2 := hx
      have h1 : |x.1 - o.1| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith) hρ.le
      have h2 : |x.2 - o.2| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith) hρ.le
      have h3 : |x.1 - o.1 + ε * (x.2 - o.2)| ≤ ρ * (1 + |ε|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)]
      have h4 : |r * (x.1 - o.1 + ε * (x.2 - o.2))| < A := by
        rw [abs_mul, abs_of_pos hr0]
        nlinarith [mul_le_mul_of_nonneg_left h3 hr0.le]
      have h5 : |r * (x.2 - o.2)| < M := by
        rw [abs_mul, abs_of_pos hr0]
        nlinarith [mul_le_mul_of_nonneg_left h2 hr0.le,
          mul_nonneg hr0.le (mul_nonneg hρ.le (abs_nonneg ε))]
      exact ⟨abs_lt.1 h4, abs_lt.1 h5⟩
    · intro a ha b hb hab
      simp only [Finset.coe_union, Finset.coe_image, mem_union, mem_image] at ha hb
      rcases ha with ha | ⟨v, hv, rfl⟩ <;> rcases hb with hb | ⟨w, hw, rfl⟩
      · exact hε (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)) hab
      · exact absurd ((htilt w).symm.trans hab.symm) (hrz a ha w hw)
      · exact absurd ((htilt v).symm.trans hab) (hrz b hb v hv)
      · rw [htilt, htilt, add_right_inj] at hab
        rw [hε (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))
          (sub_left_injective (mul_left_cancel₀ hr0.ne' hab))]

end FloerLinks.InnerMoves
