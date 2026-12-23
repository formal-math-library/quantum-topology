/-
The gain of one power of the normal coordinate near the edge off the knot, with a bound.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.EdgeRegularity

/-!
# The local gain

On a compact set that meets the edge off the knot only, a field that is finite at a lower weight is
bounded at a higher one by its image and by itself one power lower.

## Main definitions

* `KapustinWitten.KnotEstimate.heightMass`: the square of the norm with a weight in `y` on a set.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_local_gain`: the bound.
-/

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

section Mass

variable {F : Type*} [NormedAddCommGroup F] {T O : Set Coord} {ν : ℝ} {u u' : Coord → F}

/-- The square of the norm of `y ^ (-ν) u` over the part of a set with `y > 0`. -/
def heightMass (T : Set Coord) (ν : ℝ) (u : Coord → F) : ℝ≥0∞ :=
  ∫⁻ z in T ∩ {z | 0 < z 3}, ENNReal.ofReal ((z 3 ^ (-ν) * ‖u z‖) ^ 2)

/-- The mass depends on the norms only and grows with the set. -/
theorem heightMass_mono (hT : MeasurableSet T) (hTO : T ⊆ O) (h : ∀ z ∈ T, ‖u z‖ = ‖u' z‖) :
    heightMass T ν u ≤ heightMass O ν u' :=
  (setLIntegral_congr_fun (hT.inter isOpen_upperFour.measurableSet) fun z hz => by
    simp only [h z hz.1]).trans_le (lintegral_mono_set (inter_subset_inter_left _ hTO))

/-- The density of the mass. -/
theorem height_sq {z : Coord} (hz : 0 < z 3) :
    (z 3 ^ (-ν) * ‖u z‖) ^ 2 = z 3 ^ (-2 * ν) * ‖u z‖ ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  push_cast; ring_nf

/-- The mass of an integrable density is its integral. -/
theorem heightMass_eq (hT : MeasurableSet T)
    (hi : IntegrableOn (fun z => z 3 ^ (-2 * ν) * ‖u z‖ ^ 2) (T ∩ {z | 0 < z 3})) :
    heightMass T ν u =
      ENNReal.ofReal (∫ z in T ∩ {z | 0 < z 3}, z 3 ^ (-2 * ν) * ‖u z‖ ^ 2) := by
  have hm := hT.inter isOpen_upperFour.measurableSet
  rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem hm).mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg hz.2.le _) (sq_nonneg _))]
  exact setLIntegral_congr_fun hm fun z hz => by simp only [height_sq hz.2]

/-- The density of a finite mass is integrable. -/
theorem integrableOn_of_heightMass (hT : MeasurableSet T)
    (hu : ∀ z ∈ T, 0 < z 3 → ContinuousAt u z) (h : heightMass T ν u ≠ ⊤) :
    IntegrableOn (fun z => z 3 ^ (-2 * ν) * ‖u z‖ ^ 2) (T ∩ {z | 0 < z 3}) := by
  have hm := hT.inter isOpen_upperFour.measurableSet
  refine ⟨(continuousOn_of_forall_continuousAt fun z hz =>
    ((continuous_apply 3).continuousAt.rpow_const (Or.inl hz.2.ne')).mul
      ((hu z hz.1 hz.2).norm.pow 2)).aestronglyMeasurable hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hm).mono fun z hz =>
    mul_nonneg (Real.rpow_nonneg hz.2.le _) (sq_nonneg _))]
  exact ((setLIntegral_congr_fun hm fun z hz => by simp only [height_sq hz.2]).symm.trans_ne
    h).lt_top

end Mass

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- **The gain near a point of the edge.** -/
theorem exists_edge_gain {ν₀ ν : ℝ} (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν)
    (h₁ : ν < 3 / 2) {O : Set Coord} (hO : IsOpen O) {z₀ : Coord} (hz₀ : z₀ ∈ O) (h0 : z₀ 3 = 0)
    (hr : 0 < z₀ 1 ^ 2 + z₀ 2 ^ 2) :
    ∃ N, IsOpen N ∧ z₀ ∈ N ∧ ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} →
      heightMass O ν₀ u ≠ ⊤ → heightMass O (ν - 1) (S.op u) ≠ ⊤ → heightMass O (ν - 1) u ≠ ⊤ →
      heightMass N ν u ≤ C * (heightMass O (ν - 1) (S.op u) + heightMass O (ν - 1) u) := by
  obtain ⟨O₁, A, Γ, b, ε, C₀, hO₁, hzO₁, hε, hP, hΓ, hΓn, -, hb, heq⟩ := S.exists_edge_frame tailMap
    (Pi.single 3 1) (fun i : Fin 3 => Pi.single i.castSucc 1) id Function.injective_id
    (by funext i; fin_cases i <;> simp [tailMap_apply, Fin.tail])
    (fun i => by fin_cases i <;> simp [tailMap_apply, Fin.tail]) h0 hr
  set W := O ∩ O₁
  have hW : IsOpen W := hO.inter hO₁
  obtain ⟨K, hK, hzK, hKW⟩ := exists_compact_between isCompact_singleton hW
    (singleton_subset_iff.2 (show z₀ ∈ W from ⟨hz₀, hzO₁⟩))
  have hpos : ∀ z ∈ W, ∀ p : Fin 3 → F, (1 : ℝ) * ∑ i, ‖p i‖ ^ 2 ≤
      ∑ i, ∑ j, (if i = j then 1 else 0) * ⟪p i, p j⟫ := fun z _ p => by simp
  have hR := fun z (hz : z ∈ W) hz3 => (hb z hz.2 hz3).1
  obtain ⟨K', hK', hK'W, hKK', C, hC, hest⟩ := hP.exists_cutoff_equation_estimate (μ := volume) hW
    one_pos hpos (lam := ν - 1 / 2) (abs_lt.2 ⟨by linarith, by linarith⟩) hε hR hK hKW
  refine ⟨interior K, isOpen_interior, hzK rfl, C.toNNReal, fun u hu hu₀ hg₁ hu₁ => ?_⟩
  set u' : Coord → F := fun z => Γ z (u z)
  set g : Coord → F := fun z => Γ z (S.op u z)
  have hup : ∀ z : Coord, 0 < z 3 → {z : Coord | 0 < z 3} ∈ nhds z := fun z hz =>
    isOpen_upperFour.mem_nhds hz
  have hu' : ∀ z ∈ W, 0 < z 3 → ContDiffAt ℝ 2 u' z := fun z hz hz3 =>
    ((hΓ.contDiffAt (hO₁.mem_nhds hz.2)).of_le (by exact WithTop.coe_le_coe.2 le_top)).clm_apply
      (hu.contDiffAt (hup z hz3))
  have hg' : ∀ z ∈ W, 0 < z 3 → ContinuousAt g z := fun z hz hz3 =>
    (hΓ.continuousOn.continuousAt (hO₁.mem_nhds hz.2)).clm_apply
      ((S.continuousOn_op hu).continuousAt (hup z hz3))
  have hle : ∀ {T : Set Coord} (p : ℝ) (f : Coord → F), MeasurableSet T → T ⊆ W →
      heightMass T p (fun z => Γ z (f z)) ≤ heightMass O p f := fun p f hT hTW =>
    heightMass_mono hT (hTW.trans inter_subset_left) fun z hz => (hΓn z (hTW hz).2 _).1
  have key : ∀ {T : Set Coord}, IsCompact T → T ⊆ W → ∀ (p : ℝ) (f : Coord → F),
      (∀ z ∈ W, 0 < z 3 → ContinuousAt (fun z => Γ z (f z)) z) → heightMass O p f ≠ ⊤ →
      IntegrableOn (fun z => z 3 ^ (-2 * p) * ‖Γ z (f z)‖ ^ 2) (T ∩ {z | 0 < z 3}) :=
    fun hT hTW p f hf hfin => integrableOn_of_heightMass hT.measurableSet
      (fun z hz => hf z (hTW hz)) (ne_top_of_le_ne_top hfin (hle p f hT.measurableSet hTW))
  have e0 : -2 * (ν₀ - 1 / 2) - 1 = -2 * ν₀ := by ring
  have e1 : -2 * (ν - 1 / 2) + 1 = -2 * (ν - 1) := by ring
  have e2 : -2 * (ν - 1 / 2) - 1 = -2 * ν := by ring
  have iu := fun {T : Set Coord} (hT : IsCompact T) (hTW : T ⊆ W) =>
    key hT hTW (ν - 1) u (fun z hz hz3 => (hu' z hz hz3).continuousAt) hu₁
  have ig := fun {T : Set Coord} (hT : IsCompact T) (hTW : T ⊆ W) =>
    key hT hTW (ν - 1) (S.op u) hg' hg₁
  have hPu : ∀ z ∈ W, 0 < z 3 → _ := fun z hz hz3 =>
    heq u z hz.2 hz3 ((hu.contDiffAt (hup z hz3)).differentiableAt two_ne_zero)
  have hfin := fun {T : Set Coord} (hT : IsCompact T) (hTW : T ⊆ W) =>
    (hP.integrableOn_pole_gain (μ := volume) (lo := ν₀ - 1 / 2) (hi := ν - 1 / 2)
      (by linarith) (by linarith) (by linarith) hW one_pos hpos hε hR (u := u') (g := g) hu' hg' hPu
      (fun T hT hTW => e0 ▸ key hT hTW ν₀ u (fun z hz hz3 => (hu' z hz hz3).continuousAt) hu₀)
      (fun T hT hTW => e1 ▸ iu hT hTW) (fun T hT hTW => e1 ▸ ig hT hTW) hT hTW).1
  have hbound := (hest u' g (fun z hz => hu' z (hK'W hz)) (fun z hz => hg' z (hK'W hz))
    (fun z hz => hPu z (hK'W hz)) (hfin hK' hK'W) (e1 ▸ ig hK' hK'W)).2
  rw [e1, e2] at hbound
  have hK'm := hK'.measurableSet
  calc heightMass (interior K) ν u ≤ heightMass K ν u' := heightMass_mono
        isOpen_interior.measurableSet interior_subset fun z hz =>
          ((hΓn z (hKW (interior_subset hz)).2 _).1).symm
    _ ≤ _ := (heightMass_eq hK.measurableSet (e2 ▸ hfin hK hKW)).trans_le
        (ENNReal.ofReal_le_ofReal hbound)
    _ ≤ C.toNNReal * (heightMass K' (ν - 1) g + heightMass K' (ν - 1) u') := by
        rw [ENNReal.ofReal_mul hC, heightMass_eq hK'm (ig hK' hK'W),
          heightMass_eq hK'm (iu hK' hK'W)]
        exact mul_le_mul_right ENNReal.ofReal_add_le _
    _ ≤ _ := mul_le_mul_right (add_le_add (hle _ _ hK'm hK'W) (hle _ _ hK'm hK'W)) _

/-- **The local gain.** -/
theorem exists_local_gain {ν₀ ν : ℝ} (h₀ : -(1 / 2) < ν₀) (h : ν₀ ≤ ν) (h₁ : ν < 3 / 2)
    {K O : Set Coord} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hedge : ∀ z ∈ K, z 3 = 0 → 0 < z 1 ^ 2 + z 2 ^ 2) :
    ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} → heightMass O ν₀ u ≠ ⊤ →
      heightMass K ν u ≤ C * (heightMass O (ν - 1) (S.op u) + heightMass O (ν - 1) u) := by
  suffices hs : ∃ C : ℝ≥0, ∀ u : Coord → F, ContDiffOn ℝ 2 u {z | 0 < z 3} →
      heightMass O ν₀ u ≠ ⊤ → heightMass O (ν - 1) (S.op u) ≠ ⊤ → heightMass O (ν - 1) u ≠ ⊤ →
      heightMass K ν u ≤ C * (heightMass O (ν - 1) (S.op u) + heightMass O (ν - 1) u) by
    obtain ⟨C, hC⟩ := hs
    refine ⟨C + 1, fun u hu hu₀ => ?_⟩
    by_cases hfin : heightMass O (ν - 1) (S.op u) + heightMass O (ν - 1) u = ⊤
    · rw [hfin, ENNReal.mul_top (by simp)]
      exact le_top
    · rw [← Ne, ENNReal.add_ne_top] at hfin
      exact (hC u hu hu₀ hfin.1 hfin.2).trans (by gcongr; simp)
  refine hK.induction_on (p := fun I => ∃ C : ℝ≥0, ∀ u : Coord → F,
    ContDiffOn ℝ 2 u {z | 0 < z 3} → heightMass O ν₀ u ≠ ⊤ → heightMass O (ν - 1) (S.op u) ≠ ⊤ →
      heightMass O (ν - 1) u ≠ ⊤ →
      heightMass I ν u ≤ C * (heightMass O (ν - 1) (S.op u) + heightMass O (ν - 1) u))
    ⟨0, fun u _ _ _ _ => by simp [heightMass]⟩ ?_ ?_ fun z₀ hz₀ => ?_
  · rintro I J hIJ ⟨C, hC⟩
    exact ⟨C, fun u h1 h2 h3 h4 =>
      (lintegral_mono_set (inter_subset_inter_left _ hIJ)).trans (hC u h1 h2 h3 h4)⟩
  · rintro I J ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun u h1 h2 h3 h4 => ?_⟩
    rw [ENNReal.coe_add, add_mul, heightMass, union_inter_distrib_right]
    exact (lintegral_union_le _ _ _).trans (add_le_add (hC u h1 h2 h3 h4) (hC' u h1 h2 h3 h4))
  rcases lt_trichotomy (z₀ 3) 0 with hneg | h0 | hpos
  · refine ⟨{z | z 3 < 0}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_apply 3) continuous_const).mem_nhds hneg), 0, fun u _ _ _ _ => ?_⟩
    rw [heightMass, show {z : Coord | z 3 < 0} ∩ {z | 0 < z 3} = ∅ from
      eq_empty_of_forall_notMem fun z hz => lt_asymm (show z 3 < 0 from hz.1) hz.2]
    simp
  · obtain ⟨N, hN, hzN, C, hC⟩ := S.exists_edge_gain h₀ h h₁ hO (hKO hz₀) h0 (hedge z₀ hz₀ h0)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hzN), C, hC⟩
  set N := O ∩ {z | z₀ 3 / 2 < z 3}
  have hN : IsOpen N := hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  refine ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds ⟨hKO hz₀, by simpa using hpos⟩),
    ((2 / z₀ 3) ^ 2).toNNReal, fun u _ _ _ _ => le_trans ?_ (mul_le_mul_right le_add_self _)⟩
  have hm := hN.measurableSet.inter isOpen_upperFour.measurableSet
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set
    (inter_subset_inter_left _ (inter_subset_left (t := {z : Coord | z₀ 3 / 2 < z 3})))) _)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono_ae' hm (Filter.Eventually.of_forall fun z hz => ?_)
  have hz0 : 0 < z 3 := hz.2
  have hz2 : z₀ 3 / 2 < z 3 := hz.1.2
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ 2 / z₀ 3 * z 3 := by
    rw [div_mul_eq_mul_div, one_le_div hpos]; linarith
  rw [← mul_pow, neg_sub, sub_eq_neg_add, Real.rpow_add_one hz0.ne']
  refine pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hz0.le _) (norm_nonneg _)) ?_ 2
  calc z 3 ^ (-ν) * ‖u z‖ ≤ 2 / z₀ 3 * z 3 * (z 3 ^ (-ν) * ‖u z‖) :=
        le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hz0.le _) (norm_nonneg _)) h1
    _ = _ := by ring

end KapustinWitten.KnotEstimate.System

end
