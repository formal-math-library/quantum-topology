/-
The values of a function on the regions in the sectors at the puncture.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RadialPush
import Canon.Lemmas.BorderedFloer.SectorPoint

/-!
# Sectors at the puncture

The rays of the arcs cut the punctured chart into sectors, numbered by the number of ends whose
angle lies above.  A function that is constant on the regions has one value in each sector, and
one in the first and the last, which meet along the direction of the basepoint.

## Main definitions

* `FloerTheory.BorderedPairing.InSector`: an angle in a sector.

## Main results

* `FloerTheory.BorderedPairing.apply_inSector`: the value in a sector.
* `FloerTheory.BorderedPairing.apply_sectorPoint_last`: the first and the last sector.
-/

open Set BorderedFloer HeegaardFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedPairing

/-- The angle lies in the sector `j` of decreasing angles: above those from `j` on and below the
others. -/
def InSector {n : ℕ} (a : Fin n → ℝ) (j : Fin (n + 1)) (θ : ℝ) : Prop :=
  θ ∈ Icc (-(2 * π)) 0 ∧ ∀ q : Fin n, ((q : ℕ) < j → θ < a q) ∧ ((j : ℕ) ≤ q → a q < θ)

/-- An angle off the decreasing angles is in a sector. -/
theorem exists_inSector {n : ℕ} {a : Fin n → ℝ} (ha : StrictAnti a) {θ : ℝ}
    (hθ : θ ∈ Icc (-(2 * π)) 0) (hoff : ∀ q, θ ≠ a q) : ∃ j, InSector a j θ := by
  classical
  set S := Finset.univ.filter fun q => θ < a q
  have hmem : ∀ q, q ∈ S ↔ θ < a q := fun q => by simp [S]
  have hlt : ∀ q, θ < a q ↔ (q : ℕ) < S.card := by
    intro q
    constructor
    · intro h
      have hsub : Finset.Iic q ⊆ S := fun p hp =>
        (hmem p).2 (h.trans_le (ha.antitone (Finset.mem_Iic.1 hp)))
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    · intro h
      by_contra hq
      have hsub : S ⊆ Finset.Iio q := fun p hp => Finset.mem_Iio.2
        (lt_of_not_ge fun hle => hq (((hmem p).1 hp).trans_le (ha.antitone hle)))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have hcard : S.card < n + 1 := by
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  exact ⟨⟨S.card, hcard⟩, hθ, fun q => ⟨(hlt q).2, fun h =>
    lt_of_le_of_ne (not_lt.1 fun h' => ((hlt q).1 h').not_ge h) (hoff q).symm⟩⟩

/-- An angle is in one sector only. -/
theorem InSector.eq {n : ℕ} {a : Fin n → ℝ} {i j : Fin (n + 1)} {θ : ℝ} (hi : InSector a i θ)
    (hj : InSector a j θ) : i = j := by
  by_contra hne
  have := i.2
  have := j.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact lt_asymm ((hi.2 ⟨i, by omega⟩).2 le_rfl) ((hj.2 ⟨i, by omega⟩).1 h)
  · exact lt_asymm ((hj.2 ⟨j, by omega⟩).2 le_rfl) ((hi.2 ⟨j, by omega⟩).1 h)

/-- The sectors read from the other side are numbered backwards. -/
theorem inSector_rev_iff {n : ℕ} {a : Fin n → ℝ} {j : Fin (n + 1)} {θ : ℝ} :
    InSector (fun q => -(a q.rev) - 2 * π) j θ ↔ InSector a j.rev (-θ - 2 * π) := by
  simp only [InSector, mem_Icc]
  refine and_congr ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    ⟨fun h q => ?_, fun h q => ?_⟩
  · obtain ⟨h₁, h₂⟩ := h q.rev
    simp only [Fin.rev_rev, Fin.val_rev] at h₁ h₂ ⊢
    have := q.2
    have := j.2
    exact ⟨fun h' => by linarith [h₂ (by omega)], fun h' => by linarith [h₁ (by omega)]⟩
  · obtain ⟨h₁, h₂⟩ := h q.rev
    simp only [Fin.val_rev] at h₁ h₂
    have := q.2
    have := j.2
    exact ⟨fun h' => by linarith [h₂ (by omega)], fun h' => by linarith [h₁ (by omega)]⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The angle of the middle of a sector is in it. -/
theorem exists_inSector_sectorPoint (j : Fin (4 * k + 1)) :
    ∃ θ ∈ Ioc (-(2 * π)) 0, InSector H.angle j θ ∧
      H.sectorPoint j = H.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  obtain ⟨hanti, hIoo⟩ := H.angle_spec
  set u : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hu
  set l : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hl
  have hlu : l < u := by
    rw [hu, hl]
    split_ifs with h1 h2
    · exact neg_lt_zero.2 (by positivity)
    · exact (hIoo _).1
    · exact (hIoo _).2
    · exact hanti (show (⟨j - 1, by omega⟩ : Fin (4 * k)) < ⟨j, by omega⟩ by
        simp only [Fin.mk_lt_mk]
        omega)
  have hu0 : u ≤ 0 := by
    rw [hu]
    split_ifs
    exacts [le_rfl, (hIoo _).2.le]
  have hl0 : -(2 * π) ≤ l := by
    rw [hl]
    split_ifs
    exacts [le_rfl, (hIoo _).1.le]
  refine ⟨(u + l) / 2, ⟨by linarith, by linarith⟩,
    ⟨⟨by linarith, by linarith⟩, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩, rfl⟩
  · have hj : (j : ℕ) ≠ 0 := by omega
    have : u ≤ H.angle q := by
      rw [hu, dif_neg hj]
      exact hanti.antitone (by show (q : ℕ) ≤ (j : ℕ) - 1; omega)
    linarith
  · have hj : (j : ℕ) ≠ 4 * k := by have := q.2; omega
    have : H.angle q ≤ l := by
      rw [hl, dif_neg hj]
      exact hanti.antitone (show (⟨j, by omega⟩ : Fin (4 * k)) ≤ q from h)
    linarith

variable {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
  ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)

include hn

/-- **A function on the regions has one value in a sector**, and no curve meets it. -/
theorem apply_inSector {j : Fin (4 * k + 1)} {r θ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hθ : InSector H.angle j θ) :
    H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∉ H.alphaSet ∪ H.betaSet ∧
      n (H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = n (H.sectorPoint j) := by
  have hA : IsPreconnected {φ | InSector H.angle j φ} := by
    refine OrdConnected.isPreconnected (ordConnected_iff.2 fun a ha b hb _ φ hφ => ⟨⟨?_, ?_⟩,
      fun q => ⟨fun h => hφ.2.trans_lt ((hb.2 q).1 h), fun h => ((ha.2 q).2 h).trans_le hφ.1⟩⟩)
    exacts [ha.1.1.trans hφ.1, hφ.2.trans hb.1.2]
  obtain ⟨hpre, hsub⟩ := DomainFiniteness.sector_spec H hA (fun φ h => h.1) fun q h => by
    rcases lt_or_ge (q : ℕ) j with h' | h'
    exacts [lt_irrefl _ ((h.2 q).1 h'), lt_irrefl _ ((h.2 q).2 h')]
  have hmem : H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈
      DomainFiniteness.sector H {φ | InSector H.angle j φ} := ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩
  obtain ⟨φ, -, hφ, he⟩ := exists_inSector_sectorPoint H j
  have hmid : H.sectorPoint j ∈ DomainFiniteness.sector H {φ | InSector H.angle j φ} :=
    ⟨(1 / 2, φ), ⟨⟨by norm_num, by norm_num⟩, hφ⟩, by simp [he]⟩
  exact ⟨hsub hmem, hn _ (hsub hmid) _ (hpre.subset_connectedComponentIn hmid hsub hmem)⟩

/-- The first and the last sector meet in the direction of the basepoint. -/
theorem apply_sectorPoint_last : n (H.sectorPoint (Fin.last _)) = n (H.sectorPoint 0) := by
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hπ : 0 ≤ 2 * π := by positivity
  have h0 : InSector H.angle 0 0 := ⟨⟨by linarith, le_rfl⟩, fun q =>
    ⟨fun h => absurd h (by simp), fun _ => (H.angle_spec.2 q).2⟩⟩
  have h1 : InSector H.angle (Fin.last _) (-(2 * π)) := ⟨⟨le_rfl, by linarith⟩, fun q =>
    ⟨fun _ => (H.angle_spec.2 q).1, fun h => absurd h (by simp)⟩⟩
  rw [← (apply_inSector H hn hr h0).2, ← (apply_inSector H hn hr h1).2]
  congr 2
  simp [Complex.exp_neg]

/-- Pushing a point out of the disc keeps the value. -/
theorem radialPush_value {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    n (Gluing.radialPush H a) = n a := by
  by_cases hs : a ∈ H.endChart.source
  · have hne : a ≠ H.puncture := fun h => ha (h ▸ .inl (.inl (.inl rfl)))
    set z := H.endChart a with hz
    have hz0 : z ≠ 0 := Gluing.chart_ne_zero H hs hne
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs
    set c := max 1 (1 / (2 * ‖z‖))
    have hcb : (c : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := Gluing.push_mem_ball H hs hne
    have hc0 : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0] at hcb
    have hmem : ∀ t ∈ Icc (1 : ℝ) c, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)).trans_lt hcb
    have hsub : (fun t : ℝ => H.endChart.symm ((t : ℂ) * z)) '' Icc 1 c ⊆
        (H.alphaSet ∪ H.betaSet)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_compl_iff, mem_union,
        Gluing.alphaSet_radial H z hzb hz0 t (by linarith [ht.1]) (hmem t ht),
        Gluing.betaSet_radial H z hzb hz0 t (by linarith [ht.1]) (hmem t ht),
        hz, H.endChart.left_inv hs]
      exact ha
    rw [Gluing.radialPush, if_pos hs]
    exact hn a ha _ ((isPreconnected_Icc.image _ (H.endChart.continuousOn_symm.comp (by fun_prop)
      fun t ht => Gluing.mem_endChart_target H (mem_ball_zero_iff.1 (hmem t ht)))).subset_connectedComponentIn
        ⟨1, left_mem_Icc.2 (le_max_left _ _), by simp [hz, H.endChart.left_inv hs]⟩ hsub
        ⟨c, right_mem_Icc.2 (le_max_left _ _), rfl⟩)
  · rw [Gluing.radialPush, if_neg hs]

/-- Along the direction of the basepoint the value is that of the first sector. -/
theorem apply_baseRay {a : H.Surface} (ha : a ∈ H.baseRay) : n a = n (H.sectorPoint 0) := by
  obtain ⟨r, hr, rfl⟩ := ha
  have h0 : InSector H.angle 0 0 := ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, fun q =>
    ⟨fun h => absurd h (by simp), fun _ => (H.angle_spec.2 q).2⟩⟩
  rw [← (apply_inSector H hn hr h0).2]
  simp

end FloerTheory.BorderedPairing
