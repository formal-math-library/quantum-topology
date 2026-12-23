/-
The slice at the time zero of the product of a circle and a surface of genus two is compact and lies
in the pieces of the two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.CoreSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Extension

/-!
# The slice at the time zero

## Main definitions

* `FurtherProofs.PropertyP.sliceCore`: a compact part of the plane.
* `FurtherProofs.PropertyP.neckSlice`: the slice at the time zero.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_mem_sliceCore`: every point of the slice lies in
  the compact part of a sheet, up to the group.
* `FurtherProofs.PropertyP.IsGenusTwoNeck.isCompact_neckSlice`
-/

open scoped ContDiff Manifold
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The unit square without the discs of radius `1 / 4` about the corners. -/
def sliceCore : Set ℂ :=
  {z | z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 ∧ ∀ m n : ℤ, 1 / 16 ≤ Complex.normSq (z - ⟨m, n⟩)}

theorem isCompact_sliceCore : IsCompact sliceCore := by
  have h : IsClosed {z : ℂ | ∀ m n : ℤ, 1 / 16 ≤ Complex.normSq (z - ⟨m, n⟩)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_le continuous_const
      (Complex.continuous_normSq.comp (continuous_id.sub continuous_const))
  exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right h

/-- The compact part lies in the pieces. -/
theorem exists_mem_sheetPiece {z : ℂ} (hz : z ∈ sliceCore) : ∃ i j, (0, z) ∈ sheetPiece i j := by
  have key : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ∃ i, r ∈ pieceInterval i := fun {r} hr => by
    rcases lt_or_ge r (3 / 5) with h | h
    · exact ⟨0, by linarith [hr.1], h⟩
    · exact ⟨1, by linarith, by linarith [hr.2]⟩
  obtain ⟨i, hi⟩ := key hz.1.1
  obtain ⟨j, hj⟩ := key hz.1.2
  exact ⟨i, j, by norm_num, hi, hj, fun m n => lt_of_lt_of_le (by norm_num) (hz.2 m n)⟩

/-- A point of the ring is nearer to zero than to the other Gaussian integers. -/
private theorem le_normSq_sub {u : ℂ} (hu : u ∈ gluingRing) (h : 1 / 16 ≤ Complex.normSq u)
    (m n : ℤ) : 1 / 16 ≤ Complex.normSq (u - ⟨m, n⟩) := by
  have key : ∀ {r : ℝ} {m : ℤ}, |r| < 1 / 2 → m ≠ 0 → 1 / 4 < (r - m) * (r - m) :=
    fun {r m} hr hm => by
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have h2 := abs_sub_abs_le_abs_sub (m : ℝ) r
      rw [abs_sub_comm] at h2
      rw [← abs_mul_abs_self]
      nlinarith
  have h1 := max_lt_iff.1 (max_lt_of_mem_gluingRing hu)
  have h2 := mul_self_nonneg (u.re - m)
  have h3 := mul_self_nonneg (u.im - n)
  have h4 : Complex.normSq (u - ⟨m, n⟩) = (u.re - m) * (u.re - m) + (u.im - n) * (u.im - n) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  rw [h4]
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · rw [hm, hn, Int.cast_zero, sub_zero, sub_zero, ← Complex.normSq_apply]
      exact h
    · linarith [key h1.2 hn]
  · linarith [key h1.1 hm]

/-- A point which is near no Gaussian integer is in the compact part, up to a translation. -/
private theorem exists_sub_mem {z : ℂ} (hz : ∀ m n : ℤ, 1 / 16 ≤ Complex.normSq (z - ⟨m, n⟩)) :
    ∃ m n : ℤ, z - ⟨m, n⟩ ∈ sliceCore := by
  have key : ∀ r : ℝ, r - ⌊r⌋ ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  refine ⟨⌊z.re⌋, ⌊z.im⌋, ⟨key z.re, key z.im⟩, fun m n => ?_⟩
  have h := hz (⌊z.re⌋ + m) (⌊z.im⌋ + n)
  convert h using 2
  apply Complex.ext <;> push_cast [Complex.sub_re, Complex.sub_im] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {d d' : Fin 3 → G} {up low : ℝ × ℂ → N} {z : ℂ}

/-- A translation by a Gaussian integer is an element of the group. -/
private theorem IsSheet.exists_eq_smul {p : ℝ × ℂ → N} (hp : IsSheet I d p) (hz : (0, z) ∈ sheet)
    (m n : ℤ) : ∃ g : G, p (0, z) = g • p (0, z - ⟨m, n⟩) := by
  have h := apply_add_latticeVector (σ := fun i => MulAction.toPermHom G N (d i)) hp.add_time
    hp.add_one hp.add_I hz 0 (-m) (-n)
  rw [← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul] at h
  refine ⟨_, eq_inv_smul_iff.2 (h.symm.trans (congrArg p (Prod.ext ?_ (Complex.ext ?_ ?_))))⟩ <;>
    simp [latticeVector, sub_eq_add_neg]

/-- Points of the upper sheet. -/
private theorem IsGenusTwoNeck.exists_up_eq (hN : IsGenusTwoNeck I d d' up low)
    (hz : (0, z) ∈ sheet) :
    ∃ g : G, ∃ w ∈ sliceCore, up (0, z) = g • up (0, w) ∨ up (0, z) = g • low (0, w) := by
  by_cases h0 : ∀ m n : ℤ, 1 / 16 ≤ Complex.normSq (z - ⟨m, n⟩)
  · obtain ⟨m, n, hx⟩ := exists_sub_mem h0
    obtain ⟨g, hg⟩ := hN.isSheet_up.exists_eq_smul hz m n
    exact ⟨g, _, hx, Or.inl hg⟩
  push Not at h0
  obtain ⟨m, n, h0⟩ := h0
  obtain ⟨g, hg⟩ := hN.isSheet_up.exists_eq_smul hz m n
  have hw : z - ⟨m, n⟩ ∈ gluingRing := by
    have h1 := hz m n
    have h2 : 1 / 8 < max |(z - ⟨m, n⟩ : ℂ).re| |(z - ⟨m, n⟩ : ℂ).im| :=
      lt_max_iff.2 (by simpa using h1)
    exact ⟨h2, by linarith⟩
  rw [hN.up_eq 0 _ hw] at hg
  have hu := ringInversion_mem hw
  have h3 : 1 / 16 ≤ Complex.normSq (ringInversion (z - ⟨m, n⟩)) := by
    have h4 := normSq_pos_of_mem_gluingRing hw
    rw [normSq_ringInversion, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨m', n', hx⟩ := exists_sub_mem fun k l => le_normSq_sub hu h3 k l
  obtain ⟨g', hg'⟩ := hN.isSheet_low.exists_eq_smul (mem_sheet_of_mem_gluingRing hu 0) m' n'
  exact ⟨g * g', _, hx, Or.inr (by rw [hg, hg', mul_smul])⟩

variable (G) in
/-- The slice at the time zero. -/
def neckSlice (up low : ℝ × ℂ → N) : Set N :=
  {y | ∃ g : G, ∃ i, ∃ z : ℂ, (0, z) ∈ sheet ∧ y = g • ![up, low] i (0, z)}

/-- **The slice lies in the compact parts** of the sheets, up to the group. -/
theorem IsGenusTwoNeck.exists_mem_sliceCore (hN : IsGenusTwoNeck I d d' up low) {y : N}
    (hy : y ∈ neckSlice G up low) : ∃ g : G, ∃ i, ∃ z ∈ sliceCore, y = g • ![up, low] i (0, z) := by
  obtain ⟨g, i, z, hz, rfl⟩ := hy
  fin_cases i
  · obtain ⟨g', w, hw, h | h⟩ := hN.exists_up_eq hz
    exacts [⟨g * g', 0, w, hw, by rw [mul_smul]; exact congrArg (g • ·) h⟩,
      ⟨g * g', 1, w, hw, by rw [mul_smul]; exact congrArg (g • ·) h⟩]
  · obtain ⟨g', w, hw, h | h⟩ := hN.symm.exists_up_eq hz
    exacts [⟨g * g', 1, w, hw, by rw [mul_smul]; exact congrArg (g • ·) h⟩,
      ⟨g * g', 0, w, hw, by rw [mul_smul]; exact congrArg (g • ·) h⟩]

/-- **The slice is compact.** -/
theorem IsGenusTwoNeck.isCompact_neckSlice [Finite G] (hN : IsGenusTwoNeck I d d' up low)
    (hG : ∀ g : G, Continuous fun x : N => g • x) : IsCompact (neckSlice G up low) := by
  have h0 : ∀ z ∈ sliceCore, (0, z) ∈ sheet := fun z hz => by
    obtain ⟨i, j, h⟩ := exists_mem_sheetPiece hz
    exact coreSheet_subset ((sheetPiece_subset i j).trans
      (union_subset coreHorizontal_subset coreVertical_subset) h)
  have h1 : neckSlice G up low =
      ⋃ g : G, ⋃ i, (fun z : ℂ => g • ![up, low] i (0, z)) '' sliceCore := by
    ext y
    simp only [mem_iUnion, mem_image]
    refine ⟨fun hy => ?_, fun ⟨g, i, z, hz, h⟩ => ⟨g, i, z, h0 z hz, h.symm⟩⟩
    obtain ⟨g, i, z, hz, rfl⟩ := hN.exists_mem_sliceCore hy
    exact ⟨g, i, z, hz, rfl⟩
  rw [h1]
  refine isCompact_iUnion fun g => isCompact_iUnion fun i =>
    isCompact_sliceCore.image_of_continuousOn ((hG g).comp_continuousOn ?_)
  have h2 : ContinuousOn (![up, low] i) sheet := by
    fin_cases i
    exacts [hN.isSheet_up.contMDiffOn.continuousOn, hN.isSheet_low.contMDiffOn.continuousOn]
  exact h2.comp (by fun_prop) h0

end FurtherProofs.PropertyP
