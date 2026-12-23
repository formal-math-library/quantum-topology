/-
A field of directions of chords.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ExtendFrom

/-!
# The field of chords

Points of an open set `U`, which is a subset of a vector space by the coordinates `w`, move away
from their places. The directions of the chords from the places to the moving points join the
velocities at the start to a fixed direction, by fields without zeros. Where the chords never point
against this direction, the fields may be replaced by sums of non-negative multiples of both.

## Main results

* `exists_chordField`: these fields.
-/

open Set Filter Topology

namespace FurtherProofs.KuperbergFramed

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sum of non-negative multiples of two vectors is not zero if they are not opposite. -/
theorem mix_ne_zero {x u : E} {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hu : u ≠ 0)
    (hx : ∀ l : ℝ, 0 ≤ l → x ≠ -(l • u)) : (1 - m) • x + m • u ≠ 0 := fun h0 => by
  rcases hm1.eq_or_lt with rfl | hm
  · simp [hu] at h0
  · refine hx (m / (1 - m)) (div_nonneg hm0 (by linarith)) ?_
    have h1 : (1 - m) • x = -(m • u) := eq_neg_of_add_eq_zero_left h0
    rw [div_eq_inv_mul, ← smul_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ (by linarith),
      one_smul]

/-- **The field of chords.** Points `q` of an open set `U` with coordinates `w` move to `y (s, q)`,
with the velocities `Z q` at the time zero, and never return to their places. At the time two they
have moved in directions which form acute angles with `u`. If the chords never point against `u`
near the boundary of `U`, then fields without zeros join `Z` to `u`, and near the boundary they are
sums of non-negative multiples of `Z` and `u`. -/
theorem exists_chordField [CompactSpace M] [T2Space M] {U : Set M} (hU : IsOpen U) {w : M → E}
    (hw : ContinuousOn w U) {u : E} {y : ℝ × M → M} (hy : ContinuousOn y (Ioc 0 2 ×ˢ U))
    (hyU : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ q ∈ U, y (s, q) ∈ U)
    (hne : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ q ∈ U, w (y (s, q)) ≠ w q) {Z : M → E}
    (hZ : ∀ q ∈ U, Tendsto (fun x : ℝ × M => x.1⁻¹ • (w (y x) - w x.2)) (𝓝[Ioc 0 2 ×ˢ U] (0, q))
      (𝓝 (Z q))) (hZ0 : ∀ q ∈ U, Z q ≠ 0)
    (hend : ∀ q ∈ U, 0 < inner ℝ u (w (y (2, q)) - w q))
    (hloop : ∀ p ∉ U, ∀ᶠ q in 𝓝 p, q ∈ U → ∀ l : ℝ, 0 ≤ l → Z q ≠ -(l • u) ∧
      ∀ s ∈ Ioc (0 : ℝ) 2, w (y (s, q)) - w q ≠ -(l • u)) :
    ∃ V : ℝ × M → E, ContinuousOn V (Icc 0 1 ×ˢ U) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, V (t, q) ≠ 0) ∧
      (∀ q ∈ U, V (0, q) = Z q) ∧ (∀ q ∈ U, V (1, q) = u) ∧
      (∀ q ∈ U, (∀ s ∈ Ioc (0 : ℝ) 2, w (y (s, q)) - w q = s • u) → ∀ t ∈ Icc (0 : ℝ) 1,
        V (t, q) = u) ∧
      ∀ p ∉ U, ∀ᶠ q in 𝓝 p, q ∈ U → ∀ t ∈ Icc (0 : ℝ) 1, ∃ m ∈ Icc (0 : ℝ) 1,
        V (t, q) = (1 - m) • Z q + m • u := by
  -- the directions of the chords, continued to the time zero
  let f : ℝ × M → E := fun x => x.1⁻¹ • (w (y x) - w x.2)
  let c : ℝ × M → E := extendFrom (Ioc 0 2 ×ˢ U) f
  have hcl : Icc 0 2 ×ˢ U ⊆ closure (Ioc (0 : ℝ) 2 ×ˢ U) := by
    rw [closure_prod_eq, closure_Ioc (by norm_num)]
    exact prod_mono_right subset_closure
  have hwy : ContinuousOn (fun x : ℝ × M => w (y x) - w x.2) (Ioc 0 2 ×ˢ U) :=
    (hw.comp hy fun x hx => hyU x.1 hx.1 x.2 hx.2).sub
      (hw.comp continuousOn_snd fun x hx => hx.2)
  have hf : ContinuousOn f (Ioc 0 2 ×ˢ U) :=
    (continuousOn_fst.inv₀ fun x hx => hx.1.1.ne').smul hwy
  have hcf : ∀ s ∈ Ioc (0 : ℝ) 2, ∀ q ∈ U, c (s, q) = s⁻¹ • (w (y (s, q)) - w q) := fun s hs q hq =>
    extendFrom_eq (subset_closure ⟨hs, hq⟩) (hf (s, q) ⟨hs, hq⟩)
  have hc0 : ∀ q ∈ U, c (0, q) = Z q := fun q hq =>
    extendFrom_eq (hcl ⟨⟨le_rfl, zero_le_two⟩, hq⟩) (hZ q hq)
  have hc : ContinuousOn c (Icc 0 2 ×ˢ U) := by
    refine continuousOn_extendFrom hcl fun x hx => ?_
    rcases hx.1.1.eq_or_lt with h0 | h0
    · exact ⟨Z x.2, by rw [show x = (0, x.2) from Prod.ext h0.symm rfl]; exact hZ x.2 hx.2⟩
    · exact ⟨f x, hf x ⟨⟨h0, hx.1.2⟩, hx.2⟩⟩
  have hcne : ∀ s ∈ Icc (0 : ℝ) 2, ∀ q ∈ U, c (s, q) ≠ 0 := fun s hs q hq => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [hc0 q hq]
      exact hZ0 q hq
    · rw [hcf s ⟨h0, hs.2⟩ q hq]
      exact smul_ne_zero (inv_ne_zero h0.ne') (sub_ne_zero.2 (hne s ⟨h0, hs.2⟩ q hq))
  -- near the boundary the chords do not point downwards
  let O : Set M := {p | ∀ᶠ q in 𝓝 p, q ∈ U → ∀ s ∈ Icc (0 : ℝ) 2, ∀ l : ℝ, 0 ≤ l →
    c (s, q) ≠ -(l • u)}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hUO : Uᶜ ⊆ O := fun p hp => by
    filter_upwards [hloop p hp] with q hq hqU s hs l hl h0
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hc0 q hqU] at h0
      exact (hq hqU l hl).1 h0
    · rw [hcf s ⟨hs0, hs.2⟩ q hqU, inv_smul_eq_iff₀ hs0.ne', smul_neg, smul_smul] at h0
      exact (hq hqU (s * l) (by positivity)).2 s ⟨hs0, hs.2⟩ h0
  obtain ⟨O', hO', hUO', hcl'⟩ := normal_exists_closure_subset hU.isClosed_compl hO hUO
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    isClosed_closure (disjoint_compl_left.mono_right hcl')
  let k : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hkm : ∀ t, k t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hk0 : ∀ t ≤ 0, k t = 0 := fun t ht => max_eq_left ((min_le_right _ _).trans ht)
  have hk1 : ∀ t, 1 ≤ t → k t = 1 := fun t ht => by
    show max 0 (min 1 t) = 1
    rw [min_eq_left ht, max_eq_right zero_le_one]
  let m : ℝ × M → ℝ := fun x => max (l x.2 * k (3 * x.1)) (k (3 * x.1 - 2))
  have hm : Continuous m := ((l.continuous.comp continuous_snd).mul
    (hk.comp (continuous_const.mul continuous_fst))).max
      (hk.comp ((continuous_const.mul continuous_fst).sub continuous_const))
  have hmI : ∀ x, m x ∈ Icc (0 : ℝ) 1 := fun x => ⟨(hkm _).1.trans (le_max_right _ _),
    max_le (mul_le_one₀ (hl x.2).2 (hkm _).1 (hkm _).2) (hkm _).2⟩
  have hsI : ∀ t, 2 * k (3 * t - 1) ∈ Icc (0 : ℝ) 2 := fun t =>
    ⟨by linarith [(hkm (3 * t - 1)).1], by linarith [(hkm (3 * t - 1)).2]⟩
  have hu : ∀ q ∈ U, u ≠ 0 := fun q hq h0 => by
    have := hend q hq
    rw [h0, inner_zero_left] at this
    exact this.false
  refine ⟨fun x => (1 - m x) • c (2 * k (3 * x.1 - 1), x.2) + m x • u, ?_, fun t ht q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq hqu t ht => ?_, fun p hp => ?_⟩
  · refine ((continuous_const.sub hm).continuousOn.smul (hc.comp ?_ fun x hx =>
      ⟨hsI x.1, hx.2⟩)).add (hm.smul continuous_const).continuousOn
    exact ((continuous_const.mul (hk.comp ((continuous_const.mul continuous_fst).sub
      continuous_const))).prodMk continuous_snd).continuousOn
  · show (1 - m (t, q)) • c (2 * k (3 * t - 1), q) + m (t, q) • u ≠ 0
    by_cases ht3 : 3 * t ≤ 2
    · have hmt : m (t, q) = l q * k (3 * t) := by
        show max (l q * k (3 * t)) (k (3 * t - 2)) = _
        rw [hk0 (3 * t - 2) (by linarith)]
        exact max_eq_left (mul_nonneg (hl q).1 (hkm _).1)
      rcases (hl q).1.eq_or_lt with h0 | h0
      · rw [hmt, ← h0, zero_mul, zero_smul, add_zero, sub_zero, one_smul]
        exact hcne _ (hsI t) q hq
      · refine mix_ne_zero (hmI _).1 (hmI _).2 (hu q hq) ?_
        have hqO : q ∈ O := by
          by_contra hqO
          exact h0.ne' (hl0 hqO)
        exact hqO.self_of_nhds hq _ (hsI t)
    · rw [hk1 (3 * t - 1) (by linarith), mul_one, hcf 2 ⟨two_pos, le_rfl⟩ q hq]
      intro h0
      have h1 := congrArg (inner ℝ u) h0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_zero_right] at h1
      have h2 := hend q hq
      have h3 : 0 < inner ℝ u u := real_inner_self_pos.2 (hu q hq)
      rcases (hmI (t, q)).2.eq_or_lt with h4 | h4
      · rw [h4] at h1
        linarith
      · have h5 : 0 < (1 - m (t, q)) * (2⁻¹ * inner ℝ u (w (y (2, q)) - w q)) :=
          mul_pos (by linarith) (by positivity)
        linarith [mul_nonneg (hmI (t, q)).1 h3.le]
  · show (1 - m (0, q)) • c (2 * k (3 * 0 - 1), q) + m (0, q) • u = Z q
    have h1 : m (0, q) = 0 := by
      show max (l q * k (3 * 0)) (k (3 * 0 - 2)) = 0
      rw [hk0 _ (by norm_num), hk0 _ (by norm_num), mul_zero, max_self]
    rw [h1, hk0 _ (by norm_num), mul_zero, hc0 q hq]
    simp
  · show (1 - m (1, q)) • c (2 * k (3 * 1 - 1), q) + m (1, q) • u = u
    have h1 : m (1, q) = 1 := le_antisymm (hmI _).2 ((hk1 (3 * 1 - 2) (by norm_num)).ge.trans
      (le_max_right _ _))
    rw [h1]
    simp
  · have h1 : ∀ s ∈ Icc (0 : ℝ) 2, c (s, q) = u := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h0
      · rw [hc0 q hq]
        have h2 : Tendsto (fun s : ℝ => (s, q)) (𝓝[>] 0) (𝓝[Ioc 0 2 ×ˢ U] (0, q)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((Continuous.prodMk_left q).tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioc_mem_nhdsGT two_pos] with s hs using ⟨hs, hq⟩
        refine tendsto_nhds_unique ((hZ q hq).comp h2) (tendsto_const_nhds.congr' ?_)
        filter_upwards [Ioc_mem_nhdsGT two_pos] with s hs
        show u = s⁻¹ • (w (y (s, q)) - w q)
        rw [hqu s hs, inv_smul_smul₀ hs.1.ne']
      · rw [hcf s ⟨h0, hs.2⟩ q hq, hqu s ⟨h0, hs.2⟩, inv_smul_smul₀ h0.ne']
    show (1 - m (t, q)) • c (2 * k (3 * t - 1), q) + m (t, q) • u = u
    rw [h1 _ (hsI t), ← add_smul, sub_add_cancel, one_smul]
  · filter_upwards [hO'.mem_nhds (hUO' hp)] with q hq hqU t ht
    have h1 : l q = 1 := hl1 (subset_closure hq)
    refine ⟨m (t, q), hmI _, ?_⟩
    show (1 - m (t, q)) • c (2 * k (3 * t - 1), q) + m (t, q) • u = _
    by_cases ht3 : 3 * t ≤ 1
    · rw [hk0 (3 * t - 1) (by linarith), mul_zero, hc0 q hqU]
    · have h2 : m (t, q) = 1 := le_antisymm (hmI _).2 (le_trans (by
        show 1 ≤ l q * k (3 * t)
        rw [h1, one_mul, hk1 _ (by linarith)]) (le_max_left _ _))
      rw [h2, sub_self, zero_smul, zero_smul]

end FurtherProofs.KuperbergFramed
