/-
Windows of parameters and a clamp of the time at a time of crossings.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.EventBox
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Hybrid

/-!
# Windows at a time of crossings

Round every crossing parameter there is a narrow window, inside the box, in which the time of a
hybrid changes, and a wide one, over the whole height of the box, in which its framing is turned.
Windows of different crossings on one ribbon are apart. A clamp keeps the times of the hybrids
in the interval of the data.

## Main results

* `LatticeConjectures.Removal.EventData.exists_windows`: the windows.
* `LatticeConjectures.Removal.exists_timeClamp`: the clamp.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

/-- A periodic function that vanishes away from a window is different from zero only at the
translates of the window by integers. -/
theorem exists_int_of_ne_zero {f : ℝ → ℝ} (hf : Periodic f 1) {p R : ℝ} (hR : R ≤ 1 / 2)
    (h0 : ∀ s, R ≤ |s - p| → |s - p| ≤ 1 - R → f s = 0) {s : ℝ} (hs : f s ≠ 0) :
    ∃ n : ℤ, |s - n - p| < R := by
  refine ⟨round (s - p), ?_⟩
  by_contra! hle
  refine hs ((hf.sub_int_mul_eq (round (s - p))).symm.trans ?_)
  rw [mul_one]
  refine h0 _ hle ?_
  rw [sub_right_comm]
  linarith [abs_sub_round (s - p)]

/-- An increasing smooth map of the line into a short interval that is the identity near `0`. -/
theorem exists_timeClamp {g : ℝ} (hg : 0 < g) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ StrictMono κ ∧ κ 0 = 0 ∧ (∀ x, |κ x| ≤ g) ∧
      ∀ x, |x| ≤ g / 4 → κ x = x := by
  obtain ⟨f, hf, hpos, hle, hid, -⟩ := exists_scaledSquash (half_pos hg)
  have key : ∀ x, |x| ≤ g / 4 → f (x / (g / 2) + 1 / 2) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [hid _ ⟨?_, ?_⟩]
    · field_simp
      ring
    · rw [← sub_le_iff_le_add, le_div_iff₀ (half_pos hg)]
      linarith
    · rw [← le_sub_iff_add_le, div_le_iff₀ (half_pos hg)]
      linarith
  refine ⟨fun x => f (x / (g / 2) + 1 / 2),
    hf.comp ((contDiff_id.div_const _).add contDiff_const),
    (strictMono_of_deriv_pos hpos).comp fun x y hxy => by
      have := div_lt_div_of_pos_right hxy (half_pos hg)
      linarith, key 0 (by simpa using (by positivity : (0 : ℝ) ≤ g / 4)),
    fun x => (hle _).trans (by linarith), key⟩

variable {M : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} {A : Set M} {F : LooseFamily C} {t₀ : ℝ}

/-- The distance of a parameter of the unit interval, or one near it, from a crossing. -/
theorem EventData.abs_sub_pos_le (D : EventData ψ N A F t₀) (i : Fin D.count) {s : ℝ}
    (hs : s ∈ Icc (-D.radius) (1 + D.radius)) : |s - D.pos i| ≤ 1 - D.radius := by
  obtain ⟨h1, h2⟩ := D.pos_mem i
  exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The radius of the windows is small. -/
theorem EventData.radius_le (D : EventData ψ N A F t₀) (i : Fin D.count) : D.radius ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := D.pos_mem i
  linarith

/-- **Windows at a time of crossings.** -/
theorem EventData.exists_windows (D : EventData ψ N A F t₀) :
    ∃ χ b : Fin D.count → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
      (∀ i, Periodic (χ i) 1) ∧ (∀ i, Periodic (b i) 1) ∧
      (∀ i s, χ i s ∈ Icc (0 : ℝ) 1) ∧ (∀ i s, b i s ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, χ i (D.pos i) = 1) ∧
      (∀ i s, |s - D.pos i| ≤ D.size / 2 → b i s = 1) ∧
      (∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.size / 4 ≤ |s - D.pos i| → χ i s = 0) ∧
      (∀ i s, s ∈ Icc (-D.radius) (1 + D.radius) → D.radius ≤ |s - D.pos i| → b i s = 0) ∧
      (∀ i s, χ i s ≠ 0 → b i s = 1) ∧
      (∀ i j s, j ≠ i → D.rib j = D.rib i → b i s ≠ 0 → b j s = 0) ∧
      ∀ i j s, j ≠ i → D.rib j = D.rib i → |s - D.pos i| ≤ D.radius →
        χ j s = 0 ∧ b j s = 0 := by
  have hη := D.size_pos
  have hR := D.radius_pos
  have hle := D.size_le
  choose χ hχ hχp hχ01 hχ1 hχ0 using fun i : Fin D.count =>
    exists_periodicWindow (D.pos i) (R := D.size / 4) (by linarith)
      (by linarith [D.radius_le i])
  choose b hb hbp hb01 hb1 hb0 using fun i : Fin D.count =>
    exists_periodicWindow (D.pos i) (R := D.radius) hR (by linarith [D.radius_le i])
  have hsep : ∀ i j s, j ≠ i → D.rib j = D.rib i → |s - D.pos i| ≤ D.radius →
      χ j s = 0 ∧ b j s = 0 := by
    intro i j s hne he hs
    obtain ⟨h1, h2⟩ := D.pos_mem i
    obtain ⟨h3, h4⟩ := abs_le.1 hs
    have hmem : s ∈ Icc (-D.radius) (1 + D.radius) := ⟨by linarith, by linarith⟩
    have hfar : D.radius ≤ |s - D.pos j| := by
      have := D.pos_sep j i hne he
      have h5 := abs_sub_le (D.pos j) s (D.pos i)
      rw [abs_sub_comm (D.pos j) s] at h5
      linarith
    exact ⟨hχ0 j s (by linarith) (by linarith [D.abs_sub_pos_le j hmem]),
      hb0 j s hfar (D.abs_sub_pos_le j hmem)⟩
  refine ⟨χ, b, hχ, hb, hχp, hbp, hχ01, hb01,
    fun i => hχ1 i _ (by rw [sub_self, abs_zero]; linarith),
    fun i s hs => hb1 i s (by linarith),
    fun i s hs h => hχ0 i s h (by linarith [D.abs_sub_pos_le i hs]),
    fun i s hs h => hb0 i s h (D.abs_sub_pos_le i hs), fun i s hs => ?_,
    fun i j s hne he hs => ?_, hsep⟩
  · obtain ⟨n, hn⟩ := exists_int_of_ne_zero (hχp i) (by linarith [D.radius_le i]) (hχ0 i) hs
    have e := (hbp i).sub_int_mul_eq (x := s) n
    rw [mul_one] at e
    exact e.symm.trans (hb1 i _ (by linarith))
  · obtain ⟨n, hn⟩ := exists_int_of_ne_zero (hbp i) (by linarith [D.radius_le i]) (hb0 i) hs
    have e := (hbp j).sub_int_mul_eq (x := s) n
    rw [mul_one] at e
    exact e.symm.trans (hsep i j _ hne he hn.le).2

end LatticeConjectures.Removal
