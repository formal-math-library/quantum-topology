/-
Marked discs with discs at some of their punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallParts

/-!
# Discs at punctures of discs

Near the punctures of a marked disc its motions are affine, so other marked discs can be put into
small half discs there.  Discs that tend to one cylinder, at a puncture and at infinity, have a neck
in common.

## Main results

* `KnotContact.Gluing.eventually_isNest`: marked discs with others in them are nests.
* `KnotContact.Gluing.HasRate.exists_hasNecks`: they have necks.
* `KnotContact.Compactness.IsSetting.exists_isConicMap`: the cylinders are conic.
-/

open Set Filter Topology Metric Bornology

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsEndDisc)

/-- Motions along fields have no part where the cutoff is zero or the fields are constant. -/
theorem part_ofFields_eq_zero {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ} {z : ℂ}
    (h : χ z = 0 ∨ ∀ j, fderiv ℝ (X j) z = 0) : (Motion.ofFields X χ).part z = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rcases h with h | h <;> ext <;> simp [h]

namespace MarkedDisc.IsSpread

variable {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} {i : Fin k}

theorem radius_lt_one (h : D.IsSpread) (i : Fin k) : D.radius < 1 := by
  have h1 := h.abs_lt i
  have h2 := h.radius_pos
  by_contra h4
  have h5 : D.radius⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.1 h4)
  linarith [abs_nonneg (D.point i)]

theorem sum_bump_eq_one (h : D.IsSpread) (hz : ‖z - D.point i‖ ≤ D.radius / 2) :
    ∑ i, bump (D.point i) (D.radius / 2) z = 1 := by
  rw [sum_bump_eq h.radius_pos h.apart (hz.trans (half_le_self h.radius_pos.le)),
    bump_eq_one (half_pos h.radius_pos) hz]

/-- Near the punctures the motions have no part. -/
theorem part_openPiece_eq_zero (h : D.IsSpread) (hz : ‖z - D.point i‖ ≤ D.radius / 2) :
    D.openPiece.motion.part z = 0 :=
  part_ofFields_eq_zero (.inl (sub_eq_zero.2 (h.sum_bump_eq_one hz).symm))

theorem part_closedPiece_eq_zero (h : D.IsSpread) (hz : ‖z - D.point i‖ ≤ D.radius / 2) :
    D.closedPiece.motion.part z = 0 := by
  have h2 : bump 0 (2 * D.radius⁻¹) z = 1 := by
    refine bump_eq_one (by have := h.radius_pos; positivity) ?_
    have h3 := norm_sub_norm_le z (D.point i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    rw [Complex.ofReal_zero, sub_zero]
    linarith [h.abs_lt i, h.radius_pos, inv_pos.2 h.radius_pos]
  exact part_ofFields_eq_zero (.inl (sub_eq_zero.2 (h2.trans (h.sum_bump_eq_one hz).symm)))

/-- Motions that are the identity far out have no part there. -/
theorem part_openPiece_eq_zero_top (h : D.IsSpread) (hz : D.radius⁻¹ ≤ ‖z‖) :
    D.openPiece.motion.part z = 0 := by
  refine part_ofFields_eq_zero (.inr fun j => ?_)
  have h3 : ∀ᶠ w : ℂ in 𝓝 z, ∀ i, 2 * D.radius < ‖w - D.point i‖ := by
    refine eventually_all.2 fun i => ?_
    have h3 : ContinuousAt (fun w : ℂ => ‖w - D.point i‖) z := by fun_prop
    refine h3.eventually_const_lt ?_
    have h4 := norm_sub_norm_le z (D.point i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    linarith [h.abs_lt i]
  have h2 : endField D.point D.radius j =ᶠ[𝓝 z] fun _ => 0 :=
    h3.mono fun w hw => endField_eq_zero h.radius_pos (fun i => (hw i).le) j
  rw [h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

end MarkedDisc.IsSpread

variable {ι : Type*} [Finite ι] {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {r : ℝ}

/-- **Spread discs with discs at some of their punctures are nests**, also if they are normalised at
infinity. -/
theorem eventually_isNest (hD : D.IsSpread) (hp : Function.Injective p) (hE : ∀ i, (E i).IsSpread)
    (hr : 0 < r) (hrD : 4 * r ≤ D.radius) : ∀ᶠ C in atTop,
      IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C ∧
        IsNest D.openPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C := by
  have hinj : Function.Injective D.point := fun i j hij => by
    by_contra h
    have h1 := hD.apart i j h
    rw [hij, sub_self, abs_zero] at h1
    linarith [hD.radius_pos]
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop |D.point (p i)|,
    eventually_all.2 fun i => eventually_ge_atTop (E i).radius⁻¹,
    eventually_ge_atTop 1] with C h1 h2 h3
  have hmem (i : ι) : (D.point (p i) : ℂ) ∈ D.marks := MarkedDisc.point_mem_marks _
  have hinj' : Function.Injective fun i => D.point (p i) := hinj.comp hp
  have hapart (i : ι) (a : ℂ) (ha : a ∈ D.marks) (hne : a ≠ D.point (p i)) :
      3 * r ≤ ‖a - D.point (p i)‖ := by
    obtain rfl | ha := Finset.mem_insert.1 ha
    · have h4 := Complex.abs_im_le_norm (-Complex.I - D.point (p i))
      simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im, sub_zero, abs_neg,
        abs_one] at h4
      linarith [hD.radius_lt_one (p i)]
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      have h4 := hD.apart j (p i) fun h => hne (by rw [h])
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
  have hform (i : ι) (j : Fin n) (z : ℂ) (hz : z ∈ (D.form j).support) :
      r ≤ ‖z - D.point (p i)‖ := by
    linarith [(hD.form_mem j z hz).2.2 (p i)]
  have hmarks (i : ι) (a : ℂ) (ha : a ∈ (E i).marks) : ‖a‖ ≤ C := by
    obtain rfl | ha := Finset.mem_insert.1 ha
    · simpa using h3
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [(hE i).abs_lt j, h2 i, (hE i).radius_pos]
  have hmap (i : ι) (q) (z : ℂ) (hz : C ≤ ‖z‖) : (E i).openPiece.motion.map q z = z :=
    MarkedDisc.openPiece_map_of_le (hE i) q fun j => by
      have h4 := norm_sub_norm_le z ((E i).point j)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      linarith [(hE i).abs_lt j, h2 i]
  refine ⟨⟨hmem, hinj', h1, hapart, fun i z hz => hD.part_closedPiece_eq_zero (i := p i)
      (by linarith), fun i q hq => ?_, hform, hmarks, fun i z hz =>
        (hE i).part_openPiece_eq_zero_top ((h2 i).trans hz), fun i q _ => hmap i q, fun i j z hz =>
          ((hE i).form_mem j z hz).2.1.le.trans (h2 i)⟩,
    ⟨hmem, hinj', h1, hapart, fun i z hz => hD.part_openPiece_eq_zero (i := p i)
      (by linarith), fun i q hq => ?_, hform, hmarks, fun i z hz =>
        (hE i).part_openPiece_eq_zero_top ((h2 i).trans hz), fun i q _ => hmap i q, fun i j z hz =>
          ((hE i).form_mem j z hz).2.1.le.trans (h2 i)⟩⟩
  · have h4 := norm_le_of_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos) hD.abs_lt
      (by norm_num) hq
    have h5 := abs_le.1 ((norm_le_pi_norm q (.inl (p i, 1))).trans h4)
    refine ⟨D.point (p i) + D.radius * q (.inl (p i, 0)), 1 + q (.inl (p i, 1)), by linarith [h5.1],
      fun z _ hz => ?_⟩
    rw [MarkedDisc.closedPiece_map_eq hD q (hz.trans (by linarith))]
    push_cast
    rfl
  · have h4 := norm_le_of_endMotion hD.radius_pos hD.apart (by norm_num) hq
    have h5 := abs_le.1 ((norm_le_pi_norm q (p i, 1)).trans h4)
    refine ⟨D.point (p i) + D.radius * q (p i, 0), 1 + q (p i, 1), by linarith [h5.1],
      fun z _ hz => ?_⟩
    rw [MarkedDisc.openPiece_map_eq hD q (hz.trans (by linarith))]
    push_cast
    rfl

section Necks

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {ν : Type*} {V : Cylinders ν}

/-- The cylinders of a setting are conic. -/
theorem _root_.KnotContact.Compactness.IsSetting.exists_isConicMap
    (hV : Compactness.IsSetting 𝒯 L R V) (h : ∀ i, ∃ κ : ℝ, 0 < κ * V.action i ∧ ∀ a : ℝ, 0 < a →
      ∀ z ∈ upperHalf, z ≠ 0 → V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z)) :
    ∃ κ : ν → ℝ, ∀ i, 0 < κ i * V.action i ∧ IsConicMap L (V.map i) (κ i) := by
  choose κ h1 h2 using h
  refine ⟨κ, fun i => ⟨h1 i, ?_⟩⟩
  obtain ⟨T, -, hT, -⟩ := hV.isBoundedCurve i
  refine ⟨hT.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩, fun z hz hz0 => hT.mapsTo ⟨hz0, hz⟩,
    fun s hs => hT.boundary ⟨by simpa using hs, ?_⟩, h2 i⟩
  rw [upperHalf, Complex.frontier_setOfPred_le_im]
  exact Complex.ofReal_im s

variable {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν}

/-- Discs that hang at punctures of another one have necks there. -/
theorem HasRate.exists_hasNecks (hr : HasRate 𝒯 L R V δ) (hD : D.target ∈ 𝒯)
    (hD' : IsEndDisc D.target L R V D.point c e D.map) (hE : ∀ i, (E i).target ∈ 𝒯)
    (hE' : ∀ i, IsEndDisc (E i).target L R V (E i).point (e (p i)) (e' i) (E i).map) :
    ∃ a a' : ι → ℝ, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ C in atTop,
      HasNecks D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i))
        (fun i => V.map (e (p i))) a a' r C δ := by
  obtain ⟨-, Z, f, hZ, hf, hw⟩ := hD'
  have hpZ (i : ι) : D.point (p i) ∈ Z := Finset.mem_coe.1 (hZ ▸ mem_range_self _)
  choose a ha h1 using fun i => hr.exists_end hD hw (hpZ i)
  choose a' ha' h2 using fun i => let ⟨_, _, _, _, _, hw'⟩ := hE' i; hr.exists_top (hE i) hw'
  refine ⟨a, a', (eventually_all.2 h1).mono fun r hr' => ?_⟩
  filter_upwards [eventually_all.2 hr', eventually_all.2 h2] with C h3 h4
  simp only [hf] at h3
  exact ⟨fun i => ⟨ha i, ha' i⟩, h3, h4⟩

end Necks

end KnotContact.Gluing
