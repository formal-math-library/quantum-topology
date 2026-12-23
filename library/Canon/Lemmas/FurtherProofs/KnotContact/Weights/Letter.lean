/-
A half disc near a chord carries the letter of its puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Reading

/-!
# Half discs near a chord

A half disc with one puncture whose covectors are near those of a framed chord carries the letter of
the puncture: the frame of the chord serves for the half disc, and the coordinates stay near those
of the two ends of the chord.

## Main results

* `KnotContact.LinkCoordinates.HasCoordinates.exists_near`: coordinates of near points.
* `KnotContact.LinkCoordinates.FramedChord.exists_carries`: the word of a half disc near a chord.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- Boundary points near a unit covector are on its component and have coordinates near its own. -/
theorem HasCoordinates.exists_near {y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {w : Fin 3 → ℝ}
    (hw : S.HasCoordinates y g w) (hy : ‖y.2‖ = 1) (hg : (adPair g).1 ≠ -imQuat y.2) :
    ∃ η > 0, ∀ x ∈ conormalCone K ∪ fibreCone p, dist (unitCovector x) y ≤ η →
      (x.1 = p ↔ y.1 = p) ∧ ∃ v, S.HasCoordinates x g v ∧ dist v w ≤ 1 / 4 := by
  have e : unitCovector y = y := Prod.ext rfl (by simp [unitCovector, hy])
  obtain ⟨η₁, hη₁, h₁⟩ := S.exists_hasCoordinates_near (norm_pos_iff.2 fun h0 => hg
    (eq_neg_of_add_eq_zero_left h0)) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.eventually_nhds_iff.1 (S.eventually_iff y.1)
  refine ⟨min η₁ (η₂ / 2), by positivity, fun x hx hxy => ⟨?_, ?_⟩⟩
  · exact h₂ (((le_max_left _ _).trans hxy).trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hη₂))) x hx rfl
  · exact h₁ y x g g w hw hx (by
      change _ ≤ ‖_ + imQuat (unitCovector y).2‖
      rw [e]) (by rw [e]; exact hxy.trans (min_le_left _ _)) (by simpa using hη₁.le)

/-- **A half disc near a chord carries its letter.** -/
theorem FramedChord.exists_carries (c : S.FramedChord) :
    ∃ η > 0, ∀ {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) {ι : Type}
      (u : ℂ → Phase) (x : ι → ℝ) (e : ι → S.FramedChord) (letter : ι → W) (i : ι) (m r : ℝ),
      e i = c → |x i - m| < r → (∀ j, j ≠ i → r < |x j - m|) →
      (∀ t : ℝ, (∀ j, t ≠ x j) → u t ∈ conormalCone K ∪ fibreCone p) →
      (∀ z ∈ upperHalf, ‖z - m‖ ≤ r → z ≠ x i →
        dist (unitCovector (u z)) (c.curve (z - x i).arg) ≤ η) →
      S.Carries κ u x e letter m r c (letter i) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  obtain ⟨η₁, hη₁, H₁⟩ := c.right_mem.exists_near (c.norm_eq_one 0 h₀) (c.ne 0 h₀)
  obtain ⟨η₂, hη₂, H₂⟩ := c.left_mem.exists_near (c.norm_eq_one _ hpi) (c.ne _ hpi)
  obtain ⟨η₃, hη₃, H₃⟩ := c.exists_dist
  refine ⟨min η₁ (min η₂ η₃), by positivity, ?_⟩
  intro W _ κ ι u x e letter i m r hi hir hj hu h
  have hI {t : ℝ} : t ∈ Icc (m - r) (m + r) ↔ ‖(t : ℂ) - m‖ ≤ r := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff, and_comm]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  let y : ℝ → Phase := fun t => if t < x i then c.curve Real.pi else c.curve 0
  let w : ℝ → Fin 3 → ℝ := fun t => if t < x i then c.left else c.right
  let a : ℝ → W := fun t => if t < x i then 1 else letter i
  have hne {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) (hti : t ≠ x i) : ∀ j, t ≠ x j := by
    rintro j rfl
    exact (hj j fun h => hti (h ▸ rfl)).not_ge (by simpa [← Complex.ofReal_sub] using hI.1 ht)
  have near {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) (hti : t ≠ x i) : ((u t).1 = p ↔ (y t).1 = p) ∧
      ∃ v, S.HasCoordinates (u t) c.frame v ∧ dist v (w t) ≤ 1 / 4 := by
    have h₁ := h t (Complex.ofReal_im t).ge (hI.1 ht) (Complex.ofReal_injective.ne hti)
    rw [← Complex.ofReal_sub] at h₁
    obtain htx | htx := hti.lt_or_gt
    · rw [Complex.arg_ofReal_of_neg (sub_neg.2 htx)] at h₁
      simp only [y, w, if_pos htx]
      exact H₂ _ (hu t (hne ht hti)) (h₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · rw [Complex.arg_ofReal_of_nonneg (sub_nonneg.2 htx.le)] at h₁
      simp only [y, w, if_neg htx.not_gt]
      exact H₁ _ (hu t (hne ht hti)) (h₁.trans (min_le_left _ _))
  have hF {t : ℝ} {v : Fin 3 → ℝ} (hd : dist v (w t) ≤ 1 / 4) :
      a t * κ (Multiplicative.ofAdd (nearTurns v (w t))) = a t := by
    rw [nearTurns_eq_zero (by linarith), ofAdd_zero, map_one, mul_one]
  have hwl {t : ℝ} (h : t < x i) : w t = c.left := if_pos h
  have hwr {t : ℝ} (h : ¬t < x i) : w t = c.right := if_neg h
  have hji {j : ι} (h : |x j - m| ≤ r) : j = i := by_contra fun h' => (hj j h').not_ge h
  obtain ⟨hl, hr⟩ := abs_lt.1 hir
  refine ⟨fun _ => c.frame, fun t v => a t * κ (Multiplicative.ofAdd (nearTurns v (w t))),
    continuous_const, fun z hz hzr hzx => ?_, fun _ _ => rfl, fun j hjr => ?_,
    ⟨fun t ht hti => (near ht (hti i)).2.imp fun _ h => h.1, fun t _ _ v n _ _ => ?_,
      fun t ht hti v hv => ?_, fun j hjI => ?_⟩, ?_, ?_⟩
  · exact H₃ _ ⟨Complex.arg_nonneg_iff.2 (by simpa [upperHalf] using hz), Complex.arg_le_pi _⟩ _
      ((h z hz hzr (hzx i)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  · rw [hji hjr, hi]
    exact ⟨hir, .of_forall fun _ => rfl⟩
  · rw [nearTurns_add_turns, mul_assoc, ← map_mul, ← ofAdd_add, sub_add_cancel]
  · obtain ⟨hp, v₀, hv₀, hd⟩ := near ht (hti i)
    obtain ⟨n, rfl⟩ := hv.exists_turns hv₀
    have hs : ∀ᶠ s in 𝓝 t, (s < x i ↔ t < x i) ∧ s ≠ x i := by
      obtain h | h := (hti i).lt_or_gt
      · exact (eventually_lt_nhds h).mono fun s hs => ⟨iff_of_true hs h, hs.ne⟩
      · exact (eventually_gt_nhds h).mono fun s hs => ⟨iff_of_false hs.not_gt h.not_gt, hs.ne'⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with s hsI ⟨hst, hsi⟩
    obtain ⟨hp', v₁, hv₁, hd₁⟩ := near hsI hsi
    simp only [y, w, a, hst] at hp hp' hd hd₁ ⊢
    refine ⟨v₁ + turns (-n), ?_, ?_, ?_⟩
    · by_cases hps : (u s).1 = p
      · obtain rfl := hv.eq_zero (hp.2 (hp'.1 hps))
        have hn : n = 0 := (nearTurns_eq (v := 0) (w := 0) (by
          rw [hv₀.eq_zero (hp.2 (hp'.1 hps)), dist_self]
          norm_num)).symm.trans (nearTurns_eq_zero (by simp))
        rwa [hn, neg_zero, turns_zero, add_zero]
      · exact hv₁.add_turns hps _
    · have e : v₁ + turns (-n) + turns n = v₁ := by
        ext
        simp [turns]
      rw [← dist_add_right _ _ (turns n), e]
      exact (dist_triangle_right _ _ _).trans (by linarith)
    · rw [nearTurns_add_turns, nearTurns_eq_zero (by linarith), nearTurns_eq (by linarith),
        zero_sub, neg_neg]
  · obtain rfl : j = i := hji (abs_sub_le_iff.2 ⟨by linarith [hjI.2], by linarith [hjI.1]⟩)
    have hx : ∀ᶠ s in 𝓝 (x j), s ∈ Icc (m - r) (m + r) := Icc_mem_nhds (by linarith) (by linarith)
    refine ⟨1, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hx] with s hs hsI
      obtain ⟨-, v, hv, hd⟩ := near hsI (ne_of_lt hs)
      refine ⟨v, hv, ?_, (hF hd).trans (if_pos hs)⟩
      rw [hi]
      exact (hwl hs ▸ hd).trans (by norm_num)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hx] with s hs hsI
      obtain ⟨-, v, hv, hd⟩ := near hsI (ne_of_gt hs)
      refine ⟨v, hv, ?_, (hF hd).trans ((if_neg (not_lt_of_gt hs)).trans (one_mul _).symm)⟩
      rw [hi]
      exact (hwr (not_lt_of_gt hs) ▸ hd).trans (by norm_num)
  · have hs : m - r < x i := by linarith
    obtain ⟨-, v, hv, hd⟩ := near ⟨le_rfl, by linarith⟩ hs.ne
    exact ⟨v, hv, (hwl hs ▸ hd).trans (by norm_num),
      (hF hd).trans (if_pos hs)⟩
  · have hs : ¬m + r < x i := by linarith
    obtain ⟨-, v, hv, hd⟩ := near (t := m + r) ⟨by linarith, le_rfl⟩ (by linarith)
    exact ⟨v, hv, (hwr hs ▸ hd).trans (by norm_num),
      (hF hd).trans (if_neg hs)⟩

end LinkCoordinates

end KnotContact
