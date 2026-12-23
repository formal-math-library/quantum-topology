/-
Finiteness of the sides and the triangles that a geodesic meets, read from normalised vectors.
-/
import Canon.Lemmas.Hyperbolic.CuspLink.Piercing
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# What a geodesic meets is finite

Let the vectors `W c` be such that two of them have determinant of norm at least one and only
finitely many lie in each bounded set, as for the normalised parabolic vectors of a discrete
group.  Then a geodesic between two of the points meets only finitely many geodesics and
triangles whose determinants are bounded: the determinants with its ends are then bounded.

## Main results

* `PlanarPolygon.finite_linked`: geodesics met by a geodesic.
* `PlanarPolygon.finite_pierced`: triangles pierced by a geodesic.
-/

open Complex
open FareySet.Developing (hdet hdet_swap)
open scoped ComplexConjugate Real

namespace PlanarPolygon

/-- A vector is bounded by its determinants with two vectors of determinant at least one. -/
theorem norm_le_of_norm_hdet_le {p q a : ℂ × ℂ} {M : ℝ} (hpq : 1 ≤ ‖hdet p q‖)
    (hp : ‖hdet p a‖ ≤ M) (hq : ‖hdet q a‖ ≤ M) : ‖a‖ ≤ M * (‖p‖ + ‖q‖) := by
  have e : hdet p q • a = hdet a q • p + hdet p a • q := by
    ext <;> simp [hdet] <;> ring
  calc ‖a‖ ≤ ‖hdet p q‖ * ‖a‖ := le_mul_of_one_le_left (norm_nonneg _) hpq
    _ = ‖hdet a q • p + hdet p a • q‖ := by rw [← e, norm_smul]
    _ ≤ ‖hdet a q‖ * ‖p‖ + ‖hdet p a‖ * ‖q‖ := by
      rw [← norm_smul, ← norm_smul]
      exact norm_add_le _ _
    _ ≤ M * ‖p‖ + M * ‖q‖ := by
      rw [hdet_swap q a, norm_neg]
      gcongr
    _ = M * (‖p‖ + ‖q‖) := by ring

/-- The determinants of four points of a negative cross-ratio are bounded. -/
theorem norm_hdet_le_of_arg_cr {p q a b : ℂ × ℂ} {D : ℝ} (hqb : 1 ≤ ‖hdet q b‖)
    (hpb : 1 ≤ ‖hdet p b‖) (hab : ‖hdet a b‖ ≤ D) (h : arg (cr p q a b) = π) :
    ‖hdet p a‖ ≤ ‖hdet p q‖ * D ∧ ‖hdet q a‖ ≤ ‖hdet p q‖ * D := by
  obtain ⟨hre, him⟩ := arg_eq_pi_iff.1 h
  set P := hdet p a * hdet q b
  set Q := hdet p b * hdet q a
  have hQ : Q ≠ 0 := fun e => by
    simp only [cr] at hre
    rw [show hdet p b * hdet q a = 0 from e, div_zero] at hre
    simp at hre
  have ht : P = ((cr p q a b).re : ℂ) * Q := by
    have e : ((cr p q a b).re : ℂ) = cr p q a b := Complex.ext rfl (by simp [him])
    rw [e]
    exact (div_mul_cancel₀ P hQ).symm
  have hPQ : ‖P‖ + ‖Q‖ = ‖hdet p q‖ * ‖hdet a b‖ := by
    have e : hdet p q * hdet a b = (((cr p q a b).re - 1 : ℝ) : ℂ) * Q := by
      rw [show hdet p q * hdet a b = P - Q by simp only [P, Q, hdet]; ring, ht]
      push_cast
      ring
    rw [← norm_mul (hdet p q), e, ht, norm_mul _ Q, norm_mul _ Q, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hre,
      abs_of_neg (by linarith : (cr p q a b).re - 1 < 0)]
    ring
  have hD : ‖hdet p q‖ * ‖hdet a b‖ ≤ ‖hdet p q‖ * D := by gcongr
  have hP : ‖hdet p a‖ ≤ ‖P‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hqb
  have hQ' : ‖hdet q a‖ ≤ ‖Q‖ := by
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hpb
  constructor <;> linarith [norm_nonneg P, norm_nonneg Q]

/-- A geodesic pierces a triangle also when it runs backwards. -/
theorem Pierces.reverse {p q a b c : ℂ × ℂ} (h : Pierces p q a b c) : Pierces q p a b c := by
  have e : ∀ {u : ℂ}, u ≠ 0 → (0 < u⁻¹.im ↔ u.im < 0) ∧ (u⁻¹.im < 0 ↔ 0 < u.im) := fun {u} hu => by
    have hn := normSq_pos.2 hu
    rw [inv_im, lt_div_iff₀ hn, div_lt_iff₀ hn, zero_mul, neg_pos, neg_lt_zero]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hne : ∀ {u : ℂ}, 0 < u.im ∨ u.im < 0 → u ≠ 0 := fun h e => by simp [e] at h
  unfold Pierces
  rw [cr_inv' p q a b, cr_inv' p q b c, cr_inv' p q c a]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨(e (hne (Or.inl h1))).2.2 h1, (e (hne (Or.inl h2))).2.2 h2,
      (e (hne (Or.inl h3))).2.2 h3⟩
  · exact Or.inl ⟨(e (hne (Or.inr h1))).1.2 h1, (e (hne (Or.inr h2))).1.2 h2,
      (e (hne (Or.inr h3))).1.2 h3⟩

/-- A geodesic pierces a triangle whichever vertex comes first. -/
theorem Pierces.rotate {p q a b c : ℂ × ℂ} (h : Pierces p q a b c) : Pierces p q b c a := by
  unfold Pierces at *
  tauto

/-- The determinant of an end of a geodesic with a vertex of a pierced triangle is bounded. -/
theorem Pierces.norm_hdet_le {p q a b c : ℂ × ℂ} {D : ℝ} (h : Pierces p q a b c)
    (hqa : 1 ≤ ‖hdet q a‖) (hqb : 1 ≤ ‖hdet q b‖) (hqc : 1 ≤ ‖hdet q c‖)
    (hab : ‖hdet a b‖ ≤ D) (hca : ‖hdet c a‖ ≤ D) : ‖hdet p a‖ ≤ ‖hdet p q‖ * D := by
  have hne : ∀ {u : ℂ × ℂ}, 1 ≤ ‖hdet q u‖ → hdet q u ≠ 0 := fun hu e => by
    rw [e, norm_zero] at hu; linarith
  set s : ℂ × ℂ → ℂ := fun u => hdet p u / hdet q u with hs
  set μ : ℂ × ℂ → ℂ × ℂ → ℝ := fun u v => (s u * conj (s v)).im with hμ
  have hcr : ∀ {u v : ℂ × ℂ}, (cr p q u v).im = μ u v * (normSq (s v))⁻¹ := fun {u v} => by
    have e : cr p q u v = s u * (s v)⁻¹ := by
      simp only [cr, hs, inv_div]
      ring
    rw [e, Complex.inv_def, ← mul_assoc, im_mul_ofReal]
  have hpos : (0 < μ a b ∧ 0 < μ b c ∧ 0 < μ c a) ∨ (μ a b < 0 ∧ μ b c < 0 ∧ μ c a < 0) := by
    have h1 : ∀ {u v : ℂ × ℂ}, 0 < μ u v * (normSq (s v))⁻¹ → 0 < μ u v := fun hh =>
      pos_of_mul_pos_left hh (inv_nonneg.2 (normSq_nonneg _))
    have h2 : ∀ {u v : ℂ × ℂ}, μ u v * (normSq (s v))⁻¹ < 0 → μ u v < 0 := fun hh =>
      neg_of_mul_neg_left hh (inv_nonneg.2 (normSq_nonneg _))
    rcases h with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩ <;> rw [hcr] at i1 i2 i3
    exacts [Or.inl ⟨h1 i1, h1 i2, h1 i3⟩, Or.inr ⟨h2 i1, h2 i2, h2 i3⟩]
  have hkey : ((μ b c + μ c a + μ a b : ℝ) : ℂ) * s a =
      (μ c a : ℂ) * (s a - s b) + (μ a b : ℂ) * (s a - s c) := by
    apply Complex.ext <;> simp [hμ, Complex.mul_re, Complex.mul_im] <;> ring
  have hdiff : ∀ {v : ℂ × ℂ}, 1 ≤ ‖hdet q v‖ → ‖hdet a v‖ ≤ D →
      ‖s a - s v‖ * ‖hdet q a‖ ≤ ‖hdet p q‖ * D := fun {v} hv hd => by
    have e : (s a - s v) * hdet q a * hdet q v = hdet p q * hdet a v := by
      simp only [hs]
      field_simp [hne hqa, hne hv]
      simp only [hdet]
      ring
    calc ‖s a - s v‖ * ‖hdet q a‖ ≤ ‖s a - s v‖ * ‖hdet q a‖ * ‖hdet q v‖ :=
          le_mul_of_one_le_right (by positivity) hv
      _ = ‖hdet p q‖ * ‖hdet a v‖ := by rw [← norm_mul, ← norm_mul, e, norm_mul]
      _ ≤ ‖hdet p q‖ * D := by gcongr
  have hb := hdiff hqb hab
  have hc := hdiff hqc (by rwa [hdet_swap c a, norm_neg])
  have hle : |μ b c + μ c a + μ a b| * (‖s a‖ * ‖hdet q a‖) ≤
      |μ b c + μ c a + μ a b| * (‖hdet p q‖ * D) := by
    calc |μ b c + μ c a + μ a b| * (‖s a‖ * ‖hdet q a‖)
        = ‖((μ b c + μ c a + μ a b : ℝ) : ℂ) * s a‖ * ‖hdet q a‖ := by
          rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
      _ ≤ (|μ c a| * ‖s a - s b‖ + |μ a b| * ‖s a - s c‖) * ‖hdet q a‖ := by
          rw [hkey]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |μ c a| * (‖s a - s b‖ * ‖hdet q a‖) + |μ a b| * (‖s a - s c‖ * ‖hdet q a‖) := by ring
      _ ≤ |μ c a| * (‖hdet p q‖ * D) + |μ a b| * (‖hdet p q‖ * D) := by gcongr
      _ ≤ |μ b c + μ c a + μ a b| * (‖hdet p q‖ * D) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ ((by positivity : (0:ℝ) ≤ _).trans hb)
          rcases hpos with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
          · rw [abs_of_pos i3, abs_of_pos i1, abs_of_pos (by linarith)]; linarith
          · rw [abs_of_neg i3, abs_of_neg i1, abs_of_neg (by linarith)]; linarith
  have hsum : 0 < |μ b c + μ c a + μ a b| := by
    rcases hpos with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
    · exact abs_pos_of_pos (by linarith)
    · exact abs_pos_of_neg (by linarith)
  have := le_of_mul_le_mul_left hle hsum
  rwa [hs, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne hqa))] at this

variable {C : Type*} {W : C → ℂ × ℂ}

/-- **A geodesic meets only finitely many geodesics of bounded determinant.** -/
theorem finite_linked (hsep : ∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖)
    (hfin : ∀ R : ℝ, {c | ‖W c‖ ≤ R}.Finite) (D : ℝ) {p q : C} (hpq : p ≠ q) :
    {c | ∃ a b, a ≠ b ∧ a ∉ ({p, q} : Set C) ∧ b ∉ ({p, q} : Set C) ∧
      ‖hdet (W a) (W b)‖ ≤ D ∧ arg (cr (W p) (W q) (W a) (W b)) = π ∧
        (c = a ∨ c = b)}.Finite := by
  refine (hfin (‖hdet (W p) (W q)‖ * D * (‖W p‖ + ‖W q‖))).subset ?_
  rintro c ⟨a, b, -, ha, hb, hD, harg, hc⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
  have key : ∀ {u v : C}, v ≠ p → v ≠ q → ‖hdet (W u) (W v)‖ ≤ D →
      arg (cr (W p) (W q) (W u) (W v)) = π →
      ‖W u‖ ≤ ‖hdet (W p) (W q)‖ * D * (‖W p‖ + ‖W q‖) := fun {u v} hv hv' hd hh =>
    have h2 := norm_hdet_le_of_arg_cr (hsep _ _ hv'.symm) (hsep _ _ hv.symm) hd hh
    norm_le_of_norm_hdet_le (hsep _ _ hpq) h2.1 h2.2
  rcases hc with rfl | rfl
  · exact key hb.1 hb.2 hD harg
  · refine key ha.1 ha.2 (by rwa [hdet_swap, norm_neg]) ?_
    obtain ⟨hre, him⟩ := arg_eq_pi_iff.1 harg
    rw [cr_inv, arg_eq_pi_iff, inv_re, inv_im, him]
    refine ⟨div_neg_of_neg_of_pos hre (normSq_pos.2 fun e => by simp [e] at hre), by simp⟩

/-- **A geodesic pierces only finitely many triangles of bounded determinants.** -/
theorem finite_pierced (hsep : ∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖)
    (hfin : ∀ R : ℝ, {c | ‖W c‖ ≤ R}.Finite) (D : ℝ) {p q : C} (hpq : p ≠ q) :
    {c | ∃ a b d, a ≠ b ∧ b ≠ d ∧ d ≠ a ∧ a ∉ ({p, q} : Set C) ∧ b ∉ ({p, q} : Set C) ∧
      d ∉ ({p, q} : Set C) ∧ ‖hdet (W a) (W b)‖ ≤ D ∧ ‖hdet (W b) (W d)‖ ≤ D ∧
      ‖hdet (W d) (W a)‖ ≤ D ∧ Pierces (W p) (W q) (W a) (W b) (W d) ∧
        (c = a ∨ c = b ∨ c = d)}.Finite := by
  refine (hfin (‖hdet (W p) (W q)‖ * D * (‖W p‖ + ‖W q‖))).subset ?_
  rintro c ⟨a, b, d, -, -, -, ha, hb, hd, hab, hbd, hda, hpi, hc⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb hd
  have key : ∀ {u v w : C}, u ≠ p ∧ u ≠ q → v ≠ p ∧ v ≠ q → w ≠ p ∧ w ≠ q →
      ‖hdet (W u) (W v)‖ ≤ D → ‖hdet (W w) (W u)‖ ≤ D →
      Pierces (W p) (W q) (W u) (W v) (W w) →
      ‖W u‖ ≤ ‖hdet (W p) (W q)‖ * D * (‖W p‖ + ‖W q‖) := by
    intro u v w hu hv hw h1 h2 h3
    refine norm_le_of_norm_hdet_le (hsep _ _ hpq) (h3.norm_hdet_le (hsep _ _ hu.2.symm)
      (hsep _ _ hv.2.symm) (hsep _ _ hw.2.symm) h1 h2) ?_
    have h4 := h3.reverse.norm_hdet_le (hsep _ _ hu.1.symm) (hsep _ _ hv.1.symm)
      (hsep _ _ hw.1.symm) h1 h2
    rwa [hdet_swap (W p) (W q), norm_neg] at h4
  rcases hc with rfl | rfl | rfl
  · exact key ha hb hd hab hda hpi
  · exact key hb hd ha hbd hab hpi.rotate
  · exact key hd ha hb hda hbd hpi.rotate.rotate

end PlanarPolygon
