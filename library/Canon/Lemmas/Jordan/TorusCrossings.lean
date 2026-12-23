/-
Lower bound for the crossings of two closed paths of the torus.
-/
import Canon.Lemmas.Jordan.StripCrossing
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Crossings of closed paths in the torus

Two paths in the plane that close in the torus with classes `a` and `b`, the first primitive,
agree modulo the lattice at no fewer pairs of parameters than the absolute value of the
determinant of `a` and `b`.  If both start in the lattice and avoid it between their ends, one
pair is the common start; so two arcs of a punctured torus of these classes meet in at least one
point fewer than that absolute value.

Route: in the coordinates of `a` and `b` the periodic extensions are within bounded distance of
the two axes, so every translate of the second meets the first by the crossing lemma; the
determinant with `a` tells the translates apart modulo both periods.

## Main results

* `Jordan.natAbs_det_le_encard_congr`: the bound for closed paths.
* `Jordan.natAbs_det_le_encard_interior_add_one`: the bound for arcs of a punctured torus.
-/

open Set Function

namespace Jordan

/-- The lattice point of two integers. -/
private def pt (m : ℤ × ℤ) : ℂ := (m.1 : ℂ) + (m.2 : ℂ) * Complex.I

@[simp] private theorem pt_re (m : ℤ × ℤ) : (pt m).re = m.1 := by simp [pt]

@[simp] private theorem pt_im (m : ℤ × ℤ) : (pt m).im = m.2 := by simp [pt]

/-- The extension of a path that closes up to a translation to a path of the whole line. -/
private noncomputable def periodic (α : ℝ → ℂ) (a : ℂ) (x : ℝ) : ℂ :=
  α (Int.fract x) + (⌊x⌋ : ℂ) * a

private theorem continuous_periodic {α : ℝ → ℂ} {a : ℂ} (hα : ContinuousOn α (Icc 0 1))
    (h : α 1 = α 0 + a) : Continuous (periodic α a) := by
  have key : ∀ x : ℝ, periodic α a x = (fun t => α t - (t : ℂ) * a) (Int.fract x) + (x : ℂ) * a := by
    intro x
    have : ((Int.fract x : ℝ) : ℂ) = (x : ℂ) - (⌊x⌋ : ℂ) := by
      rw [Int.fract]; push_cast; ring
    simp only [periodic, this]; ring
  rw [show periodic α a = fun x : ℝ =>
      ((fun t : ℝ => α t - (t : ℂ) * a) ∘ Int.fract) x + (x : ℂ) * a from funext key]
  have hc : ContinuousOn (fun t : ℝ => α t - (t : ℂ) * a) (Icc 0 1) :=
    hα.sub (by fun_prop)
  refine (hc.comp_fract'' ?_).add (by fun_prop)
  simp [h]

/-- Translates of periodic paths of independent classes meet. -/
private theorem exists_periodic_eq {α β : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) {a b : ℤ × ℤ} (ha : α 1 = α 0 + pt a) (hb : β 1 = β 0 + pt b)
    (hD : a.1 * b.2 - a.2 * b.1 ≠ 0) (v : ℂ) :
    ∃ x y : ℝ, periodic α (pt a) x = periodic β (pt b) y + v := by
  set D : ℝ := (a.1 : ℝ) * b.2 - a.2 * b.1 with hDdef
  have hD' : D ≠ 0 := by rw [hDdef]; exact_mod_cast hD
  -- the coordinates along the two classes
  set φ : ℂ → ℂ := fun z => ((((b.2 : ℝ) * z.re - b.1 * z.im) / D : ℝ) : ℂ) +
    (((-(a.2 : ℝ) * z.re + a.1 * z.im) / D : ℝ) : ℂ) * Complex.I with hφ
  have hφre : ∀ z, (φ z).re = ((b.2 : ℝ) * z.re - b.1 * z.im) / D := fun z => by simp [hφ]
  have hφim : ∀ z, (φ z).im = (-(a.2 : ℝ) * z.re + a.1 * z.im) / D := fun z => by simp [hφ]
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hinj : ∀ z w, φ z = φ w → z = w := fun z w h => by
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [hφre, hφim, div_left_inj' hD'] at h1 h2
    apply Complex.ext <;> apply mul_left_cancel₀ hD' <;> rw [hDdef]
    · linear_combination (a.1 : ℝ) * h1 + (b.1 : ℝ) * h2
    · linear_combination (a.2 : ℝ) * h1 + (b.2 : ℝ) * h2
  have hshift : ∀ (z : ℂ) (x y : ℝ), φ (z + x * pt a + y * pt b) = φ z + x + y * Complex.I :=
    fun z x y => by
      apply Complex.ext <;>
        simp only [hφre, hφim, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, pt_re, pt_im, Complex.I_re, Complex.I_im] <;>
        field_simp <;> rw [hDdef] <;> ring
  -- both extensions stay near their axes
  set g : ℝ → ℂ := fun t => φ (α t - (t : ℂ) * pt a) with hg
  set g' : ℝ → ℂ := fun t => φ (β t - (t : ℂ) * pt b + v) with hg'
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := g)
    (hφc.comp_continuousOn (hα.sub (by fun_prop)))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := g')
    (hφc.comp_continuousOn ((hβ.sub (by fun_prop)).add continuousOn_const))
  obtain ⟨C, hle₁, hle₂⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C := ⟨_, le_max_left C₁ C₂, le_max_right C₁ C₂⟩
  have hfr : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfl : ∀ x : ℝ, (⌊x⌋ : ℂ) = (x : ℂ) - ((Int.fract x : ℝ) : ℂ) := fun x => by
    rw [Int.fract]; push_cast; ring
  have hA : ∀ x : ℝ, φ (periodic α (pt a) x) = g (Int.fract x) + x := fun x => by
    have h := hshift (α (Int.fract x) - ((Int.fract x : ℝ) : ℂ) * pt a) x 0
    rw [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, add_zero] at h
    simp only [hg, periodic, hfl]
    rw [← h]
    congr 1
    ring
  have hB : ∀ y : ℝ, φ (periodic β (pt b) y + v) = g' (Int.fract y) + y * Complex.I := fun y => by
    have h := hshift (β (Int.fract y) - ((Int.fract y : ℝ) : ℂ) * pt b + v) 0 y
    rw [Complex.ofReal_zero, zero_mul, add_zero, add_zero] at h
    simp only [hg', periodic, hfl]
    rw [← h]
    congr 1
    ring
  have hbA : ∀ x : ℝ, |(φ (periodic α (pt a) x)).re - x| ≤ C ∧
      |(φ (periodic α (pt a) x)).im| ≤ C := fun x => by
    have hb' := (hC₁ _ (hfr x)).trans hle₁
    rw [hA x]
    exact ⟨by simpa using (Complex.abs_re_le_norm _).trans hb',
      by simpa using (Complex.abs_im_le_norm _).trans hb'⟩
  have hbB : ∀ y : ℝ, |(φ (periodic β (pt b) y + v)).re| ≤ C ∧
      |(φ (periodic β (pt b) y + v)).im - y| ≤ C := fun y => by
    have hb' := (hC₂ _ (hfr y)).trans hle₂
    rw [hB y]
    exact ⟨by simpa using (Complex.abs_re_le_norm _).trans hb',
      by simpa using (Complex.abs_im_le_norm _).trans hb'⟩
  set N := 2 * C + 1
  have hN : ∀ x y : ℝ, |x| ≤ C → |y - N| ≤ C → x < y := fun x y hx hy => by
    have := abs_le.1 hx; have := abs_le.1 hy; linarith
  have hN' : ∀ x y : ℝ, |x| ≤ C → |y - -N| ≤ C → y < x := fun x y hx hy => by
    have := abs_le.1 hx; have := abs_le.1 hy; linarith
  obtain ⟨s, -, t, -, hst⟩ := exists_eq_of_crossing
    (γ := fun s => φ (periodic α (pt a) (N * (2 * s - 1))))
    (κ := fun t => φ (periodic β (pt b) (N * (2 * t - 1)) + v))
    ((hφc.comp ((continuous_periodic hα ha).comp (by fun_prop))).continuousOn)
    ((hφc.comp (((continuous_periodic hβ hb).comp (by fun_prop)).add continuous_const)).continuousOn)
    (fun t _ => hN' _ _ (hbB _).1 (by simpa using (hbA (N * (2 * 0 - 1))).1))
    (fun t _ => hN _ _ (hbB _).1 (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      (hbA (N * (2 * 1 - 1))).1))
    (fun s _ => hN' _ _ (hbA _).2 (by simpa using (hbB (N * (2 * 0 - 1))).2))
    (fun s _ => hN _ _ (hbA _).2 (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      (hbB (N * (2 * 1 - 1))).2))
  exact ⟨_, _, hinj _ _ hst⟩

/-- Two closed paths of the torus of classes `a` and `b`, with `a` primitive, agree at no fewer
pairs of parameters than the absolute value of the determinant of the classes. -/
theorem natAbs_det_le_encard_congr {α β : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) {a b : ℤ × ℤ}
    (ha : α 1 = α 0 + ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I))
    (hb : β 1 = β 0 + ((b.1 : ℂ) + (b.2 : ℂ) * Complex.I)) (hprim : IsCoprime a.1 a.2) :
    ((a.1 * b.2 - a.2 * b.1).natAbs : ℕ∞) ≤
      {q : ℝ × ℝ | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧
        ∃ m n : ℤ, α q.1 = β q.2 + ((m : ℂ) + (n : ℂ) * Complex.I)}.encard := by
  set D := a.1 * b.2 - a.2 * b.1
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  obtain ⟨u, w, huw⟩ := hprim
  -- one translate for each value of the determinant with `a` modulo `D`
  have hex : ∀ k : Fin D.natAbs, ∃ q : ℝ × ℝ, q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧
      ∃ m n : ℤ, α q.1 = β q.2 + pt (m, n) ∧ D ∣ a.1 * n - a.2 * m - (k : ℤ) := fun k => by
    obtain ⟨x, y, hxy⟩ := exists_periodic_eq hα hβ (a := a) (b := b) ha hb hD
      (pt (-w * (k : ℤ), u * (k : ℤ)))
    refine ⟨(Int.fract x, Int.fract y), ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
      ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, -w * (k : ℤ) + ⌊y⌋ * b.1 - ⌊x⌋ * a.1,
      u * (k : ℤ) + ⌊y⌋ * b.2 - ⌊x⌋ * a.2, ?_, ?_⟩
    · simp only [periodic, pt] at hxy ⊢
      push_cast at hxy ⊢
      linear_combination hxy
    · exact ⟨⌊y⌋, by linear_combination (k : ℤ) * huw⟩
  choose f hf₁ hf₂ m n hf hdvd using hex
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard (s := Set.range f) ?_)
  · rw [← Set.image_univ, Function.Injective.encard_image ?_, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    intro k l hkl
    have hmn : (m k, n k) = (m l, n l) := by
      have h1 := hf k
      rw [hkl, hf l] at h1
      have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      simp only [pt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im] at h2 h3
      ring_nf at h2 h3
      exact Prod.ext (by exact_mod_cast (by linarith : (m k : ℝ) = m l))
        (by exact_mod_cast (by linarith : (n k : ℝ) = n l))
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hmn
    have hdv := dvd_sub (hdvd k) (hdvd l)
    simp only [show m k = m l from h₁, show n k = n l from h₂] at hdv
    ring_nf at hdv
    have habs : ((l : ℤ) - k).natAbs < D.natAbs := by omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := D) (n := (l : ℤ) - k) (by
      have : (l : ℤ) - k = -(k : ℤ) + l := by ring
      rw [this]; exact hdv) habs
    exact Fin.ext (by omega)
  · rintro _ ⟨k, rfl⟩
    exact ⟨hf₁ k, hf₂ k, m k, n k, by simpa [pt] using hf k⟩

/-- Two arcs of a punctured torus of classes `a` and `b`, with `a` primitive, meet in at least one
point fewer than the absolute value of the determinant of the classes. -/
theorem natAbs_det_le_encard_interior_add_one {α β : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) {a b : ℤ × ℤ} (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (ha : α 1 = (a.1 : ℂ) + (a.2 : ℂ) * Complex.I) (hb : β 1 = (b.1 : ℂ) + (b.2 : ℂ) * Complex.I)
    (hprim : IsCoprime a.1 a.2)
    (hαo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m n : ℤ, α t ≠ (m : ℂ) + (n : ℂ) * Complex.I)
    (hβo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m n : ℤ, β t ≠ (m : ℂ) + (n : ℂ) * Complex.I) :
    ((a.1 * b.2 - a.2 * b.1).natAbs : ℕ∞) ≤
      {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
        ∃ m n : ℤ, α q.1 = β q.2 + ((m : ℂ) + (n : ℂ) * Complex.I)}.encard + 1 := by
  refine (natAbs_det_le_encard_congr hα hβ (a := a) (b := b) (by rw [hα0, zero_add, ha])
    (by rw [hβ0, zero_add, hb]) hprim).trans ?_
  refine (Set.encard_le_encard ?_).trans (Set.encard_insert_le _ ((0 : ℝ), (0 : ℝ)))
  rintro ⟨s, t⟩ ⟨hs, ht, m, n, h⟩
  rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
  · exact Or.inl rfl
  · refine absurd ?_ (hβo t ⟨ht0, ht.2⟩ (-m) (-n))
    rw [hα0] at h
    push_cast
    linear_combination -h
  · refine absurd ?_ (hαo s ⟨hs0, hs.2⟩ m n)
    rw [hβ0, zero_add] at h
    exact h
  · exact Or.inr ⟨⟨hs0, hs.2⟩, ⟨ht0, ht.2⟩, m, n, h⟩

end Jordan
