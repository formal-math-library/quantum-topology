import Canon.Knot.DiscStringLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# String links are immersed

Over any points there are vertical segments, smoothly and injectively parametrised with the
collars of a string link, whose speed vanishes half way up: they satisfy every other condition on
a string link, and they are none.

## Main results

* `DiscStringLink.exists_cusp_not_stringLink`: such a parametrisation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscStringLink

/-- The height `t ↦ 1/2 + (t - 1/2) σ(16 (t - 1/2)²)`, with `σ` a smooth transition, is smooth and
increasing, is the identity off `[1/4, 3/4]` and has derivative zero at `1/2`. -/
theorem exists_height_deriv_eq_zero :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → h t = t) ∧
      deriv h (1 / 2) = 0 := by
  have hsq : ContDiff ℝ ∞ fun w : ℝ => Real.smoothTransition (16 * w ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2))
  let F : ℝ → ℝ := fun w => w * Real.smoothTransition (16 * w ^ 2)
  have hF : ContDiff ℝ ∞ F := contDiff_id.mul hsq
  have hodd : ∀ w, F (-w) = -F w := fun w => by simp [F]
  have hpos : StrictMonoOn F (Ici 0) := by
    intro a (ha : 0 ≤ a) b _ hab
    have hT := Real.smoothTransition.pos_of_pos
      (show (0 : ℝ) < 16 * b ^ 2 by have := ha.trans_lt hab; positivity)
    calc a * Real.smoothTransition (16 * a ^ 2) ≤ a * Real.smoothTransition (16 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
            (by nlinarith)) ha
      _ < b * Real.smoothTransition (16 * b ^ 2) := mul_lt_mul_of_pos_right hab hT
  have hmono : StrictMono F := by
    intro a b hab
    rcases le_or_gt 0 a with ha | ha
    · exact hpos ha (ha.trans hab.le) hab
    have hF0 : F 0 = 0 := zero_mul _
    rcases le_or_gt 0 b with hb | hb
    · have h₁ := hpos self_mem_Ici (neg_pos.2 ha).le (neg_pos.2 ha)
      have h₂ : F 0 ≤ F b := hb.eq_or_lt.elim (fun e => (congrArg F e).le)
        fun e => (hpos self_mem_Ici hb e).le
      rw [hodd, hF0] at h₁
      rw [hF0] at h₂
      linarith
    · have h₁ := hpos (neg_pos.2 hb).le (neg_pos.2 ha).le (neg_lt_neg hab)
      rw [hodd, hodd] at h₁
      linarith
  refine ⟨fun t => 1 / 2 + F (t - 1 / 2), contDiff_const.add (hF.comp
    (contDiff_id.sub contDiff_const)), fun a b hab => ?_, fun t ht => ?_, ?_⟩
  · simpa using hmono (show a - 1 / 2 < b - 1 / 2 by linarith)
  · have h1 : 1 ≤ 16 * (t - 1 / 2) ^ 2 := by
      rcases ht with ht | ht <;> nlinarith
    simp only [F, Real.smoothTransition.one_of_one_le h1]
    ring
  · have hd : HasDerivAt F 0 0 := by
      have := (hasDerivAt_id (0 : ℝ)).mul ((hsq.differentiable (by simp)) 0).hasDerivAt
      simpa [F, Pi.mul_def] using this
    have hd' : HasDerivAt F 0 ((1 / 2 : ℝ) - 1 / 2) := by simpa using hd
    exact ((hd'.comp_sub_const (1 / 2) (1 / 2)).const_add (1 / 2)).deriv

/-- Over any points, one at least, there is a height `h` such that the strings `t ↦ (p i, h t)`
are smooth, injective and disjoint, stay in the open cylinder between the ends and are vertical
at unit speed near both ends, and are no string link: their speed vanishes half way up. -/
theorem exists_cusp_not_stringLink {n : ℕ} (p : Fin (n + 1) ↪ openDisc) :
    ∃ h : ℝ → ℝ, (∀ i, ContDiff ℝ ∞ fun t => ((p i : ℂ), h t)) ∧
      (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → h t = t) ∧
      (∀ t, 0 < t → t < 1 → h t ∈ Ioo (0 : ℝ) 1) ∧
      (Function.Injective fun w : Fin (n + 1) × ℝ => ((p w.1 : ℂ), h w.2)) ∧
      (∀ i, deriv (fun t => ((p i : ℂ), h t)) (1 / 2) = 0) ∧
      ¬ ∃ γ : DiscStringLink p, ∀ i t, γ.curve i t = ((p i : ℂ), h t) := by
  obtain ⟨h, hh, hmono, hout, hd⟩ := exists_height_deriv_eq_zero
  refine ⟨h, fun i => contDiff_const.prodMk hh, hout, fun t h0 h1 => ?_, ?_, fun i => ?_, ?_⟩
  · exact ⟨hout 0 (Or.inl (by norm_num)) ▸ hmono h0, hout 1 (Or.inr (by norm_num)) ▸ hmono h1⟩
  · rintro ⟨i, s⟩ ⟨j, t⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (p.injective (Subtype.ext e₁)) (hmono.injective e₂)
  · have e : HasDerivAt (fun t => ((p i : ℂ), h t)) ((0 : ℂ), deriv h (1 / 2)) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (p i : ℂ)).prodMk
        ((hh.differentiable (by simp)) (1 / 2)).hasDerivAt
    rw [e.deriv, hd]
    rfl
  · rintro ⟨γ, hγ⟩
    have hs : γ.strand 0 = fun _ => p 0 := funext fun t =>
      Subtype.ext (congrArg Prod.fst (hγ 0 t))
    have hh' : γ.height 0 = h := funext fun t => congrArg Prod.snd (hγ 0 t)
    rcases γ.velocity_ne_zero 0 (1 / 2) with hv | hv
    · exact hv (by rw [hs, mfderiv_const])
    · exact hv (hh' ▸ hd)

end DiscStringLink

end
