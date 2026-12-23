import Canon.Lemmas.GeometricCanonicalBasis.LinePair
import Canon.Lemmas.GeometricCanonicalBasis.SplitRepresentation

/-!
# Other lines in the plane of two neighbours

In a decomposition of a representation into lines one may replace two neighbouring lines at the
same vertex by any other pair of lines with the same sum.
-/

universe u

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {n N : ℕ} {w : Fin n → I} {R : Type*} [CommRing R]
  {x : Ω → Matrix (Fin N) (Fin N) R} {f : Fin n → Matrix (Fin N) (Fin N) R} {a b : Fin n}
  {g g' : Matrix (Fin N) (Fin N) R}

/-- Put the lines `g` and `g'` in the places `a` and `b`. -/
def replaceLines (f : Fin n → Matrix (Fin N) (Fin N) R) (a b : Fin n)
    (g g' : Matrix (Fin N) (Fin N) R) (r : Fin n) : Matrix (Fin N) (Fin N) R :=
  if r = a then g else if r = b then g' else f r

/-- The new lines have the same sum if their own sum is the same. -/
theorem sum_replaceLines (hab : a ≠ b) (hg : g + g' = f a + f b) {A : Finset (Fin n)}
    (hA : a ∈ A ↔ b ∈ A) : ∑ r ∈ A, replaceLines f a b g g' r = ∑ r ∈ A, f r := by
  have h (r : Fin n) : replaceLines f a b g g' r =
      f r + ((if r = a then g - f a else 0) + if r = b then g' - f b else 0) := by
    unfold replaceLines
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₁.symm.trans h₂) hab
    · simp [h₁]
    · simp [h₂]
    · simp
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_congr hA.symm rfl rfl]
  split_ifs
  · rw [sub_add_sub_comm, hg, sub_self, add_zero]
  · simp

/-- Two neighbouring lines at the same vertex may be replaced by two other lines in their plane. -/
theorem IsLineSplitting.replace (h : IsLineSplitting out inn w (fun _ r s => r ≤ s) x f)
    (hloop : ∀ h, out h ≠ inn h) (hab : a.1 + 1 = b.1) (hw : w a = w b)
    (hg : IsLinePair (f a + f b) g g') :
    IsLineSplitting out inn w (fun _ r s => r ≤ s) x (replaceLines f a b g g') := by
  have hne : a ≠ b := fun h => by subst h; omega
  have hl {u : Matrix (Fin N) (Fin N) R} (hu : (f a + f b) * u = u) {r : Fin n} (hr : r ≠ a)
      (hr' : r ≠ b) (hwr : w r = w a) : f r * u = 0 := by
    rw [← hu, ← mul_assoc, mul_add, h.mul_eq_zero r a hr hwr, h.mul_eq_zero r b hr' (hwr.trans hw),
      add_zero, zero_mul]
  have hl' {u : Matrix (Fin N) (Fin N) R} (hu : u * (f a + f b) = u) {r : Fin n} (hr : r ≠ a)
      (hr' : r ≠ b) (hwr : w r = w a) : u * f r = 0 := by
    rw [← hu, mul_assoc, add_mul, h.mul_eq_zero a r hr.symm hwr.symm,
      h.mul_eq_zero b r hr'.symm (hwr.trans hw).symm, add_zero, mul_zero]
  refine ⟨fun r => ?_, fun r s hrs hrs' => ?_, fun c r hr => ?_⟩
  · unfold replaceLines
    split_ifs
    exacts [hg.isLine_left, hg.isLine_right, h.isLine r]
  · unfold replaceLines
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    · exact absurd (h₁.trans h₂.symm) hrs
    · exact hg.mul_eq_zero
    · exact hl' hg.mul_right h₂ h₃ (hrs'.symm.trans (congrArg w h₁))
    · exact hg.mul_eq_zero'
    · exact absurd (h₄.trans h₆.symm) hrs
    · exact hl' hg.symm.mul_right h₅ h₆ (hrs'.symm.trans ((congrArg w h₄).trans hw.symm))
    · exact hl hg.mul_left h₁ h₄ (hrs'.trans (congrArg w h₇))
    · exact hl hg.symm.mul_left h₁ h₄ (hrs'.trans ((congrArg w h₈).trans hw.symm))
    · exact h.mul_eq_zero r s hrs hrs'
  · classical
    have hA : a ∈ Finset.univ.filter (fun s => w s = inn c ∧ r ≤ s) ↔
        b ∈ Finset.univ.filter (fun s => w s = inn c ∧ r ≤ s) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw]
      refine and_congr_right fun h' => ⟨fun h => h.trans ?_, fun h => ?_⟩
      · rw [Fin.le_def]; omega
      · have : r ≠ b := fun h'' => hloop c (hr.symm.trans ((congrArg w h'').trans h'))
        rw [Fin.le_def] at *
        omega
    have hs := sum_replaceLines hne hg.add_eq hA
    have key (ha : w a = out c) {u : Matrix (Fin N) (Fin N) R} (hu : (f a + f b) * u = u)
        (hr' : r = a ∨ r = b) :
        (∑ s with w s = inn c ∧ r ≤ s, f s) * x c * u = x c * u := by
      have h₁ (q : Fin n) (hq : q = a ∨ q = b) :
          (∑ s with w s = inn c ∧ r ≤ s, f s) * x c * f q = x c * f q := by
        have hwq : w q = out c := by
          rcases hq with rfl | rfl
          exacts [ha, hw.symm.trans ha]
        rw [← h.stable c q hwq]
        congr 3
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hs => ?_
        have : s ≠ a := fun h' => hloop c (ha.symm.trans ((congrArg w h').symm.trans hs))
        rw [Fin.le_def, Fin.le_def]
        rcases hq with rfl | rfl <;> rcases hr' with rfl | rfl <;> omega
      rw [← hu, ← mul_assoc, ← mul_assoc, mul_add, mul_add, h₁ a (.inl rfl), h₁ b (.inr rfl)]
    refine (congrArg (· * x c * _) ((Finset.sum_congr (by congr) fun _ _ => rfl).trans hs)).trans ?_
    unfold replaceLines
    split_ifs with h₁ h₂
    · exact key ((congrArg w h₁).symm.trans hr) hg.mul_left (.inl h₁)
    · exact key (hw.trans ((congrArg w h₂).symm.trans hr)) hg.symm.mul_left (.inr h₂)
    · rw [← h.stable c r hr]
      congr

end ComparisonTheorems.GeometricCanonicalBasis
