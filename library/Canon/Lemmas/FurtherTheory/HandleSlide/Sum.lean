/-
Slides of the handles of one summand of a boundary connected sum.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Slides
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor

/-!
# Slides of the handles of a summand

The surface `F_(g + k)` is the boundary connected sum of `F_g` and `F_k`.  A slide of the handles of
one summand is a slide of those of the sum, and the mapping cylinders of homeomorphisms of the
summands lie side by side in that of the homeomorphism of the sum.

## Main results

* `FurtherTheory.SlidesAlong.exists_sumLeft`, `FurtherTheory.SlidesAlong.exists_sumRight`.
* `FurtherTheory.isTensor_mappingCylinder`: mapping cylinders side by side.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

variable {m n : ℕ}

/-- A map which moves the handles of a summand, placed in the plane of the sum by the map `κ` of the
first coordinate: it translates the handles of the summand, which come after `a` others. -/
theorem MovesHandles.conj {f : ℝ × ℝ → ℝ × ℝ} {P : Fin m → ℝ × ℝ} (hf : MovesHandles P f)
    (hP : ∀ i, (P i).1 ∈ Icc 0 ((m : ℝ) - 1)) (κ : ℝ ≃ₜ ℝ) (a : ℕ)
    (hlin : ∀ x, ((m : ℝ) + 1) / 2 * (x + 1) ∈ Icc (7 / 12) ((m : ℝ) + 5 / 12) →
      ((n : ℝ) + 1) / 2 * (κ x + 1) = a + ((m : ℝ) + 1) / 2 * (x + 1))
    (hout : ∀ x, 1 ≤ |κ x| → 1 ≤ |x|) {P' : Fin n → ℝ × ℝ}
    (hP' : ∀ j : Fin n, (∃ i : Fin m, (j : ℕ) = a + i ∧ P' j = (a + (P i).1, (P i).2)) ∨
      P' j = (((j : ℕ) : ℝ), 0) ∧
        ∀ x, |((n : ℝ) + 1) / 2 * (κ x + 1) - ((j : ℕ) + 1)| ≤ 5 / 12 → 1 ≤ |x|) :
    MovesHandles P' fun p =>
      (κ.prodCongr (Homeomorph.refl ℝ)) (f ((κ.prodCongr (Homeomorph.refl ℝ)).symm p)) := by
  let L := κ.prodCongr (Homeomorph.refl ℝ)
  refine ⟨L.bijective.comp (hf.1.comp L.symm.bijective), fun p hp => ?_, fun j p hp => ?_⟩
  · obtain ⟨p, rfl⟩ := L.surjective p
    show L (f (L.symm (L p))) = L p
    rw [L.symm_apply_apply, hf.2.1]
    rcases le_max_iff.1 (show 1 ≤ max |κ p.1| |p.2| from hp) with h | h
    · exact (hout _ h).trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  · obtain ⟨p, rfl⟩ := L.surjective p
    show L (f (L.symm (L p))) = _
    rw [L.symm_apply_apply]
    have h1 : |((n : ℝ) + 1) / 2 * (κ p.1 + 1) - ((j : ℕ) + 1)| ≤ 5 / 12 := hp.1
    rcases hP' j with ⟨i, hij, e⟩ | ⟨e, h⟩
    · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hi : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have hj : ((j : ℕ) : ℝ) = a + (i : ℕ) := by exact_mod_cast hij
      have hx : ((m : ℝ) + 1) / 2 * (p.1 + 1) = ((n : ℝ) + 1) / 2 * (κ p.1 + 1) - a := by
        have hy : ∀ z : ℝ, ((m : ℝ) + 1) / 2 * (2 / ((m : ℝ) + 1) * z - 1 + 1) = z := fun z => by
          field_simp
          ring
        have h2 := hlin (2 / ((m : ℝ) + 1) * (((n : ℝ) + 1) / 2 * (κ p.1 + 1) - a) - 1) (by
          rw [hy]
          rw [abs_le] at h1
          constructor <;> linarith)
        rw [hy, add_sub_cancel] at h2
        have h3 := κ.injective (add_right_cancel (mul_left_cancel₀ (by positivity) h2))
        rw [← h3, hy, h3]
      have hp' : p ∈ footRegion m i := ⟨by
        show |((m : ℝ) + 1) / 2 * (p.1 + 1) - ((i : ℕ) + 1)| ≤ 5 / 12
        rw [hx, sub_sub, ← add_assoc, ← hj]
        exact h1, hp.2⟩
      rw [hf.2.2 i p hp', e]
      refine Prod.ext ?_ rfl
      show κ (p.1 + 2 / ((m : ℝ) + 1) * ((P i).1 - (i : ℕ))) =
        κ p.1 + 2 / ((n : ℝ) + 1) * (a + (P i).1 - (j : ℕ))
      have h4 : ((m : ℝ) + 1) / 2 * (p.1 + 2 / ((m : ℝ) + 1) * ((P i).1 - (i : ℕ)) + 1) =
          ((n : ℝ) + 1) / 2 * (κ p.1 + 1) - a + ((P i).1 - (i : ℕ)) := by
        rw [← hx]
        field_simp
        ring
      have h5 := hlin (p.1 + 2 / ((m : ℝ) + 1) * ((P i).1 - (i : ℕ))) (by
        have h6 := hP i
        rw [h4]
        rw [abs_le] at h1
        constructor <;> linarith [h6.1, h6.2])
      rw [h4] at h5
      have h7 : ((n : ℝ) + 1) / 2 * (κ p.1 + 2 / ((n : ℝ) + 1) * (a + (P i).1 - (j : ℕ))) =
          ((n : ℝ) + 1) / 2 * κ p.1 + (a + (P i).1 - (j : ℕ)) := by
        field_simp
      refine mul_left_cancel₀ (by positivity : ((n : ℝ) + 1) / 2 ≠ 0) ?_
      rw [h7]
      linarith
    · rw [hf.2.1 p ((h _ h1).trans (le_max_left _ _)), e, footShift_self, add_zero]

/-- **A slide in a summand**: the slide of `F_m`, placed in `F_n` by the map `κ` of the first
coordinate. -/
theorem SlidesAlong.exists_conj {P : I → Fin m → ℝ × ℝ}
    {φ : standardSurface m ≃ₜ standardSurface m} (h : SlidesAlong P φ)
    (hP : ∀ τ i, (P τ i).1 ∈ Icc 0 ((m : ℝ) - 1)) (κ : ℝ ≃ₜ ℝ) (a : ℕ)
    (hlin : ∀ x, ((m : ℝ) + 1) / 2 * (x + 1) ∈ Icc (7 / 12) ((m : ℝ) + 5 / 12) →
      ((n : ℝ) + 1) / 2 * (κ x + 1) = a + ((m : ℝ) + 1) / 2 * (x + 1))
    (hout : ∀ x, 1 ≤ |κ x| → 1 ≤ |x|) {P' : I → Fin n → ℝ × ℝ}
    (hP' : ∀ τ, ∀ j : Fin n, (∃ i : Fin m, (j : ℕ) = a + i ∧ P' τ j = (a + (P τ i).1, (P τ i).2)) ∨
      P' τ j = (((j : ℕ) : ℝ), 0) ∧
        ∀ x, |((n : ℝ) + 1) / 2 * (κ x + 1) - ((j : ℕ) + 1)| ≤ 5 / 12 → 1 ≤ |x|)
    {π : Equiv.Perm (Fin n)} (h1 : P' 1 = rowPlaces π) :
    ∃ φ' : standardSurface n ≃ₜ standardSurface n, SlidesAlong P' φ' ∧
      (∀ (x : standardSurface m) (y : standardSurface n),
        (y : Space) = !₂[κ ((x : Space) 0), (x : Space) 1, (x : Space) 2] →
          (φ' y : Space) = !₂[κ ((φ x : Space) 0), (φ x : Space) 1, (φ x : Space) 2]) ∧
      ∀ y : standardSurface n, 1 ≤ |κ.symm ((y : Space) 0)| → φ' y = y := by
  obtain ⟨Φ, hΦ, hΦ0, hφ⟩ := h
  let L := κ.prodCongr (Homeomorph.refl ℝ)
  have hΨ := fun τ => (hΦ τ).conj (hP τ) κ a hlin hout (hP' τ)
  have hΨ1 := hΨ 1
  rw [h1] at hΨ1
  obtain ⟨φ', hr, hφ'⟩ := exists_surfaceHomeomorph ⟨fun p => L (Φ (1, L.symm p)), by fun_prop⟩ hΨ1
  refine ⟨φ', ⟨⟨fun z => L (Φ (z.1, L.symm z.2)), by fun_prop⟩, hΨ, fun p => ?_, hφ'⟩,
    fun x y e => ?_, fun y hy => ?_⟩
  · show L (Φ (0, L.symm p)) = p
    rw [hΦ0, L.apply_symm_apply]
  · rw [hφ' y, e, hφ x]
    show !₂[(L (Φ (1, κ.symm (κ ((x : Space) 0)), (x : Space) 1))).1,
      (L (Φ (1, κ.symm (κ ((x : Space) 0)), (x : Space) 1))).2, (x : Space) 2] = _
    rw [κ.symm_apply_apply]
    rfl
  · refine Subtype.ext ((hφ' y).trans (onSurface_eq_self ?_))
    show L (Φ (1, L.symm ((y : Space) 0, (y : Space) 1))) = _
    rw [show Φ (1, L.symm ((y : Space) 0, (y : Space) 1)) = _ from
      (hΦ 1).2.1 _ (hy.trans (le_max_left _ _)), L.apply_symm_apply]

/-- The first coordinate of the left summand, as a homeomorphism of the line. -/
theorem exists_homeomorph_leftCoord (g h : ℕ) : ∃ κ : ℝ ≃ₜ ℝ, ∀ x, κ x = leftCoord g h x := by
  refine ⟨((strictMono_leftCoord g h).orderIsoOfSurjective _ fun y => ?_).toHomeomorph,
    fun _ => rfl⟩
  let Y : ℝ := ((g : ℝ) + h + 1) / 2 * (y + 1)
  let X : ℝ := max Y ((g : ℝ) + 11 / 24 + 13 * (Y - g - 11 / 24))
  refine ⟨2 / ((g : ℝ) + 1) * X - 1, ?_⟩
  have hX : leftStretch g X = Y := by
    rcases le_total Y ((g : ℝ) + 11 / 24) with hY | hY
    · rw [show X = Y from max_eq_left (by linarith), leftStretch_of_le hY]
    · rw [show X = _ from max_eq_right (by linarith), leftStretch, min_eq_right] <;> linarith
  have e : ((g : ℝ) + 1) / 2 * (2 / ((g : ℝ) + 1) * X - 1 + 1) = X := by
    field_simp
    ring
  rw [leftCoord, e, hX]
  simp only [Y]
  field_simp
  ring

/-- The first coordinate of the right summand, as a homeomorphism of the line. -/
theorem exists_homeomorph_rightCoord (g h : ℕ) : ∃ κ : ℝ ≃ₜ ℝ, ∀ x, κ x = rightCoord g h x := by
  refine ⟨((strictMono_rightCoord g h).orderIsoOfSurjective _ fun y => ?_).toHomeomorph,
    fun _ => rfl⟩
  let Y : ℝ := ((g : ℝ) + h + 1) / 2 * (y + 1) - g
  let X : ℝ := min Y (13 * (Y - 1 / 2))
  refine ⟨2 / ((h : ℝ) + 1) * X - 1, ?_⟩
  have hX : rightStretch g X = g + Y := by
    rcases le_total (13 / 24) Y with hY | hY
    · rw [show X = Y from min_eq_left (by linarith), rightStretch_of_ge g hY]
    · rw [show X = _ from min_eq_right (by linarith), rightStretch, max_eq_right] <;> linarith
  have e : ((h : ℝ) + 1) / 2 * (2 / ((h : ℝ) + 1) * X - 1 + 1) = X := by
    field_simp
    ring
  rw [rightCoord, e, hX]
  simp only [Y]
  field_simp
  ring

/-- The order of the handles of a sum, when those of each summand are in another order. -/
def sumOrder {g k : ℕ} (π : Equiv.Perm (Fin g)) (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (g + k)) :=
  finSumFinEquiv.permCongr (π.sumCongr ρ)

theorem rowPlaces_sumOrder {g k : ℕ} (π : Equiv.Perm (Fin g)) (ρ : Equiv.Perm (Fin k)) :
    rowPlaces (sumOrder π ρ) = Fin.addCases (rowPlaces π) fun j =>
      ((g : ℝ) + (rowPlaces ρ j).1, (rowPlaces ρ j).2) := by
  refine funext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [rowPlaces, sumOrder, Equiv.permCongr_apply]
  · simp [rowPlaces, sumOrder, Equiv.permCongr_apply]

/-- **A slide of the left summand** of `F_(g + k)`. -/
theorem SlidesAlong.exists_sumLeft {g : ℕ} (k : ℕ) {P : I → Fin g → ℝ × ℝ}
    {φ : standardSurface g ≃ₜ standardSurface g} (h : SlidesAlong P φ)
    (hP : ∀ τ i, (P τ i).1 ∈ Icc 0 ((g : ℝ) - 1)) {π : Equiv.Perm (Fin g)}
    (h1 : P 1 = rowPlaces π) :
    ∃ φ' : standardSurface (g + k) ≃ₜ standardSurface (g + k),
      SlidesAlong (fun τ => Fin.addCases (P τ) fun j => ((g : ℝ) + (j : ℕ), 0)) φ' ∧
      (∀ x, φ' (sumLeft g k x) = sumLeft g k (φ x)) ∧
      ∀ x, φ' (sumRight g k x) = sumRight g k x := by
  obtain ⟨κ, hκ⟩ := exists_homeomorph_leftCoord g k
  have hmono := strictMono_leftCoord g k
  have hst : ∀ x, (((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) =
      leftStretch g (((g : ℝ) + 1) / 2 * (x + 1)) := fun x => by
    rw [hκ, leftCoord]
    push_cast
    field_simp
    ring
  have hlin : ∀ x, ((g : ℝ) + 1) / 2 * (x + 1) ∈ Icc (7 / 12) ((g : ℝ) + 5 / 12) →
      (((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) =
        (0 : ℕ) + ((g : ℝ) + 1) / 2 * (x + 1) := fun x hx => by
    rw [hst, leftStretch_of_le (hx.2.trans (by linarith)), Nat.cast_zero, zero_add]
  have hout : ∀ x, 1 ≤ |κ x| → 1 ≤ |x| := fun x hx => by
    by_contra hc
    have hc := abs_lt.1 (not_le.1 hc)
    rw [hκ, le_abs'] at hx
    have h1 := hmono hc.1
    have h2 := hmono hc.2
    have h3 := (abs_le.1 (abs_leftCoord_le (g := g) (h := k) (abs_one (α := ℝ)).le)).2
    rw [leftCoord_neg_one] at h1
    rcases hx with hx | hx <;> linarith
  have hP' : ∀ τ, ∀ j : Fin (g + k), (∃ i : Fin g, (j : ℕ) = 0 + i ∧
      (Fin.addCases (P τ) (fun j => ((g : ℝ) + (j : ℕ), 0)) j : ℝ × ℝ) =
        ((0 : ℕ) + (P τ i).1, (P τ i).2)) ∨
      (Fin.addCases (P τ) (fun j => ((g : ℝ) + (j : ℕ), 0)) j : ℝ × ℝ) = (((j : ℕ) : ℝ), 0) ∧
        ∀ x, |(((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) - ((j : ℕ) + 1)| ≤ 5 / 12 → 1 ≤ |x| :=
    fun τ j => by
      refine Fin.addCases (fun i => Or.inl ⟨i, by simp, by simp⟩)
        (fun i => Or.inr ⟨by simp, fun x hx => le_trans ?_ (le_abs_self x)⟩) j
      have h1 := (abs_le.1 hx).1
      rw [Fin.val_natAdd] at h1
      have h2 : leftStretch g ((g : ℝ) + 1) < leftStretch g (((g : ℝ) + 1) / 2 * (x + 1)) := by
        rw [← hst, leftStretch_end]
        push_cast at h1 ⊢
        linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
      have h3 := (strictMono_leftStretch g).lt_iff_lt.1 h2
      by_contra hc
      nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨φ', h', hl, hr⟩ := h.exists_conj hP κ 0 hlin hout hP' (π := sumOrder π (Equiv.refl _)) (by
      rw [rowPlaces_sumOrder, h1]
      rfl)
  refine ⟨φ', h', fun x => Subtype.ext ((hl x _ ?_).trans ?_), fun x => hr _ ?_⟩
  · rw [hκ]
    rfl
  · rw [hκ]
    rfl
  · refine le_trans ?_ (le_abs_self _)
    rw [← hmono.le_iff_le, ← hκ (κ.symm _), κ.apply_symm_apply, leftCoord_one_eq]
    exact (strictMono_rightCoord g k).monotone (abs_le.1 x.2.1).1

/-- **A slide of the right summand** of `F_(g + k)`. -/
theorem SlidesAlong.exists_sumRight (g : ℕ) {k : ℕ} {P : I → Fin k → ℝ × ℝ}
    {φ : standardSurface k ≃ₜ standardSurface k} (h : SlidesAlong P φ)
    (hP : ∀ τ i, (P τ i).1 ∈ Icc 0 ((k : ℝ) - 1)) {π : Equiv.Perm (Fin k)}
    (h1 : P 1 = rowPlaces π) :
    ∃ φ' : standardSurface (g + k) ≃ₜ standardSurface (g + k),
      SlidesAlong (fun τ => Fin.addCases (fun i => (((i : ℕ) : ℝ), 0))
        fun j => ((g : ℝ) + (P τ j).1, (P τ j).2)) φ' ∧
      (∀ x, φ' (sumLeft g k x) = sumLeft g k x) ∧
      ∀ x, φ' (sumRight g k x) = sumRight g k (φ x) := by
  obtain ⟨κ, hκ⟩ := exists_homeomorph_rightCoord g k
  have hmono := strictMono_rightCoord g k
  have hst : ∀ x, (((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) =
      rightStretch g (((k : ℝ) + 1) / 2 * (x + 1)) := fun x => by
    rw [hκ, rightCoord]
    push_cast
    field_simp
    ring
  have hlin : ∀ x, ((k : ℝ) + 1) / 2 * (x + 1) ∈ Icc (7 / 12) ((k : ℝ) + 5 / 12) →
      (((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) = g + ((k : ℝ) + 1) / 2 * (x + 1) := fun x hx => by
    rw [hst, rightStretch_of_ge g (le_trans (by norm_num) hx.1)]
  have hout : ∀ x, 1 ≤ |κ x| → 1 ≤ |x| := fun x hx => by
    by_contra hc
    have hc := abs_lt.1 (not_le.1 hc)
    rw [hκ, le_abs'] at hx
    have h1 := hmono hc.1
    have h2 := hmono hc.2
    have h3 := (abs_le.1 (abs_rightCoord_le (g := g) (h := k) (abs_neg (1 : ℝ) ▸ abs_one.le))).1
    rw [rightCoord_one] at h2
    rcases hx with hx | hx <;> linarith
  have hP' : ∀ τ, ∀ j : Fin (g + k), (∃ i : Fin k, (j : ℕ) = g + i ∧
      (Fin.addCases (fun i => (((i : ℕ) : ℝ), 0)) (fun j => ((g : ℝ) + (P τ j).1, (P τ j).2)) j :
        ℝ × ℝ) = (g + (P τ i).1, (P τ i).2)) ∨
      (Fin.addCases (fun i => (((i : ℕ) : ℝ), 0)) (fun j => ((g : ℝ) + (P τ j).1, (P τ j).2)) j :
        ℝ × ℝ) = (((j : ℕ) : ℝ), 0) ∧
        ∀ x, |(((g + k : ℕ) : ℝ) + 1) / 2 * (κ x + 1) - ((j : ℕ) + 1)| ≤ 5 / 12 → 1 ≤ |x| :=
    fun τ j => by
      refine Fin.addCases (fun i => Or.inr ⟨by simp, fun x hx => le_trans ?_ (neg_le_abs x)⟩)
        (fun i => Or.inl ⟨i, by simp, by simp⟩) j
      have h1 := (abs_le.1 hx).2
      rw [Fin.val_castAdd] at h1
      have h2 : rightStretch g (((k : ℝ) + 1) / 2 * (x + 1)) < rightStretch g 0 := by
        rw [← hst, rightStretch_zero]
        have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
        linarith
      have h3 := (strictMono_rightStretch g).lt_iff_lt.1 h2
      by_contra hc
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨φ', h', hr, hl⟩ := h.exists_conj hP κ g hlin hout hP' (π := sumOrder (Equiv.refl _) π) (by
      rw [rowPlaces_sumOrder, h1]
      rfl)
  refine ⟨φ', h', fun x => hl _ ?_, fun x => Subtype.ext ((hr x _ ?_).trans ?_)⟩
  · refine le_trans ?_ (neg_le_abs _)
    rw [le_neg, ← hmono.le_iff_le, ← hκ (κ.symm _), κ.apply_symm_apply, ← leftCoord_one_eq]
    exact (strictMono_leftCoord g k).monotone (abs_le.1 x.2.1).2
  · rw [hκ]
    rfl
  · rw [hκ]
    rfl

/-- **Mapping cylinders side by side** are the mapping cylinder of the homeomorphism of the sum. -/
theorem isTensor_mappingCylinder {g k : ℕ} {φ : standardSurface g ≃ₜ standardSurface g}
    {ψ : standardSurface k ≃ₜ standardSurface k}
    {χ : standardSurface (g + k) ≃ₜ standardSurface (g + k)} (hφ : FixesRim φ) (hψ : FixesRim ψ)
    (hχ : FixesRim χ) (hl : ∀ x, χ (sumLeft g k x) = sumLeft g k (φ x))
    (hr : ∀ x, χ (sumRight g k x) = sumRight g k (ψ x)) :
    Cobordism.IsTensor (Cobordism.mappingCylinder φ hφ) (Cobordism.mappingCylinder ψ hψ)
      (Cobordism.mappingCylinder χ hχ) := by
  obtain ⟨i, j, hi, hj, hij, hs, ht, ht', hb, hb', hs1, hs2⟩ := Cobordism.isTensor_identity g k
  have es : ∀ {n} {θ : standardSurface n ≃ₜ standardSurface n} (hθ : FixesRim θ) p,
      (Cobordism.mappingCylinder θ hθ).side p = (Cobordism.identity n).side p := fun hθ =>
    (Cobordism.identity _).reparametrise_side _ hθ
  have et : ∀ {n} {θ : standardSurface n ≃ₜ standardSurface n} (hθ : FixesRim θ) p,
      (Cobordism.mappingCylinder θ hθ).top p = (Cobordism.identity n).top (θ p) := fun hθ =>
    (Cobordism.identity _).reparametrise_top _ hθ
  have eb : ∀ {n} {θ : standardSurface n ≃ₜ standardSurface n} (hθ : FixesRim θ) p,
      (Cobordism.mappingCylinder θ hθ).bottom p = (Cobordism.identity n).bottom p := fun hθ =>
    (Cobordism.identity _).reparametrise_bottom _ hθ
  refine ⟨i, j, hi, hj, hij, fun a b => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun p q h0 h1 h2 => ?_, fun p q h0 h1 h2 => ?_⟩
  · simp only [es]
    exact hs a b
  · rw [et, et, hl]
    exact ht _
  · rw [et, et, hr]
    exact ht' _
  · rw [eb, eb]
    exact hb x
  · rw [eb, eb]
    exact hb' x
  · rw [es, es]
    exact hs1 p q h0 h1 h2
  · rw [es, es]
    exact hs2 p q h0 h1 h2

end FurtherTheory

end
