import Canon.Published3.CombinatorialMap.NormalMulticurve
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Abel

/-!
# Normal multicurves and their corner coordinates

Every solution of the matching equations is the vector of corner coordinates of a normal
multicurve: the arcs prescribed at the corners fit together to closed curves, and each of these can
be oriented.
-/

namespace Published3.CombinatorialMap

namespace NormalMulticurve

/-- A fixed-point free involution exchanges two halves of the set. -/
theorem exists_half {Q : Type*} {f : Q → Q} (hf : Function.Involutive f) (hne : ∀ q, f q ≠ q) :
    ∃ c : Q → Bool, ∀ q, c (f q) = !c q := by
  classical
  let s : Setoid Q :=
    ⟨fun x y => y = x ∨ y = f x, fun x => Or.inl rfl, by
      rintro x y (rfl | rfl)
      exacts [Or.inl rfl, Or.inr (hf x).symm], by
      rintro x y z (rfl | rfl) (rfl | rfl)
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hf x)]⟩
  refine ⟨fun q => decide ((Quotient.mk s q).out = q), fun q => ?_⟩
  have h : Quotient.mk s (f q) = Quotient.mk s q := Quotient.sound (Or.inr (hf q).symm)
  simp only [h]
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk s q)).symm with h1 | h1 <;>
    simp [h1, hne q, (hne q).symm]

/-- Two fixed-point free involutions exchange the same two halves of a set, for a suitable choice
of the halves. -/
theorem exists_half_of_two {P : Type*} {σ τ : Equiv.Perm P} (hσ : Function.Involutive σ)
    (hτ : Function.Involutive τ) (hσ' : ∀ x, σ x ≠ x) (hτ' : ∀ x, τ x ≠ x) :
    ∃ c : P → Bool, ∀ x, c (σ x) = !c x ∧ c (τ x) = !c x := by
  have hs : σ⁻¹ = σ := Equiv.ext fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hσ]
  have ht : τ⁻¹ = τ := Equiv.ext fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hτ]
  have hinv : (σ * τ)⁻¹ = τ * σ := by rw [mul_inv_rev, hs, ht]
  have hσc (m : ℤ) (x : P) : σ (((σ * τ) ^ m) x) = ((σ * τ) ^ (-m)) (σ x) := by
    have h : σ * (σ * τ) ^ m * σ⁻¹ = (σ * τ) ^ (-m) := by
      rw [← conj_zpow, zpow_neg, ← inv_zpow, hinv]
      congr 1
      nth_rw 1 [← hs]
      rw [inv_mul_cancel_left, hs]
    rw [← h]
    simp
  have hτc (m : ℤ) (x : P) : τ (((σ * τ) ^ m) x) = ((σ * τ) ^ (-m)) (τ x) := by
    have h : τ * (σ * τ) ^ m * τ⁻¹ = (σ * τ) ^ (-m) := by
      rw [← conj_zpow, zpow_neg, ← inv_zpow, hinv]
      congr 1
      rw [← mul_assoc, mul_inv_cancel_right]
    rw [← h]
    simp
  have hne (x : P) : ¬(σ * τ).SameCycle x (σ x) := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · refine hσ' (((σ * τ) ^ m) x) ?_
      rw [hσc, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hτ' (((σ * τ) ^ m) x) ?_
      have h1 : τ (((σ * τ) ^ (2 * m)) x) = x := by
        apply σ.injective
        rw [← hk, add_comm, zpow_add, zpow_one]
        rfl
      rw [hτc]
      have h2 := hτc (2 * m) x
      rw [h1] at h2
      conv_rhs => rw [h2, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
  let s := Equiv.Perm.SameCycle.setoid (σ * τ)
  have hmap : ∀ x y, (σ * τ).SameCycle x y → (σ * τ).SameCycle (σ x) (σ y) := by
    rintro x _ ⟨k, rfl⟩
    exact ⟨-k, (hσc k x).symm⟩
  obtain ⟨c, hc⟩ := exists_half (Q := Quotient s) (f := Quotient.map σ hmap)
    (fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact congrArg _ (hσ x))
    (fun q => by
      induction q using Quotient.inductionOn with
      | h x => exact fun h => hne x (Quotient.exact h).symm)
  refine ⟨fun x => c (Quotient.mk s x), fun x => ⟨hc (Quotient.mk s x), ?_⟩⟩
  have h : Quotient.mk s (τ x) = Quotient.mk s (σ x) :=
    Quotient.sound ⟨1, by rw [zpow_one, Equiv.Perm.mul_apply, hτ]⟩
  exact (congrArg c h).trans (hc (Quotient.mk s x))

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- The crossings of the curves with corner coordinates `w` with the sides of the triangles: the
crossing `(d, i)` is the one with the number `i`, from the start of `d`. -/
abbrev Crossing (w : D → ℕ) : Type _ :=
  {x : D × ℕ // x.2 < sideWeight M w x.1}

/-- The other end of the arc at a crossing. -/
def arcPartner (w : D → ℕ) (x : Crossing M w) : Crossing M w :=
  if h : x.1.2 < w x.1.1 then
    ⟨(M.dual.rot.symm x.1.1, sideWeight M w (M.dual.rot.symm x.1.1) - 1 - x.1.2), by
      simp only [sideWeight, Equiv.apply_symm_apply]; omega⟩
  else ⟨(M.dual.rot x.1.1, sideWeight M w x.1.1 - 1 - x.1.2), by
    have := x.2; simp only [sideWeight] at this ⊢; omega⟩

theorem arcPartner_arcPartner (w : D → ℕ) : Function.Involutive (arcPartner M w) := by
  rintro ⟨⟨d, i⟩, hi⟩
  have hi' : i < w d + w (M.dual.rot d) := hi
  by_cases h : i < w d
  · have h1 : arcPartner M w ⟨(d, i), hi⟩ = _ := dif_pos h
    rw [h1, arcPartner, dif_neg (by simp only [sideWeight, Equiv.apply_symm_apply]; omega)]
    refine Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) ?_)
    simp only [sideWeight, Equiv.apply_symm_apply]
    omega
  · have h1 : arcPartner M w ⟨(d, i), hi⟩ = _ := dif_neg h
    rw [h1, arcPartner, dif_pos (by simp only [sideWeight]; omega)]
    refine Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) ?_)
    simp only [sideWeight, Equiv.symm_apply_apply]
    omega

theorem arcPartner_ne (w : D → ℕ) (x : Crossing M w) : arcPartner M w x ≠ x := by
  obtain ⟨⟨d, i⟩, hi⟩ := x
  have hi' : i < w d + w (M.dual.rot d) := hi
  intro h
  by_cases h' : i < w d
  · have h1 : arcPartner M w ⟨(d, i), hi⟩ = _ := dif_pos h'
    rw [h1, Subtype.mk.injEq, Prod.mk.injEq] at h
    have h2 : M.dual.rot d = d := ((Equiv.symm_apply_eq _).1 h.1).symm
    have h3 := h.2
    simp only [h.1, sideWeight, h2] at h3
    omega
  · have h1 : arcPartner M w ⟨(d, i), hi⟩ = _ := dif_neg h'
    rw [h1, Subtype.mk.injEq, Prod.mk.injEq] at h
    have h3 := h.2
    simp only [sideWeight, h.1] at h3 hi'
    omega

/-- The same crossing seen from the triangle on the other side of the edge. -/
def sidePartner {w : D → ℕ} (hw : w ∈ cornerCoordinates M) (x : Crossing M w) : Crossing M w :=
  ⟨(M.flip x.1.1, sideWeight M w x.1.1 - 1 - x.1.2), by
    have h : sideWeight M w (M.flip x.1.1) = sideWeight M w x.1.1 := hw x.1.1
    have := x.2
    simp only [h]
    omega⟩

theorem sidePartner_sidePartner {w : D → ℕ} (hw : w ∈ cornerCoordinates M) :
    Function.Involutive (sidePartner M hw) := by
  rintro ⟨⟨d, i⟩, hi⟩
  have h : sideWeight M w (M.flip d) = sideWeight M w d := hw d
  have hi' : i < sideWeight M w d := hi
  refine Subtype.ext (Prod.ext (M.flip_flip d) ?_)
  show sideWeight M w (M.flip d) - 1 - (sideWeight M w d - 1 - i) = i
  omega

/-- Every solution of the matching equations is the vector of corner coordinates of an oriented
normal multicurve. -/
theorem exists_corners_eq (w : cornerCoordinates M) : ∃ γ : NormalMulticurve M, γ.corners = w := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨c, hc⟩ := exists_half_of_two (σ := (arcPartner_arcPartner M w).toPerm)
    (τ := (sidePartner_sidePartner M hw).toPerm) (arcPartner_arcPartner M w)
    (sidePartner_sidePartner M hw) (arcPartner_ne M w)
    fun x h => M.flip_ne x.1.1 (congrArg (fun y => y.1.1) h)
  have hlt (d : D) (i : Fin (w d)) : (i : ℕ) < sideWeight M w d :=
    i.2.trans_le (Nat.le_add_right _ _)
  let arcs (d : D) : List Bool := List.ofFn fun i : Fin (w d) => !c ⟨(d, i), hlt d i⟩
  have hside (d : D) : sideCrossings M arcs d =
      List.ofFn fun i : Fin (sideWeight M w d) => c ⟨(d, i), i.2⟩ := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp [sideCrossings, arcs, sideWeight]
    · have hi : i < sideWeight M w d := by simpa using h2
      have hi' : i < w d + w (M.dual.rot d) := hi
      by_cases h : i < w d
      · simp [sideCrossings, arcs, h]
      · have h3 := (hc ⟨(d, i), hi⟩).1
        have h4 : arcPartner M w ⟨(d, i), hi⟩ = _ := dif_neg h
        have h5 : w (M.dual.rot d) - 1 - (i - w d) = sideWeight M w d - 1 - i := by
          simp only [sideWeight]
          omega
        rw [Function.Involutive.coe_toPerm, h4] at h3
        simp [sideCrossings, arcs, List.getElem_append, h, h5, h3]
  refine ⟨⟨arcs, fun d => ?_⟩, Subtype.ext (funext fun d => List.length_ofFn)⟩
  rw [hside, hside]
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simpa using hw d
  · have h : sideWeight M w (M.flip d) = sideWeight M w d := hw d
    have hi : i < sideWeight M w d := by simpa [h] using h1
    have h3 := (hc ⟨(d, sideWeight M w d - 1 - i), by show _ < sideWeight M w d; omega⟩).2
    have h4 : sideWeight M w d - 1 - (sideWeight M w d - 1 - i) = i := by omega
    simp only [Function.Involutive.coe_toPerm, sidePartner, h4] at h3
    simp [h3]

end NormalMulticurve

end Published3.CombinatorialMap
