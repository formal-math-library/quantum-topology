import Canon.Published3.Cluster.Scattering

/-!
# General points and generic paths

The official general points and generic paths, in the form in which the proofs use them.

## Main statements

* `Published3.Cluster.isGeneral_iff`, `isGeneral_iff_of_eq_zero`: general points.
* `Published3.Cluster.isGenericPath_iff`: generic paths.
-/

namespace Published3.Cluster

open _root_.Cluster

variable {ι : Type*} [Fintype ι]

/-- Non-zero integer covectors with the same hyperplane are proportional. -/
theorem exists_zsmul_eq_zsmul {c c' : ι → ℤ} (hc : c ≠ 0)
    (h : {y : ι → ℝ | intPairing c y = 0} = {y : ι → ℝ | intPairing c' y = 0}) :
    ∃ a b : ℤ, a ≠ 0 ∧ a • c' = b • c := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  refine ⟨c i, c' i, hi, funext fun j => ?_⟩
  have hval : ∀ d : ι → ℤ, intPairing d (fun l => ((Pi.single j (c i) - Pi.single i (c j) : ι → ℤ) l
      : ℝ)) = ((d j * c i - d i * c j : ℤ) : ℝ) := fun d => by
    rw [intPairing_intCast, dotProduct_sub, dotProduct_single, dotProduct_single]
  have h1 := (Set.ext_iff.1 h _).1 (show intPairing c _ = 0 by
    rw [hval c, sub_eq_zero.2 (mul_comm _ _), Int.cast_zero])
  have h2 : c' j * c i - c' i * c j = 0 := by exact_mod_cast (hval c').symm.trans h1
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- A point on the hyperplane of a covector `n ≠ 0` is general exactly when it is generic on `n`. -/
theorem isGeneral_iff_of_eq_zero {n : ι → ℤ} (hn : n ≠ 0) {x : ι → ℝ} (hx : intPairing n x = 0) :
    IsGeneral x ↔ IsGenericOn n x := by
  constructor
  · refine fun h => ⟨hx, fun c hc => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨1, 0, one_ne_zero, by simp⟩
    · exact exists_zsmul_eq_zsmul hn (h n c hn hc0 hx hc)
  · intro h c c' hc hc' h1 h2
    have key : ∀ {d : ι → ℤ}, d ≠ 0 → intPairing d x = 0 → ∀ y : ι → ℝ,
        intPairing d y = 0 ↔ intPairing n y = 0 := by
      intro d hd hdx y
      obtain ⟨a, b, ha, hab⟩ := h.2 d hdx
      have hb : b ≠ 0 := fun hb => hd <| by
        rw [hb, zero_smul] at hab
        exact (smul_eq_zero.1 hab).resolve_left ha
      have h3 := congrArg (fun e => intPairing e y) hab
      simp only [intPairing_zsmul_left] at h3
      constructor
      · intro h4
        rw [h4, mul_zero] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left (by exact_mod_cast hb)
      · intro h4
        rw [h4, mul_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast ha)
    exact Set.ext fun y => (key hc h1 y).trans (key hc' h2 y).symm

/-- The general points are those that are generic on some covector. -/
theorem isGeneral_iff {x : ι → ℝ} : IsGeneral x ↔ ∃ n : ι → ℤ, IsGenericOn n x := by
  constructor
  · intro h
    by_cases h0 : ∃ n : ι → ℤ, n ≠ 0 ∧ intPairing n x = 0
    · obtain ⟨n, hn, hx⟩ := h0
      exact ⟨n, (isGeneral_iff_of_eq_zero hn hx).1 h⟩
    · push Not at h0
      exact ⟨0, isGenericOn_zero h0⟩
  · rintro ⟨n, hn⟩
    rcases eq_or_ne n 0 with rfl | h0
    · exact fun c _ hc _ h1 => absurd (hn.eq_zero h1) hc
    · exact (isGeneral_iff_of_eq_zero h0 hn.1).2 hn

/-- The generic paths are those of the proofs. -/
theorem isGenericPath_iff {γ : ℝ → ι → ℝ} :
    IsGenericPath γ ↔ _root_.Cluster.IsGenericPath γ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun t ht => (h2 t ht).1, isGenericOn_zero fun c hc => (h3 c hc).1,
      isGenericOn_zero fun c hc => (h3 c hc).2.1, fun t ht c hc h =>
        ⟨(isGeneral_iff_of_eq_zero hc h).1 (h2 t ht).2, (h3 c hc).2.2 t ht h⟩⟩
  · intro h
    exact ⟨h.1, fun t ht => ⟨h.2.1 t ht, isGeneral_iff.2 (h.exists_isGenericOn ht)⟩, fun c hc =>
      ⟨fun h0 => hc (h.2.2.1.eq_zero h0), fun h0 => hc (h.2.2.2.1.eq_zero h0), fun t ht h0 =>
        (h.2.2.2.2 t ht c hc h0).2⟩⟩

end Published3.Cluster
