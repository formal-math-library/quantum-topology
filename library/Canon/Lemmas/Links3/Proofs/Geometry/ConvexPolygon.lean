import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.ConvexPosition
import Canon.Lemmas.Links3.Convex.PolygonArea
import Canon.Lemmas.Links3.Proofs.Geometry.SimplePolygon
import Canon.Published3.PointConfiguration.ConvexPolygon

/-!
# Polygons in convex position

The proofs number the corners of a convex polygon in the plane counterclockwise by the natural
numbers, with a period.  They are the convex polygons with this direction.

## Main result

* `Published3.Links.ConvexPolygon.isConvexPosition_iff`
-/

open LowDimensionalTopology.Tower.Plane Jordan

namespace Published3.Links.ConvexPolygon

variable {m : ℕ} {p : ℕ → ℂ}

/-- The side of a line on which a point lies is the orientation of a triangle. -/
theorem area_eq_chordSide (a b c : ℂ) : PolygonArea.area (Complex.equivRealProdCLM a)
    (Complex.equivRealProdCLM b) (Complex.equivRealProdCLM c) = chordSide a b c := by
  simp [PolygonArea.area, chordSide]
  ring

/-- The side of a line on which a point lies is given by an affine function. -/
theorem exists_affineMap_chordSide (a b : ℂ) : ∃ f : ℂ →ᵃ[ℝ] ℝ, ∀ c, f c = chordSide a b c := by
  obtain ⟨f, hf⟩ := PolygonArea.exists_affineMap_area (Complex.equivRealProdCLM a)
    (Complex.equivRealProdCLM b)
  exact ⟨f.comp Complex.equivRealProdLm.toLinearMap.toAffineMap, fun c =>
    (hf _).trans (area_eq_chordSide a b c)⟩

/-- A set with three points that are not on one line spans the plane. -/
theorem finrank_vectorSpan {a b c : ℂ} {S : Set ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : 0 < chordSide a b c) : Module.finrank ℝ (vectorSpan ℝ S) = 2 := by
  refine le_antisymm ((Submodule.finrank_le _).trans_eq Complex.finrank_real_complex) ?_
  have hli : LinearIndependent ℝ ![b - a, c - a] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 := congrArg Complex.re hst
    have h2 := congrArg Complex.im hst
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.zero_re, Complex.zero_im] at h1 h2
    have h3 : s * chordSide a b c = 0 := by
      simp only [chordSide, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination (c - a).im * h1 - (c - a).re * h2
    have h4 : t * chordSide a b c = 0 := by
      simp only [chordSide, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination (b - a).re * h2 - (b - a).im * h1
    exact ⟨(mul_eq_zero_iff_right h.ne').1 h3, (mul_eq_zero_iff_right h.ne').1 h4⟩
  rw [← Fintype.card_fin 2, ← finrank_span_eq_card hli]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [vsub_mem_vectorSpan ℝ hb ha, vsub_mem_vectorSpan ℝ hc ha]

/-- **Convex polygons.** A sequence of points of the plane is in convex position for the proofs
exactly when it has period `m`, its first `m` points are the corners of a convex polygon and the
first three of them turn to the left. -/
theorem isConvexPosition_iff (hm : 3 ≤ m) : IsConvexPosition m p ↔ (∀ j, p (j + m) = p j) ∧
    IsConvexPolygon (fun i : Fin m => p i) ∧ 0 < chordSide (p 0) (p 1) (p 2) := by
  constructor
  · intro h
    have h0 := h.turn_pos 0 1 2 (by omega) (by omega) (by omega)
    refine ⟨h.periodic, ⟨finrank_vectorSpan ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨1, by omega⟩, rfl⟩
      ⟨⟨2, by omega⟩, rfl⟩ h0, fun i => ?_⟩, h0⟩
    obtain ⟨f, hf⟩ := exists_affineMap_chordSide (p i) (p (i + 1))
    refine ⟨f, (hf _).trans (chordSide_left _ _), ?_, fun j hj hj' => ?_⟩
    · rw [SimplePolygon.apply_finRotate h.periodic, hf, chordSide_right]
    · rw [hf]
      have hi := i.2
      have hi' : (finRotate m i : ℕ) = (if (i : ℕ) + 1 = m then 0 else (i : ℕ) + 1 : ℕ) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [coe_finRotate]
        simp [Fin.ext_iff]
      rw [Ne, Fin.ext_iff] at hj hj'
      rcases lt_or_ge (i : ℕ) j with hij | hij
      · exact h.turn_pos _ _ _ (by omega) (by split_ifs at hi' <;> omega) (by omega)
      · rw [← h.periodic j]
        exact h.turn_pos _ _ _ (by omega) (by split_ifs at hi' <;> omega) (by omega)
  · rintro ⟨hp, h, h0⟩
    have h1 := PolygonArea.orientation hm (q := fun i : Fin m => Complex.equivRealProdCLM (p i))
      fun i => by
        obtain ⟨f, h1, h2, h3⟩ := h.exists_side i
        exact ⟨f.comp Complex.equivRealProdLm.symm.toLinearMap.toAffineMap, h1, h2, h3⟩
    simp only [area_eq_chordSide] at h1
    have h2 := h1.resolve_right fun h2 => h0.not_gt
      (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp))
    have h3 {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < m) :
        0 < chordSide (p i) (p j) (p k) :=
      h2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ hij hjk
    have hmod (a : ℕ) : p (a % m) = p a := Function.Periodic.map_mod_nat hp a
    refine ⟨hp, fun a b c hab hbc hca => ?_⟩
    have ha := Nat.mod_lt a (show 0 < m by omega)
    rw [← hmod a, ← hmod b, ← hmod c, mod_eq_ite hab.le (hbc.trans hca),
      mod_eq_ite (hab.trans hbc).le hca]
    split_ifs
    · exact h3 (by omega) (by omega) (by omega)
    · rw [← chordSide_rotate, ← chordSide_rotate]
      exact h3 (by omega) (by omega) (by omega)
    · omega
    · rw [← chordSide_rotate]
      exact h3 (by omega) (by omega) (by omega)

end Published3.Links.ConvexPolygon
