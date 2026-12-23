/-
Where the handlebodies of a triple meet in the glued four-manifold.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Gluing

/-!
# Where the handlebodies meet

The products of the interval and three open handlebodies are glued along their ends, which lie over
a large triangle.  The parts of the handlebodies at the times up to zero meet in the surface only,
over the vertices of the middle triangle.

## Main results

* `FloerAnalysis.TripleManifold.IsGluing.eq_of_fst_snd`: the first and the second handlebody.
* `FloerAnalysis.TripleManifold.IsGluing.eq_of_fst_trd`: the first and the third one.
* `FloerAnalysis.TripleManifold.IsGluing.snd_ne_trd`: the second and the third one.
-/

open Set

noncomputable section

namespace FloerAnalysis.TripleManifold

section Plane

variable {S : Type} {r : unitInterval} {p p' : S} {t t' : ℝ}

/-- The hyperbolic tangent of a time up to zero lies between minus one and zero. -/
private theorem tanh_mem_Ioc (ht : t ≤ 0) : Real.tanh t ∈ Ioc (-1) 0 :=
  ⟨(tanh_mem_Ioo t).1, Real.tanh_eq_sinh_div_cosh t ▸
    div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 ht) (Real.cosh_pos t).le⟩

/-- At the times up to zero the first two ends meet over one vertex of the triangle. -/
theorem eq_of_toPlane_fst_snd (ht : t ≤ 0) (ht' : t' ≤ 0)
    (h : toPlane 0 (r, p, t) = toPlane 1 (1, p', t')) : r = 0 ∧ p = p' ∧ t = 0 ∧ t' = 0 := by
  obtain ⟨h1, h2⟩ := tanh_mem_Ioc ht
  obtain ⟨-, h3⟩ := tanh_mem_Ioc ht'
  have h4 : 1 - (1 + Real.tanh t) * r = 1 - (1 + Real.tanh t') * (1 - 1) :=
    congrArg (fun q : ℂ × S => q.1.re) h
  have h5 : 1 - (1 + Real.tanh t) * (1 - r) = Real.tanh t' := congrArg (fun q : ℂ × S => q.1.im) h
  have h6 : (r : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (1 + Real.tanh t) * r = 0)).resolve_left
    fun h7 => by linarith
  rw [h6] at h5
  have h7 : Real.tanh t = 0 := by linarith
  have h8 : Real.tanh t' = 0 := by linarith
  exact ⟨Subtype.ext h6, congrArg Prod.snd h, Real.tanh_injective (h7.trans Real.tanh_zero.symm),
    Real.tanh_injective (h8.trans Real.tanh_zero.symm)⟩

/-- At the times up to zero the first and the third end meet over one vertex of the triangle. -/
theorem eq_of_toPlane_fst_trd (ht : t ≤ 0) (ht' : t' ≤ 0)
    (h : toPlane 0 (r, p, t) = toPlane 2 (0, p', t')) : r = 1 ∧ p = p' ∧ t = 0 ∧ t' = 0 := by
  obtain ⟨h1, h2⟩ := tanh_mem_Ioc ht
  obtain ⟨-, h3⟩ := tanh_mem_Ioc ht'
  have h4 : 1 - (1 + Real.tanh t) * (1 - r) = 1 - (1 + Real.tanh t') * 0 :=
    congrArg (fun q : ℂ × S => q.1.im) h
  have h5 : 1 - (1 + Real.tanh t) * r = Real.tanh t' := congrArg (fun q : ℂ × S => q.1.re) h
  have h6 : 1 - (r : ℝ) = 0 :=
    (mul_eq_zero.1 (by linarith : (1 + Real.tanh t) * (1 - r) = 0)).resolve_left
      fun h7 => by linarith
  rw [← sub_eq_zero.1 h6] at h5
  have h7 : Real.tanh t = 0 := by linarith
  have h8 : Real.tanh t' = 0 := by linarith
  exact ⟨Subtype.ext (sub_eq_zero.1 h6).symm, congrArg Prod.snd h,
    Real.tanh_injective (h7.trans Real.tanh_zero.symm),
    Real.tanh_injective (h8.trans Real.tanh_zero.symm)⟩

/-- The last points of the second end and the first ones of the third end do not meet. -/
theorem toPlane_snd_ne_trd : toPlane 1 (1, p, t) ≠ toPlane 2 (0, p', t') := fun h => by
  have h4 : 1 - (1 + Real.tanh t) * (1 - 1) = Real.tanh t' := congrArg (fun q : ℂ × S => q.1.re) h
  linarith [Real.tanh_lt_one t']

end Plane

section Meet

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {X : Type} [TopologicalSpace X]
  {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

omit [∀ i, TopologicalSpace (V i)] in
/-- A point of the end at a time up to zero. -/
private theorem le_of_mem_compl {i : Fin 3} {q : S × ℝ} (hq : k i q ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ) :
    q.2 ≤ 0 :=
  not_lt.1 fun hq' => hq ⟨q, ⟨trivial, hq'⟩, rfl⟩

/-- At the times up to zero the first two handlebodies meet in the surface, at the time zero. -/
theorem IsGluing.eq_of_fst_snd (h : IsGluing k j f) {r : unitInterval} {y : V 0} {y' : V 1}
    (hy : y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (hy' : y' ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ)
    (he : j 0 (r, y) = j 1 (1, y')) : r = 0 ∧ ∃ p, k 0 (p, 0) = y ∧ k 1 (p, 0) = y' := by
  obtain ⟨⟨_, p, t⟩, ⟨_, p', t'⟩, h1, h2, h3⟩ := h.exists_toPlane_eq 0 1 _ _ he (by decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  obtain ⟨h4, rfl, rfl, rfl⟩ := eq_of_toPlane_fst_snd (le_of_mem_compl hy) (le_of_mem_compl hy') h3
  exact ⟨h4, p, rfl, rfl⟩

/-- At the times up to zero the first and the third handlebody meet in the surface, at the time
one. -/
theorem IsGluing.eq_of_fst_trd (h : IsGluing k j f) {r : unitInterval} {y : V 0} {y' : V 2}
    (hy : y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (hy' : y' ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ)
    (he : j 0 (r, y) = j 2 (0, y')) : r = 1 ∧ ∃ p, k 0 (p, 0) = y ∧ k 2 (p, 0) = y' := by
  obtain ⟨⟨_, p, t⟩, ⟨_, p', t'⟩, h1, h2, h3⟩ := h.exists_toPlane_eq 0 2 _ _ he (by decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  obtain ⟨h4, rfl, rfl, rfl⟩ := eq_of_toPlane_fst_trd (le_of_mem_compl hy) (le_of_mem_compl hy') h3
  exact ⟨h4, p, rfl, rfl⟩

/-- The second handlebody at the time one and the third one at the time zero do not meet. -/
theorem IsGluing.snd_ne_trd (h : IsGluing k j f) (y : V 1) (y' : V 2) :
    j 1 (1, y) ≠ j 2 (0, y') := fun he => by
  obtain ⟨⟨_, p, t⟩, ⟨_, p', t'⟩, h1, h2, h3⟩ := h.exists_toPlane_eq 1 2 _ _ he (by decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact toPlane_snd_ne_trd h3

end Meet

end FloerAnalysis.TripleManifold
