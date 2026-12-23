/-
The presentation of the skein algebra of the torus by three simple closed curves of the torus which
cross pairwise once.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Slope

/-!
# Three curves of the torus which cross pairwise once

Let the simple closed curves `K₁`, `K₂` of the torus cross once.  Up to isotopy there are two curves
which cross both of them once; their slopes are the sum and the difference of the slopes of `K₁` and
`K₂`.  Let `K₃`, `K₄` be these two curves, and let `x`, `y`, `z`, `z'` be the classes of the four
curves in the skein algebra of the torus.  If `x y = A z + A⁻¹ z'`, then `x`, `y`, `z` present the
skein algebra with the relations of Bullock and Przytycki.

## Main results

* `FurtherTheorems.TorusSkein.exists_crossOnce_not_isotopicB`: next to one curve which crosses `K₁` and
  `K₂` once there is a second one.
* `FurtherTheorems.TorusSkein.isotopicB_or_isotopicB_of_crossOnce`: there is no third one.
* `FurtherTheorems.TorusSkein.surjective_lift_and_ker_of_crossOnce`: the presentation.
-/

open scoped Manifold
open Skein Skein.Punctured Skein.TorusProductToSum

noncomputable section

namespace FurtherTheorems.TorusSkein

/-- Vectors of determinant `±1` do not vanish. -/
theorem ne_zero_of_det {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1 ∨ u.1 * v.2 - u.2 * v.1 = -1) :
    u ≠ 0 ∧ v ≠ 0 := by
  constructor <;> rintro rfl <;> simp at h

variable {K₁ K₂ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1}

/-- **The second curve crossing a pair of curves which cross once.**  If the simple closed curves
`K₁`, `K₂` of the torus cross once and `K₃` crosses each of them once, there is a curve which
crosses each of them once and is not isotopic to `K₃`. -/
theorem exists_crossOnce_not_isotopicB (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier)
    (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier) :
    ∃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1,
      Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier := by
  obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃]
  have d₁₂ := (hw 0).det_eq (hw 1) h₁₂
  have d₃₁ := (hw 2).det_eq (hw 0) h₃₁
  have d₃₂ := (hw 2).det_eq (hw 1) h₃₂
  obtain ⟨η, hη, h₃⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      (w 2).1 * (w 0 + η • w 1).2 - (w 2).2 * (w 0 + η • w 1).1 ≠ 0 := by
    have e : ∀ η : ℤ, (w 0 + η • w 1).1 * (w 0 + (-η) • w 1).2 -
        (w 0 + η • w 1).2 * (w 0 + (-η) • w 1).1 =
          -(2 * η) * ((w 0).1 * (w 1).2 - (w 0).2 * (w 1).1) := fun η => by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have key : ∀ η : ℤ, (η = 1 ∨ η = -1) → (w 2 = w 0 + η • w 1 ∨ w 2 = -(w 0 + η • w 1)) →
        (w 2).1 * (w 0 + (-η) • w 1).2 - (w 2).2 * (w 0 + (-η) • w 1).1 ≠ 0 := by
      intro η hη h h0
      have h1 : (w 0 + η • w 1).1 * (w 0 + (-η) • w 1).2 -
          (w 0 + η • w 1).2 * (w 0 + (-η) • w 1).1 = 0 := by
        rcases h with h | h <;> rw [h] at h0
        · exact h0
        · rw [Prod.fst_neg, Prod.snd_neg] at h0
          linarith
      rw [e] at h1
      rcases hη with rfl | rfl <;> rcases d₁₂ with d | d <;> rw [d] at h1 <;> norm_num at h1
    rcases eq_or_eq_of_det d₁₂ d₃₁ d₃₂ with h | h
    · exact ⟨-1, Or.inr rfl, key 1 (Or.inl rfl) (by rwa [one_smul])⟩
    · exact ⟨1, Or.inl rfl, key (-1) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])⟩
  obtain ⟨K₄, hK₄, h₄₁, h₄₂⟩ := (hw 0).exists_crossOnce (hw 1) h₁₂ hη
  exact ⟨K₄, h₄₁, h₄₂, (hw 2).not_isotopicB hK₄ h₃⟩

/-- If `K₃`, `K₄` are not isotopic and each of them crosses the curves `K₁`, `K₂` once, which cross
once, then one of the two slopes is the sum and the other one the difference of the slopes of `K₁`
and `K₂`, up to sign. -/
theorem HasSlope.eq_or_eq_of_not_isotopicB {p : Circle × Circle} {w₁ w₂ w₃ w₄ : ℤ × ℤ}
    (hw₁ : HasSlope p K₁ w₁) (hw₂ : HasSlope p K₂ w₂) (hw₃ : HasSlope p K₃ w₃)
    (hw₄ : HasSlope p K₄ w₄) (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) :
    (w₃ = w₁ + w₂ ∨ w₃ = -(w₁ + w₂)) ∧ (w₄ = w₁ - w₂ ∨ w₄ = -(w₁ - w₂)) ∨
      (w₃ = w₁ - w₂ ∨ w₃ = -(w₁ - w₂)) ∧ (w₄ = w₁ + w₂ ∨ w₄ = -(w₁ + w₂)) := by
  have d₁₂ := hw₁.det_eq hw₂ h₁₂
  have d₃₁ := hw₃.det_eq hw₁ h₃₁
  have hne : ∀ u : ℤ × ℤ, (w₃ = u ∨ w₃ = -u) → (w₄ = u ∨ w₄ = -u) → False := by
    intro u h3 h4
    refine h₃₄ (hw₃.isotopicB hw₄ (ne_zero_of_det d₃₁).1 ?_)
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] <;> simp
  rcases eq_or_eq_of_det d₁₂ d₃₁ (hw₃.det_eq hw₂ h₃₂) with h3 | h3 <;>
    rcases eq_or_eq_of_det d₁₂ (hw₄.det_eq hw₁ h₄₁) (hw₄.det_eq hw₂ h₄₂) with h4 | h4
  · exact (hne _ h3 h4).elim
  · exact Or.inl ⟨h3, h4⟩
  · exact Or.inr ⟨h3, h4⟩
  · exact (hne _ h3 h4).elim

/-- **At most two curves cross a pair of curves which cross once.**  If the simple closed curves
`K₁`, `K₂` of the torus cross once and `K₃`, `K₄` are not isotopic and cross each of them once, then
every curve which crosses each of them once is isotopic to `K₃` or to `K₄`. -/
theorem isotopicB_or_isotopicB_of_crossOnce (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier)
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1)
    (h₁ : Surface.CrossOnce K.carrier K₁.carrier) (h₂ : Surface.CrossOnce K.carrier K₂.carrier) :
    Surface.IsotopicB K.carrier K₃.carrier ∨ Surface.IsotopicB K.carrier K₄.carrier := by
  obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃, K₄, K]
  have d₁ := (hw 4).det_eq (hw 0) h₁
  have key : ∀ (i : Fin 5) (u : ℤ × ℤ), (w i = u ∨ w i = -u) → (w 4 = u ∨ w 4 = -u) →
      Surface.IsotopicB K.carrier (![K₁, K₂, K₃, K₄, K] i).carrier := by
    intro i u h3 h4
    refine (hw 4).isotopicB (hw i) (ne_zero_of_det d₁).1 ?_
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4] <;> simp
  rcases (hw 0).eq_or_eq_of_not_isotopicB (hw 1) (hw 2) (hw 3) h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ with
      ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases eq_or_eq_of_det ((hw 0).det_eq (hw 1) h₁₂) d₁ ((hw 4).det_eq (hw 1) h₂) with h | h
  · exact Or.inl (key 2 _ h3 h)
  · exact Or.inr (key 3 _ h4 h)
  · exact Or.inr (key 3 _ h4 h)
  · exact Or.inl (key 2 _ h3 h)

variable {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
  {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
  (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
  {R : Type*} [CommRing R] {A : Rˣ}

include ho in
/-- **The classes of the four curves.**  Let the simple closed curves `K₁`, `K₂` of the torus cross
once, and let `K₃`, `K₄` not be isotopic and cross each of them once.  There are vectors `u`, `v` of
determinant `±1` such that the classes of the four curves are the images of the classes of the
straight curves of slopes `u`, `v`, `u + v` and `u - v` of the once-punctured torus. -/
theorem exists_slopeClass_of_crossOnce (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) :
    ∃ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1 = 1 ∨ u.1 * v.2 - u.2 * v.1 = -1) ∧
      curveClass o R A K₁.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A)
        contMDiff_subtype_val Subtype.val_injective ho (slopeClass o' R A u) ∧
      curveClass o R A K₂.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A)
        contMDiff_subtype_val Subtype.val_injective ho (slopeClass o' R A v) ∧
      curveClass o R A K₃.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A)
        contMDiff_subtype_val Subtype.val_injective ho (slopeClass o' R A (u + v)) ∧
      curveClass o R A K₄.carrier = SkeinAlgebra.mapAlgHom (R := R) (A := A)
        contMDiff_subtype_val Subtype.val_injective ho (slopeClass o' R A (u - v)) := by
  obtain ⟨p, w, hw⟩ := exists_hasSlope ![K₁, K₂, K₃, K₄]
  have d₁₂ := (hw 0).det_eq (hw 1) h₁₂
  have n₀ := (ne_zero_of_det d₁₂).1
  have n₁ := (ne_zero_of_det d₁₂).2
  have n₂ := (ne_zero_of_det ((hw 2).det_eq (hw 0) h₃₁)).1
  have n₃ := (ne_zero_of_det ((hw 3).det_eq (hw 0) h₄₁)).1
  rcases (hw 0).eq_or_eq_of_not_isotopicB (hw 1) (hw 2) (hw 3) h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄ with
    ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨w 0, w 1, d₁₂, (hw 0).curveClass_eq n₀ (Or.inl rfl) ho R A,
      (hw 1).curveClass_eq n₁ (Or.inl rfl) ho R A, (hw 2).curveClass_eq n₂ h3 ho R A,
      (hw 3).curveClass_eq n₃ h4 ho R A⟩
  · refine ⟨w 0, -w 1, ?_, (hw 0).curveClass_eq n₀ (Or.inl rfl) ho R A,
      (hw 1).curveClass_eq n₁ (Or.inr (neg_neg _).symm) ho R A,
      (hw 2).curveClass_eq n₂ (by rwa [← sub_eq_add_neg]) ho R A,
      (hw 3).curveClass_eq n₃ (by rwa [sub_neg_eq_add]) ho R A⟩
    rw [Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, sub_neg_eq_add]
    rcases d₁₂ with d | d
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- **Three curves of the torus which cross pairwise once present its skein algebra.**  Let the
simple closed curves `K₁`, `K₂` of the torus cross once, and let `K₃`, `K₄` be two curves which are
not isotopic and each of which crosses `K₁` once and `K₂` once.  Write `x`, `y`, `z`, `z'` for the
four classes.  If `x y = A z + A⁻¹ z'`, then the homomorphism from the free algebra on three
generators which sends them to `x`, `y`, `z` is surjective, and its kernel is the two-sided ideal
generated by the relations of Bullock and Przytycki. -/
theorem surjective_lift_and_ker_of_crossOnce (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (h₃₁ : Surface.CrossOnce K₃.carrier K₁.carrier) (h₃₂ : Surface.CrossOnce K₃.carrier K₂.carrier)
    (h₄₁ : Surface.CrossOnce K₄.carrier K₁.carrier) (h₄₂ : Surface.CrossOnce K₄.carrier K₂.carrier)
    (h₃₄ : ¬ Surface.IsotopicB K₃.carrier K₄.carrier) {x y z z' : SkeinAlgebra o R A}
    (hx : x = curveClass o R A K₁.carrier) (hy : y = curveClass o R A K₂.carrier)
    (hz : z = curveClass o R A K₃.carrier) (hz' : z' = curveClass o R A K₄.carrier)
    (h : x * y = (A : R) • z + ((A⁻¹ : Rˣ) : R) • z') :
    Function.Surjective (FreeAlgebra.lift R ![x, y, z]) ∧
      TwoSidedIdeal.ker (FreeAlgebra.lift R ![x, y, z]) =
        TwoSidedIdeal.span (presentationRelations A) := by
  set o' := o.restrictOpens Surface.puncturedTorus with ho'
  have ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle) :=
    o.restrictOpens_preserves _
  obtain ⟨u, v, hd, e₁, e₂, e₃, e₄⟩ :=
    exists_slopeClass_of_crossOnce ho (R := R) (A := A) h₁₂ h₃₁ h₃₂ h₄₁ h₄₂ h₃₄
  rw [hx, hy, hz, hz', e₁, e₂, e₃, e₄] at h
  rw [hx, hy, hz, e₁, e₂, e₃]
  exact presentation_mapAlgHom_val o' R A ho hd h

end FurtherTheorems.TorusSkein
