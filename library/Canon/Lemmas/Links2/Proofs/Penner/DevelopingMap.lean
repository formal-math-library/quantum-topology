/-
Developing families of vectors are developing maps.
-/
import Canon.Lemmas.Checks.FareySet.ShearBendCoordinates
import Canon.Published2.Penner.DevelopingMap

/-!
# Developing maps of an ideal triangulation

The proofs about shear coordinates develop an ideal triangulation by a family of pairs of ring
elements, one pair for every cusp, with the cross-ratio condition written without division.  Over a
field such a family is a developing map in the sense of the library, and the family that the proofs
construct from a first face is the developing map that takes the three corners of this face to the
points `∞`, `0` and `1`.

## Main results

* `Published2.Links.Penner.isDeveloping_iff`: over a field the two conditions agree.
* `Published2.Links.Penner.isDevelopingMap_iff_exists_smul_vec`: the developing maps with the values
  `∞`, `0` and `1` at the corners of the first face are the multiples of the constructed family.
-/

namespace Published2.Links.Penner

open FareySet FareySet.IdealTriangulation FareySet.Developing Matrix Published2.Penner

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {K : Type*} [Field K]

/-- A family of pairs of elements of a field, one for every cusp, is developing for the parameters
`x` in the sense of the proofs exactly when it gives the homogeneous coordinates of a developing map
with the coordinates `x`; the parameters of the boundary edges play no part. -/
theorem isDeveloping_iff (T : IdealTriangulation G p cusp ι) (x : ι → K) (Z : C → K × K) :
    IsDeveloping T x Z ↔
      IsDevelopingMap T (fun i => x i.1) fun c => ![(Z c).1, (Z c).2] := by
  have hdet_eq : ∀ u v : K × K, det (of ![![u.1, u.2], ![v.1, v.2]]) = hdet u v := fun u v => by
    simp [det_fin_two, hdet, mul_comm u.2 v.1]
  simp only [IsDeveloping, IsDevelopingMap, hdet_eq]
  refine and_congr_right fun h =>
    ⟨fun H i v₁ v₂ v₃ v₄ hsq hi => ?_, fun H v₁ v₂ v₃ v₄ i hsq hi => ?_⟩
  · obtain ⟨-, -, e12, -, e34, -, -⟩ := id hsq
    rw [eq_div_iff (mul_ne_zero (h _ _ e12) (h _ _ e34))]
    have e := H v₁ v₂ v₃ v₄ i.1 hsq hi
    rw [hdet_swap (Z v₂) (Z v₃)] at e
    linear_combination e
  · obtain ⟨-, -, e12, -, e34, -, -⟩ := id hsq
    have e := H ⟨i, Checks.FareySet.isInnerEdge_of_isLiftedSquare hsq hi⟩ v₁ v₂ v₃ v₄ hsq hi
    rw [eq_div_iff (mul_ne_zero (h _ _ e12) (h _ _ e34))] at e
    rw [hdet_swap (Z v₂) (Z v₃)]
    linear_combination e

/-- The family constructed from a first face is `(1, 0)`, `(0, 1)` and `(1, 1)` at the three
corners of this face. -/
theorem vec_corner {R : Type*} [CommRing R] {T : IdealTriangulation G p cusp ι} (B : BaseFace T)
    (x : ι → R) :
    vec B x B.1.1 = (1, 0) ∧ vec B x B.1.2.1 = (0, 1) ∧ vec B x B.1.2.2 = (1, 1) := by
  obtain ⟨hab, hbc, hac⟩ : B.1.1 ≠ B.1.2.1 ∧ B.1.2.1 ≠ B.1.2.2 ∧ B.1.1 ≠ B.1.2.2 :=
    ⟨fun e => sbtw_irrefl_left (e ▸ B.2.1), fun e => sbtw_irrefl_right (e ▸ B.2.1),
      fun e => sbtw_irrefl_left_right (e ▸ B.2.1)⟩
  rw [vec, vec, vec]
  simp [IsBase, hab.symm, hbc.symm, hac.symm]

/-- The family that the proofs construct from a first face, for parameters that do not vanish, gives
the developing map with the values `∞`, `0` and `1` at the three corners of this face: homogeneous
coordinates `v` belong to a developing map with these values exactly when they are non-zero
multiples of the constructed family. -/
theorem isDevelopingMap_iff_exists_smul_vec {T : IdealTriangulation G p cusp ι} (B : BaseFace T)
    {x : ι → K} (hx : ∀ i, x i ≠ 0) (v : C → Fin 2 → K) :
    (IsDevelopingMap T (fun i => x i.1) v ∧ (∃ s : K, v B.1.1 = s • ![1, 0]) ∧
      (∃ s : K, v B.1.2.1 = s • ![0, 1]) ∧ ∃ s : K, v B.1.2.2 = s • ![1, 1]) ↔
    ∀ c, ∃ s : K, s ≠ 0 ∧ v c = s • ![(vec B x c).1, (vec B x c).2] := by
  obtain ⟨ha, hb, ho⟩ := vec_corner B x
  have hv : v = fun c => ![(v c 0, v c 1).1, (v c 0, v c 1).2] := by
    funext c i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨hd, ⟨sa, ea⟩, ⟨sb, eb⟩, so, eo⟩
    rw [hv, ← isDeveloping_iff] at hd
    obtain ⟨m₁, m₂, hm, H⟩ := exists_linear_eq (B := B) hx hd
    obtain ⟨la, -, Ha⟩ := H B.1.1
    obtain ⟨lb, -, Hb⟩ := H B.1.2.1
    obtain ⟨lo, -, Ho⟩ := H B.1.2.2
    simp only [ha, hb, ho, ea, eb, eo, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Pi.smul_apply, cons_val_zero, cons_val_one, one_mul, zero_mul,
      mul_one, mul_zero, add_zero, zero_add] at Ha Hb Ho
    have h12 : m₁.1 = m₂.2 := by
      linear_combination Ho.1 - Ho.2 - Hb.1 + Ha.2
    have hne : m₁.1 ≠ 0 := by
      intro h0
      exact hm (by simp [hdet, h0, Ha.2])
    intro c
    obtain ⟨l, hl, e⟩ := H c
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Ha.2, Hb.1, ← h12, mul_zero, add_zero, zero_add] at e
    refine ⟨l⁻¹ * m₁.1, mul_ne_zero (inv_ne_zero hl) hne, ?_⟩
    funext i
    fin_cases i
    · change v c 0 = l⁻¹ * m₁.1 * (vec B x c).1
      rw [mul_assoc, mul_comm m₁.1, e.1, inv_mul_cancel_left₀ hl]
    · change v c 1 = l⁻¹ * m₁.1 * (vec B x c).2
      rw [mul_assoc, mul_comm m₁.1, e.2, inv_mul_cancel_left₀ hl]
  · intro H
    choose s hs e using H
    refine ⟨?_, ⟨s _, by rw [e, ha]⟩, ⟨s _, by rw [e, hb]⟩, s _, by rw [e, ho]⟩
    have hd := isDeveloping_vec (B := B) hx
    have hmul : ∀ c d, hdet (v c 0, v c 1) (v d 0, v d 1) =
        s c * s d * hdet (vec B x c) (vec B x d) := by
      intro c d
      rw [e c, e d]
      simp only [hdet, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul]
      ring
    rw [hv, ← isDeveloping_iff]
    refine ⟨fun a b h => ?_, fun v₁ v₂ v₃ v₄ i hsq hi => ?_⟩
    · rw [hmul]
      exact mul_ne_zero (mul_ne_zero (hs a) (hs b)) (hd.1 a b h)
    · simp only [hmul]
      linear_combination s v₁ * s v₂ * s v₃ * s v₄ * hd.2 v₁ v₂ v₃ v₄ i hsq hi

end Published2.Links.Penner
