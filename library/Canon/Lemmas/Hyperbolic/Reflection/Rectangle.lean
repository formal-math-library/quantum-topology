/-
Disc patterns in a rectangle and their reflection groups.
-/
import Canon.Lemmas.Geometry.CirclePattern.Cover
import Canon.Lemmas.Hyperbolic.Reflection.CuspedPattern
import Canon.Lemmas.Hyperbolic.Reflection.Discs

/-!
# Planes over a rectangle

With an ideal vertex at `∞`, a right-angled polyhedron has four vertical planes over the sides of
a rectangle and planes over discs in it. The vertical plane over the line `Re (conj u z) = h`,
for a unit `u`, is oriented so that its negative side is `Re (conj u z) > h`. If every point of
the rectangle is in an open disc or is a cusp of the discs and sides, the family is a cusped
pattern, so its chamber has finite volume.

## Main results

* `Hyperbolic.Wall.line`, `Hyperbolic.Wall.inner_line_disc`: vertical planes.
* `Hyperbolic.RightAngledWalls.ofRectangle`: the family of planes of such a pattern.
* `Hyperbolic.RightAngledWalls.isCuspedPattern_ofRectangle`: the cusps.
-/

open Complex ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Wall

/-- The vertical plane over the line `Re (conj u z) = h`, negative beyond it. -/
def line (u : ℂ) (hu : normSq u = 1) (h : ℝ) : Wall where
  a := 0
  b := -u
  d := 2 * h
  normal := by rw [normSq_neg, hu, zero_mul, sub_zero]

variable {u u' : ℂ} (hu : normSq u = 1) (hu' : normSq u' = 1) (h h' : ℝ)

/-- The product of two vertical planes is the cosine of the angle of their normals. -/
theorem inner_line_line : (line u hu h).inner (line u' hu' h') = (conj u * u').re := by
  simp [inner, line]

/-- The product of a vertical plane with the plane over a disc. -/
theorem inner_line_disc {c : ℂ} {r : ℝ} (hr : 0 < r) :
    (line u hu h).inner (disc c r hr) = ((conj u * c).re - h) / r := by
  simp only [inner, line, disc, map_neg, neg_mul_neg, mul_re, div_ofReal_re, div_ofReal_im,
    conj_re, conj_im]
  field_simp
  ring

/-- The boundary function of a vertical plane. -/
theorem boundaryValue_line (z : ℂ) :
    (line u hu h).boundaryValue z = 2 * (h - (conj u * z).re) := by
  simp only [boundaryValue, line, map_neg, neg_mul, neg_re, zero_mul, zero_add]
  ring

/-- The function of a vertical plane is the boundary function over the height. -/
theorem value_line (p : UpperHalfSpace) :
    (line u hu h).value p = 2 * (h - (conj u * p.z).re) / p.t := by
  rw [eq_div_iff p.t_pos.ne', mul_comm, mul_value, boundaryValue_line]
  simp [line]

end Wall

/-- The outward normals `1`, `I`, `-1`, `-I` of the sides of a rectangle. -/
def sideNormal : Fin 4 → ℂ := ![1, I, -1, -I]

/-- The side normals are units. -/
theorem normSq_sideNormal (i : Fin 4) : normSq (sideNormal i) = 1 := by
  fin_cases i <;> simp [sideNormal]

namespace RightAngledWalls

variable {ι : Type*} [Fintype ι] (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (h : Fin 4 → ℝ)
  (hne : 0 < h 0 + h 2 ∧ 0 < h 1 + h 3)
  (hdisc : ∀ i j, i ≠ j → dist (c i) (c j) ^ 2 = r i ^ 2 + r j ^ 2 ∨
    r i + r j ≤ dist (c i) (c j))
  (hside : ∀ k i, (conj (sideNormal k) * c i).re = h k ∨
    (conj (sideNormal k) * c i).re + r i ≤ h k)

/-- The planes over the discs and the sides of a rectangle. -/
def ofRectangle : RightAngledWalls (ι ⊕ Fin 4) where
  wall := Sum.elim (fun i => Wall.disc (c i) (r i) (hr i))
    fun k => Wall.line (sideNormal k) (normSq_sideNormal k) (h k)
  inner_eq_zero_or_le := by
    have line_disc : ∀ k i,
        (Wall.line (sideNormal k) (normSq_sideNormal k) (h k)).inner (Wall.disc (c i) (r i) (hr i))
          = 0 ∨ (Wall.line (sideNormal k) (normSq_sideNormal k) (h k)).inner
            (Wall.disc (c i) (r i) (hr i)) ≤ -1 := fun k i => by
      rw [Wall.inner_line_disc]
      rcases hside k i with hk | hk
      · exact Or.inl (by rw [hk, sub_self, zero_div])
      · exact Or.inr ((div_le_iff₀ (hr i)).2 (by linarith))
    rintro (i | k) (j | l) hij
    · exact (ofDiscs c r hr hdisc).inner_eq_zero_or_le i j fun e => hij (congrArg Sum.inl e)
    · simpa only [Sum.elim_inl, Sum.elim_inr, Wall.inner_comm] using line_disc l i
    · exact line_disc k j
    · simp only [Sum.elim_inr, Wall.inner_line_line]
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hij
        | (left; simp [sideNormal]; done)
        | (right; simp [sideNormal])
  base := UpperHalfSpace.mk (((h 0 - h 2) / 2 : ℝ) + ((h 1 - h 3) / 2 : ℝ) * I) (1 + ∑ i, r i)
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hr i).le))
  value_base_pos := by
    rintro (i | k)
    · refine Wall.value_disc_pos (hr i) ?_
      have := Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
      show r i < 1 + ∑ j, r j
      linarith
    · rw [Sum.elim_inr, Wall.value_line]
      refine div_pos (mul_pos two_pos (sub_pos.2 ?_)) (UpperHalfSpace.t_pos _)
      show (conj (sideNormal k) * (((h 0 - h 2) / 2 : ℝ) + ((h 1 - h 3) / 2 : ℝ) * I)).re < h k
      obtain ⟨h02, h13⟩ := hne
      fin_cases k <;> simp [sideNormal] <;> linarith

/-- **Cusps over a rectangle.** The family is a cusped pattern when every point of the rectangle
lies in an open disc or is a cusp of the discs and sides. -/
theorem isCuspedPattern_ofRectangle
    (hcover : ∀ x : ℂ, (∀ k, (conj (sideNormal k) * x).re ≤ h k) →
      (∃ i, dist x (c i) < r i) ∨
        ∀ z : ℂ, z ≠ 0 → (∃ i, dist x (c i) = r i ∧ (conj ((x - c i) / r i) * z).re < 0) ∨
          ∃ k, (conj (sideNormal k) * x).re = h k ∧ (conj (-sideNormal k) * z).re < 0) :
    (ofRectangle c r hr h hne hdisc hside).IsCuspedPattern := by
  refine isCuspedPattern_of_covered_or_cusp _ (Or.inr fun z hz => ?_) fun x => ?_
  · obtain hk | hk | hk | hk := CirclePattern.exists_re_conj_mul_neg one_ne_zero hz
    · exact ⟨Sum.inr 2, rfl, by simpa [ofRectangle, Wall.line, sideNormal] using hk⟩
    · exact ⟨Sum.inr 0, rfl, by simpa [ofRectangle, Wall.line, sideNormal] using hk⟩
    · exact ⟨Sum.inr 3, rfl, by simpa [ofRectangle, Wall.line, sideNormal] using hk⟩
    · exact ⟨Sum.inr 1, rfl, by simpa [ofRectangle, Wall.line, sideNormal] using hk⟩
  by_cases hx : ∀ k, (conj (sideNormal k) * x).re ≤ h k
  · rcases hcover x hx with ⟨i, hi⟩ | hcusp
    · exact Or.inl ⟨Sum.inl i, (Wall.boundaryValue_disc_neg_iff (hr i) x).2 hi⟩
    · refine Or.inr fun z hz => ?_
      rcases hcusp z hz with ⟨i, hi, hlt⟩ | ⟨k, hk, hlt⟩
      swap
      · refine ⟨Sum.inr k, ?_, ?_⟩
        · show (Wall.line (sideNormal k) (normSq_sideNormal k) (h k)).boundaryValue x = 0
          rw [Wall.boundaryValue_line, hk, sub_self, mul_zero]
        · simpa [ofRectangle, Wall.line, Wall.normalAt] using hlt
      refine ⟨Sum.inl i, ?_, ?_⟩
      · show (Wall.disc (c i) (r i) (hr i)).boundaryValue x = 0
        rw [Wall.boundaryValue_disc, hi, sub_self, zero_div]
      · show (conj ((Wall.disc (c i) (r i) (hr i)).normalAt x) * z).re < 0
        rwa [Wall.normalAt_disc]
  · push Not at hx
    obtain ⟨k, hk⟩ := hx
    refine Or.inl ⟨Sum.inr k, ?_⟩
    show (Wall.line (sideNormal k) (normSq_sideNormal k) (h k)).boundaryValue x < 0
    rw [Wall.boundaryValue_line]
    linarith

end RightAngledWalls

end Hyperbolic
