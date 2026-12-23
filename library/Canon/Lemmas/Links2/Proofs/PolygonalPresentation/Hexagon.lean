import Canon.Lemmas.Surface.HexagonTorus
import Canon.Published2.PolygonalPresentation

/-!
# The hexagonal folding of the circle

The proofs obtain a torus with one hole by folding the boundary circle of a disc like the boundary
of a hexagon whose opposite sides are glued. This is the official gluing of the polygonal
presentation with one hexagon and the word `a b c a⁻¹ b⁻¹ c⁻¹`.
-/

open Metric Real Set

namespace Published2.Links.PolygonalPresentation

/-- The presentation of the torus by one hexagon, with the word `a b c a⁻¹ b⁻¹ c⁻¹`. -/
def hexagon : PolygonalPresentation Unit (Fin 3) where
  word _ := [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)]
  word_ne_nil _ := by simp

/-- A point of the unit circle as a boundary point of the hexagon. -/
noncomputable def boundaryPoint (u : Circle) : Σ _ : Unit, closedBall (0 : ℂ) 1 :=
  ⟨(), u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩

/-- Different points of the circle are different boundary points. -/
theorem boundaryPoint_injective : Function.Injective boundaryPoint := fun u v h => by
  rw [boundaryPoint, boundaryPoint, Sigma.mk.injEq] at h
  exact Circle.ext (Subtype.mk.inj (eq_of_heq h.2))

/-- The sides of the hexagon, numbered by the integers modulo six. -/
private def side (k : ℤ) : hexagon.Side :=
  ⟨(), (k % 6).toNat, by change _ < 6; omega⟩

private theorem exists_side (s : hexagon.Side) : ∃ k, side k = s := by
  obtain ⟨⟨⟩, i, hi⟩ := s
  have hi' : i < 6 := hi
  refine ⟨i, ?_⟩
  unfold side
  congr 2
  omega

private theorem side_point (k : ℤ) (t : ℝ) :
    (side k).point t = boundaryPoint (Circle.exp ((k + t) * (π / 3))) := by
  have h : Circle.exp (2 * π * (((k % 6).toNat + t) / 6)) = Circle.exp ((k + t) * (π / 3)) := by
    have h1 : (((k % 6).toNat : ℤ) : ℝ) = k - 6 * (k / 6 : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact_mod_cast (by omega : k % 6 = k - 6 * (k / 6))
    rw [Int.cast_natCast] at h1
    refine Circle.exp_eq_exp.2 ⟨-(k / 6), ?_⟩
    rw [h1]
    push_cast
    ring
  exact congrArg boundaryPoint h

private theorem label_eq_iff (k l : ℤ) : (side k).label = (side l).label ↔ k % 6 = l % 6 := by
  have h : ∀ i j : Fin 6, (hexagon.word ())[i] = (hexagon.word ())[j] ↔ i = j := by decide
  refine (h ⟨(k % 6).toNat, by omega⟩ ⟨(l % 6).toNat, by omega⟩).trans ?_
  rw [Fin.mk.injEq]
  omega

private theorem label_eq_inv_iff (k l : ℤ) :
    (side k).label = ((side l).label.1, !(side l).label.2) ↔ (k + 3) % 6 = l % 6 := by
  have h : ∀ i j : Fin 6, (hexagon.word ())[i] =
      ((hexagon.word ())[j].1, !(hexagon.word ())[j].2) ↔ (i.1 + 3) % 6 = j := by decide
  refine (h ⟨(k % 6).toNat, by omega⟩ ⟨(l % 6).toNat, by omega⟩).trans ?_
  dsimp only
  omega

/-- **The hexagonal folding.** Two points of the unit circle are glued in the official presentation
of the torus by one hexagon exactly if they are equal or the folding of the proofs carries one to
the other. -/
theorem glue_boundaryPoint_iff (u v : Circle) :
    hexagon.Glue (boundaryPoint u) (boundaryPoint v) ↔ u = v ∨ Surface.HexFold u v := by
  have hpi : π ≠ 0 := pi_ne_zero
  constructor
  · have key : ∀ x y, hexagon.Glue x y → ∀ u v, x = boundaryPoint u → y = boundaryPoint v →
        u = v ∨ Surface.HexFold u v := by
      rintro _ _ (⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩) u v hu hv <;>
        obtain ⟨k, rfl⟩ := exists_side s <;> obtain ⟨l, rfl⟩ := exists_side s'
      · have hkl : side k = side l := by
          simp only [side, (label_eq_iff k l).1 h]
        exact .inl (boundaryPoint_injective (hu.symm.trans ((congrArg (·.point t) hkl).trans hv)))
      · have hkl := (label_eq_inv_iff k l).1 h
        rw [side_point] at hu hv
        obtain rfl := boundaryPoint_injective hu
        obtain rfl := boundaryPoint_injective hv
        refine .inr ⟨k, t * (π / 3), ⟨by have := ht.1; positivity, ?_⟩, ?_, ?_⟩
        · exact mul_le_of_le_one_left (by positivity) ht.2
        · congr 1
          ring
        · obtain ⟨m, hm⟩ : ∃ m, l = k + 3 + 6 * m := ⟨(l - (k + 3)) / 6, by omega⟩
          refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
          rw [hm]
          push_cast
          ring
    exact fun h => key _ _ h u v rfl rfl
  · rintro (rfl | ⟨k, t, ht, rfl, rfl⟩)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h := PolygonalPresentation.Glue.same (side ⌊θ * (3 / π)⌋) (side ⌊θ * (3 / π)⌋) rfl
        (Int.fract (θ * (3 / π))) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [side_point, Int.floor_add_fract] at h
      convert h using 3 <;> field_simp
    · have h := PolygonalPresentation.Glue.inverse (side k) (side (k + 3))
        ((label_eq_inv_iff _ _).2 rfl) (t * (3 / π))
        ⟨by have := ht.1; positivity, by
          rw [← mul_div_assoc, div_le_one pi_pos]
          linarith [ht.2]⟩
      rw [side_point, side_point] at h
      convert h using 3
      · field_simp
      · push_cast
        field_simp
        ring

end Published2.Links.PolygonalPresentation
