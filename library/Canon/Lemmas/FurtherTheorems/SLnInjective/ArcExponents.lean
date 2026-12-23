/-
The exponents of the values of corner arcs under the quantum trace of the triangle.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.LineValues
import Canon.Lemmas.FurtherTheorems.SLnInjective.LeadingMonomial

/-!
# The exponents of corner arcs

The entries of the quantum transport matrices of a corner are sums of monomials whose exponents are
at most that of the entry with the two highest states, which is one monomial.

## Main definitions

* `FurtherTheorems.SLnInjective.leftExponent a`, `FurtherTheorems.SLnInjective.rightExponent a`: the
  highest exponents of the arcs which have the corner `a` on their left or on their right.

## Main results

* `FurtherTheorems.SLnInjective.slnCornerValue_top`, `slnCornerValue_mem`, `slnCornerValue_mem_Iio`:
  the entries for arcs which have the corner on their left.
* `FurtherTheorems.SLnInjective.slnReverseCornerValue_top`, `slnReverseCornerValue_mem`,
  `slnReverseCornerValue_mem_Iio`: those for arcs which have it on their right.
-/

open Set Skein Surface

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {D F E' : Type*} [TopologicalSpace D] [Fintype F]
  {τ : IdealTriangulation D F E'} {f : F} {R : Type*} [CommRing R] {w : Rˣ} {a : Fin 3}
  {s t : Fin n}

/-- The highest exponent of the arcs which have the corner `a` on their left. -/
def leftExponent (a : Fin 3) (v : SmallVertex n) : ℤ :=
  (if (v.1 a : ℕ) = 0 then 0 else (n : ℤ)) - (v.1 a : ℕ)

/-- The highest exponent of the arcs which have the corner `a` on their right. -/
def rightExponent (a : Fin 3) (v : SmallVertex n) : ℤ :=
  (v.1 a : ℕ)

omit [Fintype F] in
/-- The exponent on the surface is monotone in the exponent on the triangle. -/
theorem triangleExponent_mono {k l : SmallVertex n → ℤ} (h : k ≤ l) :
    triangleExponent τ f k ≤ triangleExponent τ f l := fun v => by
  classical
  unfold triangleExponent
  exact Finset.sum_le_sum fun b _ => by split_ifs <;> simp [h b]

omit [Fintype F] in
/-- The exponent on the surface is strictly monotone in the exponent on the triangle. -/
theorem triangleExponent_strictMono {k l : SmallVertex n → ℤ} (h : k < l) :
    triangleExponent τ f k < triangleExponent τ f l := by
  classical
  refine lt_of_le_of_ne (triangleExponent_mono h.le) fun he => ?_
  obtain ⟨-, b, hb⟩ := Pi.lt_def.1 h
  have := congrFun he (τ.smallVertex f b)
  unfold triangleExponent at this
  refine this.not_lt (Finset.sum_lt_sum (fun c _ => ?_) ⟨b, Finset.mem_univ b, by simpa using hb⟩)
  split_ifs <;> simp [h.le c]

/-- A small vertex from two of its coordinates. -/
theorem exists_smallVertex (a : Fin 3) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i + j = n) :
    ∃ v : SmallVertex n, (v.1 a : ℕ) = i ∧ (v.1 (a + 1) : ℕ) = 0 ∧ (v.1 (a + 2) : ℕ) = j := by
  fin_cases a
  · exact ⟨⟨![⟨i, hi⟩, ⟨0, by omega⟩, ⟨j, hj⟩], by simpa using h⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![⟨j, hj⟩, ⟨i, hi⟩, ⟨0, by omega⟩], by simp; omega⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![⟨0, by omega⟩, ⟨j, hj⟩, ⟨i, hi⟩], by simp; omega⟩, rfl, rfl, rfl⟩

/-- The exponents of the paths for arcs which have the corner on their left. -/
theorem le_leftExponent {p : Fin n → Fin n} {_ : ∀ v : SmallVertex n, Decidable
    (n ≤ (t : ℕ) + v.1 a ∨ IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a v)} :
    (fun v : SmallVertex n =>
      (if n ≤ (t : ℕ) + v.1 a ∨ IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a v then (n : ℤ)
        else 0) - (v.1 a : ℤ)) ≤ leftExponent a := fun v => by
  simp only [leftExponent]
  by_cases hv : (v.1 a : ℕ) = 0
  · rw [if_neg, if_pos hv]
    rintro (h | ⟨d, hd, -⟩) <;> omega
  · rw [if_neg hv]
    split_ifs <;> omega

/-- The exponents of the paths for arcs which have the corner on their right. -/
theorem le_rightExponent {P : SmallVertex n → Prop} {_ : DecidablePred P} :
    (fun v : SmallVertex n => (if P v then (n : ℤ) else 0) - ((n : ℤ) - (v.1 a : ℤ))) ≤
      rightExponent a := fun v => by
  simp only [rightExponent]
  split_ifs <;> omega

/-- **The entry for the highest states** of an arc which has the corner on its left. -/
theorem slnCornerValue_top (hs : (s : ℕ) + 1 = n) :
    slnCornerValue w τ f a s s =
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (leftExponent a)) := by
  have : NeZero n := ⟨by omega⟩
  rw [slnCornerValue, if_pos le_rfl, FurtherTheory.CornerGeneration.climbingPaths_self,
    Finset.sum_singleton]
  congr 2
  funext v
  rw [leftExponent]
  congr 1
  by_cases hv : (v.1 a : ℕ) = 0
  · rw [if_pos hv, if_neg]
    rintro (h | ⟨d, hd, -⟩) <;> omega
  · rw [if_neg hv, if_pos (.inl (by omega))]

/-- The exponents of the entries for arcs which have the corner on their left. -/
theorem slnCornerValue_mem :
    slnCornerValue w τ f a s t ∈
      exponentsIn w (τ.nForm n) (Iic (triangleExponent τ f (leftExponent a))) := by
  rw [slnCornerValue]
  split_ifs
  · exact sum_mem fun p _ => e_mem_exponentsIn (triangleExponent_mono le_leftExponent)
  · exact zero_mem _

/-- Without the two highest states the exponents are smaller. -/
theorem slnCornerValue_mem_Iio (h : (s : ℕ) + 1 ≠ n ∨ (t : ℕ) + 1 ≠ n) :
    slnCornerValue w τ f a s t ∈
      exponentsIn w (τ.nForm n) (Iio (triangleExponent τ f (leftExponent a))) := by
  rw [slnCornerValue]
  split_ifs with hst
  · refine sum_mem fun p _ => e_mem_exponentsIn (triangleExponent_strictMono ?_)
    have hst' : (t : ℕ) ≤ s := hst
    obtain ⟨v, hv, -, hv'⟩ := exists_smallVertex (n := n) a (i := 1) (j := n - 1) (by omega)
      (by omega) (by omega)
    refine Pi.lt_def.2 ⟨le_leftExponent, v, ?_⟩
    have hnot : ¬ (n ≤ (t : ℕ) + v.1 a ∨ IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a v) := by
      rintro (h | ⟨d, hd, -, -, hp⟩)
      · omega
      · have := (p d).isLt
        omega
    simp only [leftExponent, if_neg hnot]
    rw [if_neg (by omega)]
    omega
  · exact zero_mem _

/-- **The entry for the highest states** of an arc which has the corner on its right. -/
theorem slnReverseCornerValue_top (hs : (s : ℕ) + 1 = n) :
    slnReverseCornerValue w τ f a s s =
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (rightExponent a)) := by
  have : NeZero n := ⟨by omega⟩
  rw [slnReverseCornerValue, if_pos le_rfl, FurtherTheory.CornerGeneration.climbingPaths_self,
    Finset.sum_singleton]
  congr 2
  funext v
  rw [rightExponent, if_pos (.inl (by omega))]
  omega

/-- The exponents of the entries for arcs which have the corner on their right. -/
theorem slnReverseCornerValue_mem :
    slnReverseCornerValue w τ f a s t ∈
      exponentsIn w (τ.nForm n) (Iic (triangleExponent τ f (rightExponent a))) := by
  rw [slnReverseCornerValue]
  split_ifs
  · exact sum_mem fun p _ => e_mem_exponentsIn (triangleExponent_mono le_rightExponent)
  · exact zero_mem _

/-- Without the two highest states the exponents are smaller. -/
theorem slnReverseCornerValue_mem_Iio (h : (s : ℕ) + 1 ≠ n ∨ (t : ℕ) + 1 ≠ n) :
    slnReverseCornerValue w τ f a s t ∈
      exponentsIn w (τ.nForm n) (Iio (triangleExponent τ f (rightExponent a))) := by
  rw [slnReverseCornerValue]
  split_ifs with hst
  · refine sum_mem fun p hp => e_mem_exponentsIn (triangleExponent_strictMono ?_)
    have hst' : (t : ℕ) ≤ s := hst
    obtain ⟨v, hv, -, hv'⟩ := exists_smallVertex (n := n) a (i := t + 1) (j := n - (t + 1))
      (by omega) (by omega) (by omega)
    refine Pi.lt_def.2 ⟨le_rightExponent, v, ?_⟩
    have hnot : ¬ ((v.1 a : ℕ) ≤ t ∨ IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a v) := by
      rintro (h | ⟨d, hd, h1, h2, hpd⟩)
      · omega
      · simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := hp d
        rw [if_pos ⟨h1, h2⟩] at this
        omega
    simp only [rightExponent, if_neg hnot]
    omega
  · exact zero_mem _

end FurtherTheorems.SLnInjective
