/-
Lemmas only: signs and absolute degrees of the common points of two joined systems of circles.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TriangleDegrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides

/-!
# Signs and absolute degrees of joined systems

The sign of a common point of the tori of two joined systems of circles is the parity of its
absolute degree, up to one sign for the pair of systems.  So triangles with a corner in such a pair
change the signs of generators with a given parity of the degree alike.

## Main definitions

* `FurtherNotions.KnotFloer.signSet δ E q η`: the torsion generators with degree in `q + ℤ` whose sign
  is `η` times the parity of the integer.

## Main results

* `FurtherNotions.KnotFloer.isClassClosed_signSet`: classes of discs keep them.
* `FurtherNotions.KnotFloer.exists_sign_of_systemsJoined`: the sign of two joined systems.
* `FurtherNotions.KnotFloer.mem_signSet_iff_of_triangle`: triangles.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels HeegaardFloer.MaslovParity
  FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {δ : PointedDegree} {E : PointedDiagram} {q : ℚ} {η : ℤˣ}

/-- The torsion generators with degree in `q + ℤ` whose sign is `η` times the parity of the
integer. -/
def signSet (δ : PointedDegree) (E : PointedDiagram) (q : ℚ) (η : ℤˣ) : Set E.Generator :=
  {x | IsTorsionAt E x ∧ ∃ n : ℤ, δ E x = q + n ∧
    torusSign E.lower E.upper x.1 = η * n.negOnePow}

/-- The parity of the relative degree is the product of the signs. -/
theorem negOnePow_of_hasDegreeDifference {x y : E.Generator} {n : ℤ}
    (h : E.HasDegreeDifference x y n) :
    n.negOnePow = torusSign E.lower E.upper x.1 * torusSign E.lower E.upper y.1 := by
  obtain ⟨φ, μ, nw, hμ, -, rfl⟩ := h
  rw [← negOnePow_eq_torusSign E.isCurveFamily_lower E.isCurveFamily_upper E.crosses hμ x.2 y.2,
    maslovDifference, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]

section Diagram

variable (hδ : IsMoveDegree δ) (hk : E.k = 1)
include hδ hk

/-- Generators joined by a class are in the set together. -/
theorem mem_signSet_of_hasDegreeDifference {x y : E.Generator} {n : ℤ}
    (h : E.HasDegreeDifference x y n) (hx : x ∈ signSet δ E q η) : y ∈ signSet δ E q η := by
  obtain ⟨ht, m, hm, hs⟩ := hx
  refine ⟨fun k hk => ?_, m - n, ?_, ?_⟩
  · have := ht _ ((h.trans hk).trans h.symm)
    linarith
  · have := hδ.classes E hk x y n ht h
    push_cast
    linarith
  · have h₁ := negOnePow_of_hasDegreeDifference h
    rw [Int.negOnePow_sub, ← mul_assoc, ← hs, h₁, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Classes of discs keep the set.** -/
theorem isClassClosed_signSet : IsClassClosed E (signSet δ E q η) := by
  intro x y ⟨φ⟩
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := E.w m)
    (fun k h => E.w_notMem m (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => E.w_notMem m (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  have hd := hasDegreeDifference_of_class hk m φ hμ hn
  exact ⟨mem_signSet_of_hasDegreeDifference hδ hk hd,
    mem_signSet_of_hasDegreeDifference hδ hk hd.symm⟩

/-- **The sign of two joined systems**: at all torsion generators it makes the parity of the degree
the sign. -/
theorem exists_sign_of_systemsJoined (hE : E.IsAdmissible)
    (hj : MOV.SystemsJoined (range E.w) E.lower E.upper) :
    ∃ ε : ℤˣ, {y | IsTorsionAt E y} ⊆ signSet δ E ((E.d : ℚ) / 2) ε := by
  let m : Fin E.k := ⟨0, by omega⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData E
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨M, e, u, -, hM, -⟩ := exists_isTopCycle_half hδ hk hE hj hJ m
  by_cases h : ∃ y, IsTorsionAt E y
  · obtain ⟨y₀, hy₀⟩ := h
    set n₀ := M ⟨y₀, (isTorsionAt_iff_isTorsionGenerator hk m y₀).1 hy₀⟩ - e with hn₀
    have h₀ : y₀ ∈ signSet δ E ((E.d : ℚ) / 2)
        (torusSign E.lower E.upper y₀.1 * n₀.negOnePow) := by
      refine ⟨hy₀, n₀, ?_, by rw [mul_assoc, Int.units_mul_self, mul_one]⟩
      have := hM ⟨y₀, (isTorsionAt_iff_isTorsionGenerator hk m y₀).1 hy₀⟩
      rw [← hn₀] at this
      linarith
    refine ⟨torusSign E.lower E.upper y₀.1 * n₀.negOnePow, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := exists_hasDegreeDifference_of_isTorsionAt hk
      (windingSpan_eq_of_systemsJoined hj).ge hy₀ hy
    exact mem_signSet_of_hasDegreeDifference hδ hk hn h₀
  · exact ⟨1, fun y hy => absurd ⟨y, hy⟩ h⟩

end Diagram

section Triangle

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {T : Set (Fin N)} {ε : ℤˣ}

/-- **Triangles** with a torsion corner in the first of three families whose first two are joined
change the sign alike. -/
theorem mem_signSet_iff_of_triangle (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : D.k = 1)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hT : FurtherTheory.FloerNaturality.IsBlock D T)
    (hi : i ∈ T) (hj : j ∈ T) {y : D.Generator i j} {x : D.Generator j l} {v : D.Generator i l}
    (hy : y ∈ signSet δ (D.pair i j hij) ((D.d : ℚ) / 2) ε) (ψ : D.TriClass y x v) :
    x ∈ signSet δ (D.pair j l hjl) q η ↔ v ∈ signSet δ (D.pair i l hil) q (ε * η) := by
  let m : Fin D.k := ⟨0, by omega⟩
  obtain ⟨hyt, ny, hdy, hsy⟩ := hy
  have ht := fun {a b : Fin N} (hab : a ≠ b) (z : D.Generator a b) =>
    isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m z
  have hxv := mem_torsionGenerators_iff_lower hk m hij hjl hil hT hi hj ((ht hij y).1 hyt) ψ
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair i l hil).crosses ψ
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (p := D.w m) (fun k => D.w_notMem_circle' m i k)
    (fun k => D.w_notMem_circle' m j k) (fun k => D.w_notMem_circle' m l k) ψ
  have hs := negOnePow_eq_torusSign_triangle (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.pair i j hij).crosses (D.pair j l hjl).crosses
    (D.pair i l hil).crosses hμ
  have hdeg : x ∈ torsionGenerators D m j l → δ (D.pair i l hil) v =
      δ (D.pair j l hjl) x + δ (D.pair i j hij) y - (D.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ) :=
    fun hx => degree_of_triangle_left hp hk m hij hjl hil ψ hμ hn hδ (hT i hi j hj)
      ((ht hij y).1 hyt) hx (hxv.1 hx)
  constructor
  · rintro ⟨hx, nx, hdx, hsx⟩
    refine ⟨(ht hil v).2 (hxv.1 ((ht hjl x).1 hx)), nx + ny - (μ - 2 * n), ?_, ?_⟩
    · rw [hdeg ((ht hjl x).1 hx), hdx, hdy]
      push_cast
      ring
    · rw [show torusSign (D.curve i) (D.curve l) v.1 = torusSign (D.curve i) (D.curve j) y.1 *
        torusSign (D.curve j) (D.curve l) x.1 * μ.negOnePow by
          rw [hs, ← mul_assoc, Int.units_mul_self, one_mul], hsy, hsx, Int.negOnePow_sub,
        Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
      ac_rfl
  · rintro ⟨hv, nv, hdv, hsv⟩
    have hx := hxv.2 ((ht hil v).1 hv)
    refine ⟨(ht hjl x).2 hx, nv - ny + (μ - 2 * n), ?_, ?_⟩
    · have := hdeg hx
      rw [hdv, hdy] at this
      push_cast at this ⊢
      linarith
    · have e : torusSign (D.curve j) (D.curve l) x.1 = torusSign (D.curve i) (D.curve j) y.1 *
          torusSign (D.curve i) (D.curve l) v.1 * μ.negOnePow := by
        rw [hs]
        rcases Int.units_eq_one_or (torusSign (D.curve i) (D.curve j) y.1) with h | h <;>
          rcases Int.units_eq_one_or (torusSign (D.curve i) (D.curve l) v.1) with h' | h' <;>
            simp [h, h']
      rw [e, hsy, hsv, Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_sub,
        Int.negOnePow_two_mul, mul_one]
      calc ε * ny.negOnePow * (ε * η * nv.negOnePow) * μ.negOnePow =
          ε * ε * (η * (nv.negOnePow * ny.negOnePow * μ.negOnePow)) := by ac_rfl
        _ = _ := by rw [Int.units_mul_self, one_mul]

end Triangle

end FurtherNotions.KnotFloer
