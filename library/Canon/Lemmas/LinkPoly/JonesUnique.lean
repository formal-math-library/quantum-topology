/-
The skein relation and the value on the unknot determine the Jones polynomial of links.
-/
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.SkeinInduction.Unique

/-!
# Uniqueness of the Jones polynomial

The Jones polynomial of an oriented diagram of the unknot is `1`, and an isotopy invariant of
oriented links in `ℝ³` that satisfies the skein relation of the Jones polynomial and is `1` on the
unknot is the Jones polynomial.

## Main results

* `LinkPoly.jones_eq_one_of_isDiagramOf_unknot`: the value on the unknot.
* `LinkPoly.jones_unique`: the skein relation and the value on the unknot determine the Jones
  polynomial, by the skein induction `Knot.skein_unique`.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

open Diagram

/-- **The Jones polynomial of the unknot is `1`**, whatever oriented diagram of the unknot is
used. -/
theorem jones_eq_one_of_isDiagramOf_unknot {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o Knot.unknot) : jones D o = 1 := by
  obtain ⟨D₀, hD₀, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  let P₀ : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩
  let o₀ : P₀.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hP : P₀.IsDiagramOf o₀ Knot.unknot :=
    ⟨D₀, PD.presents_of_numCrossings_eq_zero P₀ o₀ D₀ rfl rfl
      (D₀.crossingNumber_eq_zero_iff.1 hc), hD₀⟩
  rw [jones_eq_of_isDiagramOf h hP]
  exact jones_of_crossingless_of_loops_eq_one P₀ o₀ rfl rfl

/-- The element `t ^ (1 / 2) - t ^ (-1 / 2)` of the ring of Laurent polynomials is not a zero
divisor. -/
theorem isLeftRegular_T_sub_T : IsLeftRegular (T 1 - T (-1) : ℤ[T;T⁻¹]) := by
  have hne : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 : (T 1 : ℤ[T;T⁻¹]) = T (-1) := sub_eq_zero.1 h0
    have h2 := congrArg LaurentPolynomial.degree h1
    rw [degree_T, degree_T] at h2
    exact absurd (WithBot.coe_injective h2) (by decide)
  exact (IsRegular.of_ne_zero hne).left

/-- **Uniqueness of the Jones polynomial.**  Let `f` assign a Laurent polynomial to every
oriented link in `ℝ³` with at least one component, the same one to isotopic links.  If `f`
satisfies the skein relation `t⁻¹ f(L₊) - t f(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) f(L₀)` for links
with diagrams that form a skein triple, and `f` is `1` on the unknot, then `f(L)` is the Jones
polynomial of every oriented diagram of `L`. -/
theorem jones_unique
    (f : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → ℤ[T;T⁻¹])
    (hf : ∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      L.IsotopicB L' → f n L = f n L')
    (hs : ∀ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z →
      ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
        (L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
        P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 →
        T (-2) * f n Lp - T 2 * f n Lm = (T 1 - T (-1)) * f m L0)
    (h1 : f 0 Knot.unknot = 1) (n : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D : PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o L) : f n L = jones D o := by
  -- the Jones polynomial of a link, read off a chosen diagram
  let G : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → ℤ[T;T⁻¹] :=
    fun _ L => jones (PD.exists_isDiagramOf_link L).choose
      (PD.exists_isDiagramOf_link L).choose_spec.choose
  have hGeq : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D : PD)
      (o : D.Orientation), D.IsDiagramOf o L → G n L = jones D o := fun _ L _ _ h =>
    jones_eq_of_isDiagramOf (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h
  have key := Knot.skein_unique (R := ℤ[T;T⁻¹]) (a := T (-2)) (a' := T 2) (z := T 1 - T (-1))
    (isUnit_T (-2)) (isUnit_T 2) isLeftRegular_T_sub_T (F := f) (G := G) hf
    (fun n L L' hi => by
      obtain ⟨D', o', hD'⟩ := PD.exists_isDiagramOf_link L'
      rw [hGeq n L' D' o' hD', hGeq n L D' o' (hD'.of_isotopic hi.symm)])
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => hs P M Z hT n m Lp Lm L0 hP hM hZ)
    (fun n m Lp Lm L0 P M Z hT hP hM hZ => by
      rw [hGeq n Lp P.1 P.2 hP, hGeq n Lm M.1 M.2 hM, hGeq m L0 Z.1 Z.2 hZ]
      exact jones_skein hT)
    (by
      obtain ⟨D', o', hD'⟩ := PD.exists_isDiagramOf_link Knot.unknot
      rw [h1, hGeq 0 Knot.unknot D' o' hD', jones_eq_one_of_isDiagramOf_unknot hD'])
  rw [key n L]
  exact hGeq n L D o hD

end LinkPoly
