/-
Singular knots and Vassiliev invariants of knots given by curves of period one.
-/
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.SharedLemmasB.Proofs.SingularKnot
import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Vassiliev.Symbol

/-!
# Singular knots and Vassiliev invariants

An official singular knot is a map of the unit circle, a `Canon.SingularKnot` is a curve of period
one on the line; they correspond under `t ↦ exp (2πit)`.  An official Vassiliev invariant is a
function on parametrised knots that is constant on isotopy classes, a `Canon.IsVassiliev` function
is defined on knot types; they correspond by composition with the type of a knot.

## Main results

* `Published3.Links.exists_singularKnot_equiv`: the bijection between the singular knots, which
  keeps the double points.
* `Published3.Links.isVassiliev_iff_mem_invariantsOfOrderLE` and
  `Published3.Links.map_vassilievInvariants`: for `d ≥ 0` the Vassiliev invariants of order at most
  `d` agree.
* `Published3.Links.isVassiliev_iff_eq_zero_of_neg`: for negative `d`, which the official notion
  excludes, only the zero function satisfies `Canon.IsVassiliev d`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published3.Links

/-- Singular knots given on the circle and singular knots given by curves of period one are in
bijection under the parametrisation `t ↦ exp (2πit)`, and the double points are the same. -/
theorem exists_singularKnot_equiv : ∃ e : SingularKnot ≃ Canon.SingularKnot,
    (∀ K t, (e K).toFun t = K.toFun (Circle.exp (2 * π * t))) ∧
      ∀ K p, p ∈ (e K).doublePoints ↔ p ∈ K.doublePoints := by
  choose f hf hf' using SharedLemmasB.existsUnique_periodOne_singularKnot
  choose g hg hg' using SharedLemmasB.existsUnique_circle_singularKnot
  exact ⟨⟨f, g, fun K => (hg' (f K) K (hf K)).symm, fun S => (hf' (g S) S (hg S)).symm⟩, hf,
    fun K p => SharedLemmasB.mem_doublePoints_iff_of_periodOne (hf K) p⟩

variable (R : Type*) [CommRing R]

/-- A function of knot types satisfies `Canon.IsVassiliev d` exactly when the function of knots that
it defines is an official Vassiliev invariant of order at most `d`. -/
theorem isVassiliev_iff_mem_invariantsOfOrderLE (d : ℕ) (v : Canon.KnotType → R) :
    Canon.IsVassiliev (d : ℤ) v ↔
      (fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v K.toPeriodOneKnot.type) ∈
        Vassiliev.invariantsOfOrderLE R 1 d :=
  (Knot.Link.isVassilievOfOrderLE_iff_isVassiliev d v).symm

/-- Composition with the type of a knot is injective on functions of knot types and carries the
module of invariants of order at most `d` of the proofs onto the official one. -/
theorem map_vassilievInvariants (d : ℕ) :
    Function.Injective (LinearMap.funLeft R R
        fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => K.toPeriodOneKnot.type) ∧
      (Canon.vassilievInvariants R (d : ℤ)).map (LinearMap.funLeft R R
        fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => K.toPeriodOneKnot.type) =
          Vassiliev.invariantsOfOrderLE R 1 d := by
  have hsurj : Function.Surjective
      fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => K.toPeriodOneKnot.type := fun κ => by
    obtain ⟨L, rfl⟩ := Quotient.exists_rep κ
    exact Knot.Link.exists_toPeriodOneKnot_type_eq L
  refine ⟨LinearMap.funLeft_injective_of_surjective R R _ hsurj, le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (isVassiliev_iff_mem_invariantsOfOrderLE R d v).1 hv
  · obtain ⟨s, hs⟩ := hsurj.hasRightInverse
    have e : (LinearMap.funLeft R R fun K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 =>
        K.toPeriodOneKnot.type) (fun κ => v (s κ)) = v := funext fun K =>
      hv.1 _ _ (Knot.Link.type_toPeriodOneKnot_eq_iff.1 (hs K.toPeriodOneKnot.type))
    refine ⟨_, (isVassiliev_iff_mem_invariantsOfOrderLE R d _).2 ?_, e⟩
    exact (congrArg (· ∈ Vassiliev.invariantsOfOrderLE R 1 d) e).mpr hv

/-- A knot as a singular knot without double points. -/
def singularKnotOfKnot (K : Canon.Knot) : Canon.SingularKnot where
  toFun := K.curve
  smooth := K.contDiff_curve
  periodic := K.periodic_curve
  deriv_ne_zero := K.deriv_curve_ne_zero
  eq_or_eq _ _ _ h _ := Or.inl (K.coe_eq_of_curve_eq h)
  transverse _ _ h hne := absurd (K.coe_eq_of_curve_eq h) hne
  finite_doublePoints := by
    convert Set.finite_empty
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, t, hne, rfl, h⟩
    exact hne (K.coe_eq_of_curve_eq h.symm)

/-- A knot has no double points. -/
theorem doublePoints_singularKnotOfKnot (K : Canon.Knot) :
    (singularKnotOfKnot K).doublePoints = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨s, t, hne, rfl, h⟩ := Canon.SingularKnot.mem_doublePoints.1 hp
  exact hne (K.coe_eq_of_curve_eq h.symm)

/-- The official orders of Vassiliev invariants are natural numbers.  For a negative integer `d`
only the zero function satisfies `Canon.IsVassiliev d`. -/
theorem isVassiliev_iff_eq_zero_of_neg {A : Type*} [AddCommGroup A] {d : ℤ} (hd : d < 0)
    (v : Canon.KnotType → A) : Canon.IsVassiliev d v ↔ v = 0 := by
  refine ⟨fun h => funext fun κ => ?_, ?_⟩
  · obtain ⟨K, rfl⟩ := Quotient.exists_rep κ
    have hempty : IsEmpty (singularKnotOfKnot K).doublePoints := by
      rw [doublePoints_singularKnotOfKnot]
      infer_instance
    have h1 := h (singularKnotOfKnot K) (hd.trans_le (Int.natCast_nonneg _)) (fun _ => K.type)
      fun ε => ⟨fun _ => K.curve, ⟨K.contDiff_curve.comp contDiff_snd, rfl, fun _ _ => ⟨K, rfl⟩,
        fun p => hempty.elim p⟩, K, rfl, rfl⟩
    change v K.type = 0
    simpa [Canon.SingularKnot.resolutionSum] using h1
  · rintro rfl S _ κ _
    simp [Canon.SingularKnot.resolutionSum]

end Published3.Links
