/-
The relations of coloured marked points act by zero.
-/
import Canon.Lemmas.FurtherNotions.MarkedPoints.Relations
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OperatorMap
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointAlgebra
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingPoint

/-!
# The relations of coloured marked points act by zero

The skein algebra of a closed surface without the centres of the intervals of banded points acts on
the vector space of the surface with these points.  A small loop round a centre acts by the scalar
of the colour, so the relations of the marked points act by zero.

## Main results

* `FurtherNotions.PointAction.markedMap_mul`: the action is multiplicative.
* `FurtherNotions.PointAction.markedMap_pointClass`: a small loop round a centre acts by a scalar.
* `FurtherNotions.PointAction.span_markedPointRelators_le_ker`: the relations act by zero.
-/

open scoped Manifold ContDiff
open BordismB Function Metric Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumRep (punctured)

variable {S : ExtendedSurface} (P : BandedPoints S) {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : orderOf A = 2 * p)

/-- The empty link acts as the identity. -/
theorem markedMap_one : markedMap P hp hA (1 : SkeinAlgebra (S.surface.orientation.restrictOpens
    (punctured (markedPoints P))) ℂ A) = 1 := by
  have h : offEquiv P A (1 : SkeinAlgebra (S.surface.orientation.restrictOpens
      (punctured (intervalSet P))) ℂ A) = (1 : SkeinAlgebra
        (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A) :=
    SkeinModule.map_prodMap_id_one (contMDiff_inclusion _) (inclusion_injective _)
      (SkeinModule.preserves_inclusion _ _)
  rw [← h, markedMap_offEquiv, pointMap_one]

/-- **The skein algebra acts**: products of skeins of the thickened surface without the centres act
by composites. -/
theorem markedMap_mul
    (x y : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A) :
    markedMap P hp hA (x * y) = markedMap P hp hA x * markedMap P hp hA y := by
  obtain ⟨x, rfl⟩ := (offEquiv P A).surjective x
  obtain ⟨y, rfl⟩ := (offEquiv P A).surjective y
  have h : offEquiv P A (x * y : SkeinAlgebra (S.surface.orientation.restrictOpens
      (punctured (intervalSet P))) ℂ A) = (offEquiv P A x * offEquiv P A y : SkeinAlgebra
        (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A) :=
    SkeinModule.map_prodMap_id_mul (contMDiff_inclusion _) (inclusion_injective _)
      (SkeinModule.preserves_inclusion _ _) x y
  rw [← h, markedMap_offEquiv, markedMap_offEquiv, markedMap_offEquiv, pointMap_mul]

/-- The value `A² + A⁻²` of a parameter of the quantum invariants vanishes at most for `p = 4`. -/
theorem sq_add_inv_sq_ne_zero {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (h4 : p ≠ 4) : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
  have h1 : (A : ℂ) ^ 4 = -1 := by
    have := congrArg (fun z => (A : ℂ) ^ 2 * z) h
    simp only [mul_add, ← mul_pow, Units.mul_inv, one_pow, mul_zero] at this
    linear_combination this
  have h2 : A ^ 8 = 1 := Units.ext (by push_cast; linear_combination ((A : ℂ) ^ 4 - 1) * h1)
  have h3 := Nat.le_of_dvd (by norm_num) (hA ▸ orderOf_dvd_of_pow_eq_one h2)
  obtain rfl : p = 3 := by omega
  have := hA ▸ orderOf_dvd_of_pow_eq_one h2
  omega

variable {P}

/-- **A small loop round the centre of a banded point** acts by the scalar of the colour. -/
theorem markedMap_pointClass {g : ℕ} (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (i : Fin P.count) (hi : p = 4 → P.colour i ≤ 1) :
    markedMap P hp hA (MarkedPoints.pointClass S.surface.orientation A (markedPoints P)
      (P.interval i 0)) = QuantumRep.peripheralValue (A : ℂ) (P.colour i) • 1 := by
  obtain ⟨e, K, he, hK, hv⟩ := exists_ring hp hA P i
    (or_iff_not_imp_right.2 fun h => hi (by_contra fun h4 => h (sq_add_inv_sq_ne_zero hp hA h4)))
  obtain ⟨hι, hιi, hιo⟩ := offInclusion_embedding P
  let K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ) :=
    K.map (offInclusion P)
  have hK' : QuantumRep.shadow K' = (e '' sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [← hK, QuantumRep.shadow, FramedLink.coe_map hι hιi hιo K, image_image]
    rfl
  rw [← MarkedPoints.mk_eq_pointClass _ A hS (finite_markedPoints P) he hK', ← hv,
    ← markedMap_offEquiv]
  exact congrArg _ (SkeinModule.map_mk hι hιi hιo K).symm

/-- **The relations of the coloured marked points act by zero.** -/
theorem span_markedPointRelators_le_ker {g : ℕ} (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (h4 : p = 4 → ∀ i, P.colour i ≤ 1) {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i) :
    Submodule.span ℂ (QuantumRep.markedPointRelators (markedOrientation P) A d) ≤
      LinearMap.ker (markedMap P hp hA) := by
  rw [MarkedPoints.span_markedPointRelators _ A hS (finite_markedPoints P)]
  refine iSup₂_le fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, markedMap_mul, map_sub,
    markedMap_pointClass hp hA hS i fun h => h4 h i, Algebra.algebraMap_eq_smul_one, map_smul,
    markedMap_one, hd, sub_self, zero_mul]

end FurtherNotions.PointAction
