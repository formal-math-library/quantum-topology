/-
The complex structure of a vector field over an orbifold which is the three-sphere.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.SingularForms.OfSection
import Canon.Lemmas.FurtherProofs.SingularForms.Stars

/-!
# The complex structure of a vector field over the orbifold

The trajectories of singular connections are oriented with the complex structure which a vector
field on the complement of the link gives to the pairs of a function and a one-form.  Over the
orbifold this is the product with the self-dual two-form of the field.

## Main definition

* `FurtherProofs.Orbifold.readField`: the field as a one-form in the orthonormal frame.

## Main result

* `FurtherProofs.Orbifold.IsSphere.imaginaryPair_imaginaryProduct`: the complex structure.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton
open FurtherProofs.InstantonKnot (ImaginaryForm fieldForm imaginaryPair imaginaryProduct
  productMatrix readForm readPair symbolMatrix toForm_imaginaryProduct)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The vector field with the components `v` in the left-invariant frame as a one-form in the
orthonormal frame of an orbifold which is the three-sphere. -/
def readField {X : Type*} (G R : Gram) (r : X → ℍ[ℝ]) (v : Fin 3 → ℍ[ℝ] → ℝ) (x : X) :
    PiLp 2 fun _ : Fin 3 => ℝ :=
  WithLp.toLp 2 fun i => ∑ a, R (r x) i a * ∑ d, G (r x) a d * v d (r x)

/-- The product with the self-dual two-form of a one-form on the slice, in terms of pairs. -/
private theorem coe_imaginaryPair_imaginaryProduct (z : PiLp 2 fun _ : Fin 3 => ℝ)
    (a : ImaginaryForm 4) : (imaginaryPair (imaginaryProduct (fieldForm z) a)).1 =
      WithLp.toLp 2 (-∑ i, z i • (imaginaryPair a).1.snd i, WithLp.toLp 2 fun i =>
        z i • (imaginaryPair a).1.fst + (z (i + 1) • (imaginaryPair a).1.snd (i + 2) -
          z (i + 2) • (imaginaryPair a).1.snd (i + 1))) := by
  have h (i : Fin 4) : InstantonKnot.toForm (imaginaryProduct (fieldForm z) a) i =
      ∑ k, productMatrix (fieldForm z) i k • InstantonKnot.toForm a k := by
    rw [toForm_imaginaryProduct]
    rfl
  have e0 : fieldForm z 0 = 0 := rfl
  have e1 : fieldForm z 1 = z 0 := rfl
  have e2 : fieldForm z 2 = z 1 := rfl
  have e3 : fieldForm z 3 = z 2 := rfl
  refine WithLp.ofLp_injective 2 (Prod.ext ((h 0).trans ?_) (PiLp.ext fun i => (h i.succ).trans ?_))
  · change _ = -∑ i, z i • InstantonKnot.toForm a i.succ
    simp [productMatrix, symbolMatrix, e0, e1, e2, e3, Fin.sum_univ_four, Fin.sum_univ_three]
    abel
  · change _ = z i • InstantonKnot.toForm a 0 + (z (i + 1) • InstantonKnot.toForm a (i + 2).succ -
      z (i + 2) • InstantonKnot.toForm a (i + 1).succ)
    fin_cases i <;>
      simp [productMatrix, symbolMatrix, e0, e1, e2, e3, Fin.sum_univ_four] <;>
      abel

/-- The two-form which is the product of two one-forms, in two combinations of their components. -/
private theorem sum_smul_sum_sub (r s g : Fin 3 → ℝ) (u : Fin 3 → ℍ[ℝ]) :
    (∑ a, r a * g a) • (∑ a, s a • u a) - (∑ a, s a * g a) • (∑ a, r a • u a) =
      ∑ d, (r (d + 1) * s (d + 2) - r (d + 2) * s (d + 1)) •
        (g (d + 1) • u (d + 2) - g (d + 2) • u (d + 1)) := by
  simp only [Fin.sum_univ_three]
  simp
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {r : X → ℍ[ℝ]}

/-- **The complex structure of a vector field** over the orbifold. -/
theorem IsSphere.imaginaryPair_imaginaryProduct (h : IsSphere V G A₀ R F r)
    {w : Fin 3 → ℍ[ℝ] → ℝ} {u : Pair} {x : X} (hx : r x ∈ V) {a : ImaginaryForm 4}
    (ha : (imaginaryPair a).1 = readPair R r u x) :
    (imaginaryPair (imaginaryProduct (fieldForm (readField G R r w x)) a)).1 =
      readPair R r (complexStructure G w u) x := by
  have hy : r (proj (lift (I := I) x)) ∈ V := by rwa [proj_lift]
  have hR := h.isReading.mul_mul_transpose hy
  rw [proj_lift] at hR
  have h1 (β : Form) (i : Fin 3) := h.isReading.readForm_starTwo β hy i
  simp only [readForm, Function.comp_apply, proj_lift] at h1
  rw [coe_imaginaryPair_imaginaryProduct, ha]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · change -∑ i, (∑ a, R (r x) i a * ∑ d, G (r x) a d * w d (r x)) •
      ∑ a, R (r x) i a • u.2 a (r x) = -∑ a, w a (r x) • u.2 a (r x)
    have h2 (b : Fin 3) : ∑ i, R (r x) i b * ∑ a, R (r x) i a * ∑ d, G (r x) a d * w d (r x) =
        w b (r x) := by
      have h3 : (R (r x))ᵀ *ᵥ (R (r x) *ᵥ (G (r x) *ᵥ fun d => w d (r x))) =
          fun d => w d (r x) := by
        rw [Matrix.mulVec_mulVec _ (R (r x)), Matrix.mulVec_mulVec, mul_eq_one_comm.1 hR,
          Matrix.one_mulVec]
      exact congrFun h3 b
    refine congrArg Neg.neg (Eq.trans ?_ (Finset.sum_congr rfl fun b _ =>
      congrArg (· • u.2 b (r x)) (h2 b)))
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · change (∑ a, R (r x) i a * ∑ d, G (r x) a d * w d (r x)) • u.1 (r x) +
      ((∑ a, R (r x) (i + 1) a * ∑ d, G (r x) a d * w d (r x)) •
        (∑ a, R (r x) (i + 2) a • u.2 a (r x)) -
      (∑ a, R (r x) (i + 2) a * ∑ d, G (r x) a d * w d (r x)) •
        (∑ a, R (r x) (i + 1) a • u.2 a (r x))) =
      ∑ a, R (r x) i a • ((∑ d, G (r x) a d * w d (r x)) • u.1 (r x) +
        starTwo G (fun c y => (∑ d, G y (c + 1) d * w d y) • u.2 (c + 2) y -
          (∑ d, G y (c + 2) d * w d y) • u.2 (c + 1) y) a (r x))
    simp only [smul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ((sum_smul_sum_sub _ _ _ _).trans (h1 (fun c y =>
      (∑ d, G y (c + 1) d * w d y) • u.2 (c + 2) y -
        (∑ d, G y (c + 2) d * w d y) • u.2 (c + 1) y) i).symm)
    exact (Finset.sum_smul).trans (Finset.sum_congr rfl fun _ _ => mul_smul _ _ _)

end FurtherProofs.Orbifold
