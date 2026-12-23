/-
Homogeneous coordinates of the moduli space in which Hitchin's tensor is polynomial.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction

/-!
# Hitchin frames

Over an open set of the coordinate space of Teichmüller space let the moduli space have homogeneous
coordinates `Z y` that depend smoothly on the point `y`, in which the twists act by constant
matrices and the tensors of the variations of the complex structure are quadratic polynomials
`q y i a b`.  From such frames Hitchin's connection is constructed in closed form.

## Main definitions

* `FurtherTheory.Faithful.IsFrameCovector`: the differential of a function on the moduli space in
  homogeneous coordinates.
* `FurtherTheory.Faithful.IsMovingFrame`: homogeneous coordinates that depend on the point of
  Teichmüller space.
* `FurtherTheory.Faithful.IsHitchinFrame`
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n}

/-- The numbers `β a` are the derivatives of type `(1, 0)`, in the homogeneous coordinates `Z`, of
the functions on the moduli space with differential `ω(X, ·)` below `p`, for the complex structure
`J`. -/
structure IsFrameCovector (Q : QuantumModuli g n d) (Z : Q.Total → Fin m → ℂ) (p : IrrTotal Q)
    (J : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) (β : Fin m → ℂ) : Prop where
  apply_self : β ⬝ᵥ Z p.1 = 0
  apply_mfderiv : ∀ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
    β ⬝ᵥ (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z p.1) p v) :
      Fin m → ℂ) = ((Q.curvatureForm (Q.projIrr p) X (Q.dproj p v) : ℂ) -
        Complex.I * Q.curvatureForm (Q.projIrr p) X (J (Q.dproj p v))) / 2

/-- Over the open set `W` of the coordinate space of Teichmüller space the sections `Z y` are
homogeneous coordinates of the moduli space for the complex structure of `y`, smooth in `y`, in
which the holomorphic sections of the powers of the line bundle are the homogeneous polynomials. -/
structure IsMovingFrame (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (W : Set (EuclideanSpace ℝ (Fin N)))
    (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ) : Prop where
  isOpen : IsOpen W
  continuousOn_frame :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) × Q.Total => Z x.1 x.2) (W ×ˢ Set.univ)
  contMDiffOn_frame :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => Z x.1 x.2.1) (W ×ˢ Set.univ)
  hasContinuousExtension : ∀ y ∈ W, ∀ i a, HasContinuousExtension (fun p : IrrTotal Q => p.1)
    fun p => deriv (fun t : ℝ => Z (y + t • EuclideanSpace.single i 1) p.1 a) 0
  ne_zero : ∀ y ∈ W, ∀ p, Z y p ≠ 0
  mem_verlindeFibre : ∀ y ∈ W, ∀ a, (fun p : IrrTotal Q => Z y p.1 a) ∈
    Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)
  proj_eq : ∀ y ∈ W, ∀ p p' (a : ℂ), Z y p' = a • Z y p → Q.proj p' = Q.proj p
  dproj_eq_zero : ∀ y ∈ W, ∀ (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (a : ℂ), (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) = a • Z y p.1 → Q.dproj p v = 0
  exists_isHomogeneous : ∀ y ∈ W, ∀ k : ℕ+,
    ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y),
      ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k ∧
        ∀ p : IrrTotal Q, s p = MvPolynomial.eval (Z y p.1) P

/-- The coordinates of one point are continuous. -/
theorem IsMovingFrame.continuous_frame {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
    {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
    (hZ : IsMovingFrame Q C W Z) (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ W) : Continuous (Z y) :=
  hZ.continuousOn_frame.comp_continuous (Continuous.prodMk_right y) fun _ => ⟨hy, Set.mem_univ _⟩

/-- Homogeneous coordinates of the moduli space, smooth in the point `y` of `W`, in which the tensor
of the variation of the complex structure in the `i`-th direction is given by the quadratic
polynomials `q y i a b` without divergence, and the twists act by matrices that do not depend on
`y`. -/
structure IsHitchinFrame (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (W : Set (EuclideanSpace ℝ (Fin N)))
    (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
    (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ) : Prop
    extends IsMovingFrame Q C W Z where
  isHomogeneous_tensor : ∀ y ∈ W, ∀ i a b, (q y i a b).IsHomogeneous 2
  contDiffOn_coeff : ∀ i a b e, ContDiffOn ℝ ∞ (fun y => (q y i a b).coeff e) W
  tensor_symm : ∀ y ∈ W, ∀ i a b, q y i a b = q y i b a
  divergence_tensor : ∀ y ∈ W, ∀ i b, ∑ a, MvPolynomial.pderiv a (q y i a b) = 0
  sum_tensor : ∀ y ∈ W, ∀ i (p : IrrTotal Q) (X : EuclideanSpace ℝ (Fin (moduliDim g n)))
    (β : Fin m → ℂ), IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X β →
    ∑ a, ∑ b, MvPolynomial.eval (Z y p.1) (q y i a b) * β a * β b =
      hitchinTensorValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
        (coordVariation Q C y i (Q.projIrr p)) X / 2
  exists_twistMatrix : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
    ∃ A : Matrix (Fin m) (Fin m) ℂ, (∀ y ∈ W, ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p) ∧
      ∀ y ∈ W, ∀ i a b z, MvPolynomial.eval (A *ᵥ z) (q y i a b) =
        ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval z (q y i a' b')

end FurtherTheory.Faithful

end
