import Canon.Lemmas.Jacobi.SO3Colours.Basic
import Canon.Lemmas.Jacobi.TensorColours.DirectSum
import Canon.Lemmas.Jacobi.TensorColours.Series
import Canon.Lemmas.Links2.Proofs.ChordDiagram.TensorWeight

/-!
# The weight system of a structure tensor and the weight system of a Lie algebra

The proofs form a weight system from an alternating tensor with the Jacobi identity and from
matrices for every circle whose commutators are given by the tensor.  An orthonormal basis of a Lie
algebra for an invariant form gives such a tensor, and a representation with a basis gives such
matrices.  For these data the weight system of the proofs is the official
`ChordDiagram.lieWeightSystem`; its series at the scale `z` is the official series with `h` replaced
by `z h`.  With several representations the official weight system of their sum is the sum of the
weight systems of the proofs over the choices of one representation for every circle.
-/

noncomputable section

namespace Published3.Links.LieWeightSystem

open ChordDiagram Jacobi Published2.Links.TensorWeight

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

/-- The value of the official weight system on the class of a Gauss code is its state sum. -/
theorem lieWeightSystem_mk {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V)
    {m : ℕ} {w : Fin m → List ℕ} (hw : IsCode w) :
    lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk w hw)) = lieStateSum b ρ w := by
  refine (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul]
  exact OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ _ u r)
    (fun u f _ hf => lieStateSum_map _ _ u f hf) hw

/-- Two functionals on chord diagrams with the same values on Gauss codes are equal. -/
theorem space_ext {m : ℕ} {f g : Space K m →ₗ[K] K}
    (h : ∀ (w : Fin m → List ℕ) (hw : IsCode w),
      f (Space.of K (OnCircles.mk w hw)) = g (Space.of K (OnCircles.mk w hw))) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  exact h w hw

section OneRepresentation

variable {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) {N : Type*}
  [Fintype N] [DecidableEq N] (v : Module.Basis N K V) {m : ℕ}
  {f : ι → ι → ι → K} (hf : IsStructureTensor f)
  (hX : IsTensorFamily f fun (_ : Fin m) i => LinearMap.toMatrixAlgEquiv v (ρ (b i)))

/-- **The weight system on chord diagrams.** With the matrices of one representation on all circles
the weight system of the proofs is the official one. -/
theorem tensorChordWeight_eq_lieWeightSystem :
    tensorChordWeight hf hX = lieWeightSystem B hB b hb ρ m :=
  (space_ext fun _ hw => (tensorChordWeight_of hf hX hw rfl).trans
    (tensorChordWeight_of _ _ hw rfl).symm).trans (lieWeightSystem_eq hB hb v ρ m).symm

/-- **The weight system on Jacobi diagrams.** With the matrices of one representation on all circles
the functional of the proofs on Jacobi diagrams takes the value of the official weight system at
every chord diagram. -/
theorem tensorCircleWeight_codeTangle {w : Fin m → List ℕ} (hw : IsCode w) :
    tensorCircleWeight hf hX (TangleSpace.of K _ (codeTangle w hw)) =
      lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk w hw)) := by
  rw [← tensorChordWeight_eq_lieWeightSystem B hB b hb ρ v hf hX]
  refine Eq.trans ?_ (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).symm
  rw [one_smul, lift_tensorCodeWeight_mk]

end OneRepresentation

/-- The weight system of the proofs for the cross product is that of its structure tensor. -/
theorem colouredChordWeight_eq_tensorChordWeight {d m : ℕ}
    {X : Fin m → Fin 3 → Matrix (Fin d) (Fin d) K} (hX : IsSpinFamily X) :
    colouredChordWeight hX = tensorChordWeight (isStructureTensor_epsilon K) hX :=
  space_ext fun _ hw =>
    (colouredChordWeight_of hX hw rfl).trans (tensorChordWeight_of _ _ hw rfl).symm

/-- **The cross product.** If the brackets of an orthonormal basis of three elements are those of
the cross product, and the matrices on all circles are those of one representation, the weight
system of the proofs for the cross product is the official one. -/
theorem colouredChordWeight_eq_lieWeightSystem (b : Module.Basis (Fin 3) K L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) {d m : ℕ} (v : Module.Basis (Fin d) K V)
    (hε : lieTensor B b = epsilon K) :
    ∃ hX : IsSpinFamily fun (_ : Fin m) i => LinearMap.toMatrixAlgEquiv v (ρ (b i)),
      colouredChordWeight hX = lieWeightSystem B hB b hb ρ m := by
  have hX := isTensorFamily_toMatrix hb v ρ (S := Fin m)
  rw [hε] at hX
  exact ⟨hX, (colouredChordWeight_eq_tensorChordWeight hX).trans
    (tensorChordWeight_eq_lieWeightSystem B hB b hb ρ v _ hX)⟩

/-- **Several representations.** The official weight system of a sum of representations is the sum
of the weight systems of the proofs over the choices of one representation for every circle. -/
theorem lieWeightSystem_blockRep {J : Type*} [Fintype J] [DecidableEq J] {N : J → Type*}
    [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)] (ρ : ∀ j, L →ₗ⁅K⁆ Matrix (N j) (N j) K) (m : ℕ) :
    lieWeightSystem B hB b hb (blockRep ρ) m = ∑ κ : Fin m → J,
      tensorChordWeight (isStructureTensor_lieTensor hB hb)
        (isTensorFamily_of_lie ρ b κ (sum_lieTensor_smul hb)) := by
  refine space_ext fun w hw => ?_
  rw [lieWeightSystem_mk, lieStateSum_eq _ _ _ rfl, LinearMap.sum_apply]
  simp only [tensorChordWeight_eq_sum_blockRep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Eq.trans (Finset.prod_congr rfl fun c _ => ?_) (Fintype.prod_sum fun c j =>
    LinearMap.trace K _ (blockProjection j * (stateOps b (blockRep ρ) w σ c).prod))
  rw [← map_sum, ← Finset.sum_mul, completeOrthogonalIdempotents_blockProjection.complete, one_mul]

/-- **The series.** Over a field the series of the proofs at the scale `z` is the official weight
series with `h` replaced by `z h`; at the scale `1` it is the official series. -/
theorem tensorSeries_eq_rescale {K : Type*} [Field K] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
    (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {V : Type*} [AddCommGroup V] [Module K V] (ρ : L →ₗ⁅K⁆ Module.End K V) {N : Type*}
    [Fintype N] [DecidableEq N] (v : Module.Basis N K V) {m : ℕ} {f : ι → ι → ι → K}
    (hf : IsStructureTensor f) (hX : IsTensorFamily f fun (_ : Fin m) i => LinearMap.toMatrixAlgEquiv v (ρ (b i))) (z : K)
    (x : Space.Completed K m) :
    tensorSeries hf hX z x = PowerSeries.rescale z (lieWeightSeries B hB b hb ρ m x) := by
  ext n
  rw [coeff_tensorSeries, tensorChordWeight_eq_lieWeightSystem B hB b hb ρ v hf hX,
    PowerSeries.coeff_rescale]
  exact congrArg _ (PowerSeries.coeff_mk n fun d => lieWeightSystem B hB b hb ρ m (x.term d)).symm

end Published3.Links.LieWeightSystem
