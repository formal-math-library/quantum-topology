/-
The weight series with a representation for every circle: the notion of the proofs and the official
one.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.Jacobi.SO3Colours.Series
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The weight series with a representation for every circle

`Jacobi.colouredSeries` is the weight series of the Lie algebra of the cross product with one
representation for every circle.  The official `ChordDiagram.lieWeightSeries` allows every Lie
algebra with an orthonormal basis, but has the same representation on all circles.

## Main results

* `Published2.Links.ColouredSeries.colouredSeries_eq`: for the cross product and equal matrices on
  all circles the two series are the same up to the unit in which chords are counted.
* `Published2.Links.ColouredSeries.lieWeightSeries_crossRep`: for a sum of representations the
  official series is the sum of those of the proofs over the colourings of the circles.
-/

noncomputable section

open Finset ChordDiagram Jacobi Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Cross.lieRing

namespace Published2.Links.ColouredSeries

variable {K : Type*} [Field K]

/-- Vectors with three coordinates form a Lie algebra under the cross product. -/
@[instance_reducible]
def crossLieAlgebra : LieAlgebra K (Fin 3 → K) where
  lie_smul c u v := map_smul (crossProduct u) c v

attribute [local instance] crossLieAlgebra

variable (K) in
/-- The scalar product of vectors with three coordinates. -/
def dotForm : LinearMap.BilinForm K (Fin 3 → K) :=
  dotProductBilin K K

/-- The scalar product is invariant for the cross product. -/
theorem lieInvariant_dotForm : (dotForm K).lieInvariant (Fin 3 → K) := by
  intro u v w
  change (u ⨯₃ v) ⬝ᵥ w = -(v ⬝ᵥ (u ⨯₃ w))
  rw [← dotProduct_neg, cross_anticomm, ← triple_product_permutation, dotProduct_comm]
  exact triple_product_permutation _ _ _

variable (K) in
/-- The negatives of the coordinate vectors. -/
def negBasis : Module.Basis (Fin 3) K (Fin 3 → K) :=
  (Pi.basisFun K (Fin 3)).map (LinearEquiv.neg K)

/-- The vectors of the basis. -/
theorem negBasis_apply (i : Fin 3) : negBasis K i = -Pi.single i 1 := by
  simp [negBasis]

/-- The negatives of the coordinate vectors are orthonormal. -/
theorem dotForm_negBasis (i j : Fin 3) :
    dotForm K (negBasis K i) (negBasis K j) = if i = j then 1 else 0 := by
  rw [negBasis_apply, negBasis_apply]
  change -Pi.single i 1 ⬝ᵥ -Pi.single j 1 = _
  simp [Pi.single_apply, eq_comm]

variable {J : Type} [Fintype J] [DecidableEq J] {n : J → ℕ}
  {X : ∀ j, Fin 3 → Matrix (Fin (n j)) (Fin (n j)) K} (hX : IsSpinFamily X)

include hX in
omit [Fintype J] [DecidableEq J] in
/-- The matrices of a spin family give a representation of the cross product. -/
theorem lie_sum_smul (u v : Fin 3 → K) (j : J) :
    -∑ a, (u ⨯₃ v) a • X j a =
      (-∑ a, u a • X j a) * (-∑ a, v a • X j a) - (-∑ a, v a • X j a) * (-∑ a, u a • X j a) := by
  have h : ∀ a b, X j a * X j b = X j b * X j a + ∑ e, epsilon K e b a • X j e :=
    fun a b => by rw [hX j a b]; abel
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  simp only [Fin.sum_univ_three, epsilon, show epsilonInt 0 1 0 = 0 by decide,
    show epsilonInt 1 1 0 = 0 by decide, show epsilonInt 2 1 0 = -1 by decide,
    show epsilonInt 0 2 0 = 0 by decide, show epsilonInt 1 2 0 = 1 by decide,
    show epsilonInt 2 2 0 = 0 by decide, show epsilonInt 0 2 1 = -1 by decide,
    show epsilonInt 1 2 1 = 0 by decide, show epsilonInt 2 2 1 = 0 by decide] at h01 h02 h12
  simp only [Fin.sum_univ_three, neg_mul_neg, add_mul, mul_add, smul_mul_smul_comm, h01, h02, h12,
    cross_apply]
  simp
  module

/-- The representation of the Lie algebra of the cross product on the sum of the spaces of a spin
family. -/
def crossRep : (Fin 3 → K) →ₗ⁅K⁆ Module.End K ((Σ j, Fin (n j)) → K) where
  toFun v := Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => -∑ a, v a • X j a)
  map_add' u v := by
    rw [← map_add, ← Matrix.blockDiagonal'_add]
    congr 2
    ext1 j
    simp [add_smul, sum_add_distrib, add_comm]
  map_smul' c v := by
    rw [RingHom.id_apply, ← map_smul, ← Matrix.blockDiagonal'_smul]
    congr 2
    ext1 j
    simp [mul_smul, smul_sum]
  map_lie' {u v} := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
    exact congrArg (fun M => Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' M))
      (funext fun j => lie_sum_smul hX u v j)

/-- The operator of a vector of the basis. -/
theorem crossRep_negBasis (a : Fin 3) :
    crossRep hX (negBasis K a) =
      Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => X j a) := by
  refine congrArg (fun M => Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' M)) (funext fun j => ?_)
  simp [negBasis_apply, Pi.single_apply]

/-- The trace of a product of operators is the sum of the traces in the summands. -/
theorem trace_prod_crossRep (l : List (Fin 3)) :
    LinearMap.trace K _ (l.map fun a => crossRep hX (negBasis K a)).prod =
      ∑ j, Matrix.trace (l.map (X j)).prod := by
  have hprod : (l.map fun a => crossRep hX (negBasis K a)).prod =
      Matrix.toLinAlgEquiv' (Matrix.blockDiagonal' fun j => (l.map (X j)).prod) := by
    induction l with
    | nil => exact ((congrArg _ Matrix.blockDiagonal'_one).trans (map_one _)).symm
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, crossRep_negBasis, ← map_mul,
        ← Matrix.blockDiagonal'_mul]
      simp only [List.map_cons, List.prod_cons]
  rw [hprod, show ∀ M : Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) K,
      LinearMap.trace K _ (Matrix.toLinAlgEquiv' M) = Matrix.trace M from Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply_eq]

variable {p : ℕ}

include hX in
omit [Fintype J] [DecidableEq J] in
/-- A choice of a representation of the family for every circle is a spin family. -/
theorem isSpinFamily_comp (κ : Fin p → J) : IsSpinFamily fun s => X (κ s) :=
  fun s => hX (κ s)

/-- The state sum of the sum of the representations, by colourings of the circles. -/
theorem lieStateSum_crossRep {w : Fin p → List ℕ} (hw : IsCode w) :
    lieStateSum (negBasis K) (crossRep hX) w = ∑ κ : Fin p → J, colouredChordWeight
      (isSpinFamily_comp hX κ) (ChordDiagram.Space.of K (OnCircles.mk w hw)) := by
  rw [lieStateSum_eq _ _ w rfl]
  simp only [colouredChordWeight_of _ hw rfl]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hop : ∀ c, (stateOps (negBasis K) (crossRep hX) w σ) c =
      ((w c).pmap (fun a ha => σ ⟨a, ha⟩) fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩)).map fun a => crossRep hX (negBasis K a) :=
    fun c => by
      rw [List.map_pmap, stateOps,
        ← List.pmap_eq_map (p := (· ∈ (flat w).toFinset)) (H := fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩))]
      exact List.pmap_congr_left _ fun a _ h _ => dif_pos h
  have hst : ∀ (κ : Fin p → J) c, stateMatrices (fun s => X (κ s)) w σ c =
      ((w c).pmap (fun a ha => σ ⟨a, ha⟩) fun a ha =>
        List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩)).map (X (κ c)) :=
    fun κ c => by
      rw [List.map_pmap, stateMatrices, ← List.pmap_eq_map (p := (· ∈ (flat w).toFinset))
        (H := fun a ha => List.mem_toFinset.2 (mem_flat.2 ⟨c, ha⟩))]
      exact List.pmap_congr_left _ fun a _ h _ => dif_pos h
  simp only [traceProd, hop, trace_prod_crossRep, hst, Fintype.prod_sum]

/-- The weight system of the sum of the representations, by colourings of the circles. -/
theorem lieWeightSystem_crossRep (y : ChordDiagram.Space K p) :
    lieWeightSystem (dotForm K) lieInvariant_dotForm (negBasis K) dotForm_negBasis (crossRep hX) p
      y = ∑ κ : Fin p → J, colouredChordWeight (isSpinFamily_comp hX κ) y := by
  rw [← LinearMap.sum_apply]
  refine DFunLike.congr_fun (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D =>
    LinearMap.ext_ring ?_)) y
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  refine (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul]
  refine (OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ _ u r)
    (fun u f _ hf => lieStateSum_map _ _ u f hf) hw).trans ((lieStateSum_crossRep hX hw).trans ?_)
  exact (LinearMap.sum_apply _ _ _).symm

/-- For a finite family of representations of the Lie algebra of the cross product, the official
weight series of their sum, with the unit in which chords are counted changed by `z`, is the sum of
the series of the proofs over all ways to give a representation of the family to every circle. -/
theorem lieWeightSeries_crossRep (z : K) (x : ChordDiagram.Space.Completed K p) :
    PowerSeries.rescale z (lieWeightSeries (dotForm K) lieInvariant_dotForm (negBasis K)
      dotForm_negBasis (crossRep hX) p x) =
      ∑ κ : Fin p → J, colouredSeries (isSpinFamily_comp hX κ) z x := by
  ext d
  rw [map_sum, PowerSeries.coeff_rescale]
  simp only [coeff_colouredSeries, ← mul_sum]
  refine congrArg (z ^ d * ·) ((PowerSeries.coeff_mk d fun d => lieWeightSystem (dotForm K)
    lieInvariant_dotForm (negBasis K) dotForm_negBasis (crossRep hX) p (x.term d)).trans ?_)
  exact lieWeightSystem_crossRep hX _

/-- For equal matrices on all circles the series of the proofs is the official weight series of the
Lie algebra of the cross product, with the unit in which chords are counted changed by `z`. -/
theorem colouredSeries_eq {k : ℕ} {Y : Fin 3 → Matrix (Fin k) (Fin k) K}
    (hY : IsSpinFamily (S := Unit) (d := fun _ => k) fun _ => Y) (z : K)
    (x : ChordDiagram.Space.Completed K p) :
    colouredSeries (isSpinFamily_comp hY fun _ => ()) z x =
      PowerSeries.rescale z (lieWeightSeries (dotForm K) lieInvariant_dotForm (negBasis K)
        dotForm_negBasis (crossRep hY) p x) := by
  rw [lieWeightSeries_crossRep, Fintype.sum_unique]

end Published2.Links.ColouredSeries

end
