/-
Regular functions and the Zariski topology on the group of invertible complex matrices: basic
lemmas.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.LinearAlgebraicGroup.Basic

/-!
# Regular functions and the Zariski topology on `GL n K`

The matrix entries, the determinant and its inverse are regular functions on `GL n K`.  Common
zero sets of regular functions are Zariski closed.  Over the complex numbers regular functions
are continuous, so the usual topology of `GL n ℂ` is finer than the Zariski topology, and a set
that is connected for the usual topology is connected for the Zariski topology.  The invertible
diagonal matrices form a closed and connected subset.
-/

open scoped Topology

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

section Field

variable (K : Type*) [Field K] [Infinite K]

/-- A matrix entry is a regular function. -/
theorem entry_mem_regularFunctions (i j : n) :
    (fun g : GL n K => (g : Matrix n n K) i j) ∈ regularFunctions n K :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

/-- The inverse of the determinant is a regular function. -/
theorem det_inv_mem_regularFunctions :
    (fun g : GL n K => ((g : Matrix n n K).det)⁻¹) ∈ regularFunctions n K :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- A constant function is regular. -/
theorem const_mem_regularFunctions (c : K) : (fun _ : GL n K => c) ∈ regularFunctions n K :=
  (regularFunctions n K).algebraMap_mem c

/-- The determinant is a regular function. -/
theorem det_mem_regularFunctions :
    (fun g : GL n K => (g : Matrix n n K).det) ∈ regularFunctions n K := by
  have h : (fun g : GL n K => (g : Matrix n n K).det) =
      ∑ σ : Equiv.Perm n, (fun _ : GL n K => ((Equiv.Perm.sign σ : ℤ) : K)) *
        ∏ i, fun g : GL n K => (g : Matrix n n K) (σ i) i := by
    funext g
    rw [Matrix.det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
  rw [h]
  exact sum_mem fun σ _ => mul_mem (const_mem_regularFunctions K _)
    (prod_mem fun i _ => entry_mem_regularFunctions K (σ i) i)

/-- The common zero set of a set of regular functions is closed in the Zariski topology. -/
theorem isClosed_zariskiTopology_setOf (S : Set (GL n K → K)) (hS : S ⊆ regularFunctions n K) :
    IsClosed[zariskiTopology n K] {g | ∀ f ∈ S, f g = 0} := by
  have h : {g : GL n K | ∀ f ∈ S, f g = 0} =
      AlgebraicSet.zeroLocus (regularFunctions n K) {f | (f : GL n K → K) ∈ S} := by
    ext g
    constructor
    · intro hg f hf
      exact hg _ hf
    · intro hg f hf
      exact hg ⟨f, hS hf⟩ hf
  rw [h]
  exact AlgebraicSet.isClosed_zeroLocus _ _

/-- The zero set of one regular function is closed in the Zariski topology. -/
theorem isClosed_zariskiTopology_setOf_eq_zero {f : GL n K → K} (hf : f ∈ regularFunctions n K) :
    IsClosed[zariskiTopology n K] {g | f g = 0} := by
  have h := isClosed_zariskiTopology_setOf K {f} (Set.singleton_subset_iff.mpr hf)
  simpa using h

end Field

/-- A regular function on `GL n ℂ` is continuous for the usual topology. -/
theorem continuous_of_mem_regularFunctions {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ) :
    Continuous f := by
  refine Algebra.adjoin_induction (p := fun f _ => Continuous f) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · exact Units.continuous_val.matrix_elem p.1 p.2
    · exact (Continuous.matrix_det Units.continuous_val).inv₀ fun g =>
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  · intro c
    exact continuous_const
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro f g _ _ hf hg
    exact hf.mul hg

/-- A set that is closed in the Zariski topology of `GL n ℂ` is closed for the usual topology. -/
theorem isClosed_of_isClosed_zariskiTopology {Z : Set (GL n ℂ)}
    (hZ : IsClosed[zariskiTopology n ℂ] Z) : IsClosed Z := by
  obtain ⟨S, rfl⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) Z).mp hZ
  have h : AlgebraicSet.zeroLocus (regularFunctions n ℂ) S =
      ⋂ f ∈ S, (f : GL n ℂ → ℂ) ⁻¹' {0} := by
    ext g
    simp [AlgebraicSet.zeroLocus]
  rw [h]
  exact isClosed_biInter fun f _ =>
    isClosed_singleton.preimage (continuous_of_mem_regularFunctions f.2)

/-- The usual topology of `GL n ℂ` is finer than the Zariski topology. -/
theorem le_zariskiTopology :
    (Units.instTopologicalSpaceUnits : TopologicalSpace (GL n ℂ)) ≤ zariskiTopology n ℂ := by
  intro U hU
  have hc : IsClosed[zariskiTopology n ℂ] Uᶜ := (@isClosed_compl_iff _ (zariskiTopology n ℂ) U).mpr hU
  exact isClosed_compl_iff.mp (isClosed_of_isClosed_zariskiTopology hc)

/-- A set that is preconnected for the usual topology of `GL n ℂ` is preconnected for the
Zariski topology. -/
theorem isPreconnected_zariskiTopology {s : Set (GL n ℂ)} (hs : IsPreconnected s) :
    @IsPreconnected _ (zariskiTopology n ℂ) s := by
  have hc : @Continuous _ _ Units.instTopologicalSpaceUnits (zariskiTopology n ℂ)
      (id : GL n ℂ → GL n ℂ) := continuous_id_of_le le_zariskiTopology
  have h := @IsPreconnected.image _ _ Units.instTopologicalSpaceUnits (zariskiTopology n ℂ) s hs id
    (@Continuous.continuousOn _ _ Units.instTopologicalSpaceUnits (zariskiTopology n ℂ) id s hc)
  simpa using h

/-- A set that is connected for the usual topology of `GL n ℂ` is connected for the Zariski
topology. -/
theorem isConnected_zariskiTopology {s : Set (GL n ℂ)} (hs : IsConnected s) :
    @IsConnected _ (zariskiTopology n ℂ) s :=
  ⟨hs.1, isPreconnected_zariskiTopology hs.2⟩

/-- The invertible diagonal matrix with given invertible diagonal entries. -/
noncomputable def diagonalUnit (d : n → ℂˣ) : GL n ℂ where
  val := Matrix.diagonal fun i => (d i : ℂ)
  inv := Matrix.diagonal fun i => ((d i)⁻¹ : ℂˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

/-- The diagonal matrix depends continuously on its diagonal entries. -/
theorem continuous_diagonalUnit : Continuous (diagonalUnit : (n → ℂˣ) → GL n ℂ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i))
  · exact Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_val.comp (continuous_inv.comp (continuous_apply i)))

/-- Every invertible diagonal matrix is given by its diagonal entries, which are invertible. -/
theorem range_diagonalUnit :
    Set.range (diagonalUnit : (n → ℂˣ) → GL n ℂ) = {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} := by
  ext g
  constructor
  · rintro ⟨d, rfl⟩
    exact Matrix.isDiag_diagonal _
  · intro hg
    have hdet : ∏ i, (g : Matrix n n ℂ) i i ≠ 0 := by
      have h := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
      rwa [← hg.diagonal_diag, Matrix.det_diagonal] at h
    have hne : ∀ i, (g : Matrix n n ℂ) i i ≠ 0 := fun i =>
      (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)
    refine ⟨fun i => Units.mk0 _ (hne i), Units.ext ?_⟩
    change Matrix.diagonal (fun i => (g : Matrix n n ℂ) i i) = g
    exact hg.diagonal_diag

/-- The invertible diagonal matrices form a connected subset of `GL n ℂ` for the usual
topology. -/
theorem isConnected_setOf_isDiag : IsConnected {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} := by
  rw [← range_diagonalUnit]
  exact isConnected_range continuous_diagonalUnit


/-- The invertible diagonal matrices form a Zariski closed subset of `GL n ℂ`. -/
theorem isClosed_zariskiTopology_setOf_isDiag :
    IsClosed[zariskiTopology n ℂ] {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} := by
  have h : {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} =
      {g | ∀ f ∈ {f : GL n ℂ → ℂ | ∃ i j, i ≠ j ∧ f = fun g : GL n ℂ => (g : Matrix n n ℂ) i j},
        f g = 0} := by
    ext g
    constructor
    · rintro hg f ⟨i, j, hij, rfl⟩
      exact hg hij
    · intro hg i j hij
      exact hg _ ⟨i, j, hij, rfl⟩
  rw [h]
  refine isClosed_zariskiTopology_setOf ℂ _ ?_
  rintro f ⟨i, j, _, rfl⟩
  exact entry_mem_regularFunctions ℂ i j

/-- The invertible diagonal matrices form a connected subset of `GL n ℂ` for the Zariski
topology. -/
theorem isConnected_zariskiTopology_setOf_isDiag :
    @IsConnected _ (zariskiTopology n ℂ) {g : GL n ℂ | (g : Matrix n n ℂ).IsDiag} :=
  isConnected_zariskiTopology isConnected_setOf_isDiag

end LinearAlgebraicGroup
