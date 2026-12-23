/-
Maps with a matrix between colourings, and maps that commute with outer steps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# Matrices and shifts of maps of state spaces

A map of state spaces of webs with integral lattices is given by a matrix between the colourings,
so identities of matrices are identities of maps.  Maps over a choice of states elsewhere that
commute with the steps there and shift the degree by a known amount are closed under composites,
sums and symmetric scalars.

* `GlFoam.HasColourBlock`: a map given by a matrix between colourings.
* `GlFoam.IsShiftedFamily`: maps over outer choices that commute with their steps and shift.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open MvPolynomial (rename)

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- A vector of the lattice, read on the colourings. -/
noncomputable def colourRowOf (x : colourLattice N Γ) :
    {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ) :=
  fun γ => x.1 γ.1

/-- The vector is fixed by its values on the colourings. -/
theorem colourRowOf_injective : Function.Injective (colourRowOf (N := N) (Γ := Γ)) := by
  classical
  intro x y h
  refine Subtype.ext (funext fun γ => ?_)
  by_cases hγ : Γ.IsColouring γ
  · exact congrFun h ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  · rw [eq_zero_of_mem_colourLattice x.2 hγ, eq_zero_of_mem_colourLattice y.2 hγ]

/-- The map multiplies the rows on the colourings by the matrix. -/
def HasColourBlock (φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')
    (M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ))) : Prop :=
  ∀ x : colourLattice N Γ, ∃ y : colourLattice N Γ',
    φ (classOfVector N Γ x) = classOfVector N Γ' y ∧
    colourRowOf y = Matrix.vecMul (colourRowOf x) M

namespace HasColourBlock

variable {φ ψ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
  {χ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ''}
  {M M₁ : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
    (FractionRing (MvPolynomial (Fin N) ℤ))}
  {M' : Matrix {γ // γ ∈ Γ'.colourings N} {γ // γ ∈ Γ''.colourings N}
    (FractionRing (MvPolynomial (Fin N) ℤ))}

/-- **One matrix, one map.** -/
theorem unique (h : HasColourBlock φ M) (h' : HasColourBlock ψ M) : φ = ψ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, rfl⟩ := classOfVector_surjective a
  obtain ⟨y, hy, ey⟩ := h x
  obtain ⟨z, hz, ez⟩ := h' x
  rw [hy, hz, colourRowOf_injective (ey.trans ez.symm)]

/-- The map of a composite has the product. -/
theorem comp (h : HasColourBlock φ M) (h' : HasColourBlock χ M') :
    HasColourBlock (χ.comp φ) (M * M') := fun x => by
  obtain ⟨y, hy, ey⟩ := h x
  obtain ⟨z, hz, ez⟩ := h' y
  exact ⟨z, by rw [LinearMap.comp_apply, hy, hz], by rw [ez, ey, Matrix.vecMul_vecMul]⟩

/-- The zero map has the zero matrix. -/
theorem zero : HasColourBlock (0 : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') 0 :=
  fun x => ⟨0, by simp, by
    rw [Matrix.vecMul_zero]
    rfl⟩

/-- A sum of maps has the sum of the matrices. -/
theorem add (h : HasColourBlock φ M) (h' : HasColourBlock ψ M₁) :
    HasColourBlock (φ + ψ) (M + M₁) := fun x => by
  obtain ⟨y, hy, ey⟩ := h x
  obtain ⟨z, hz, ez⟩ := h' x
  refine ⟨y + z, by rw [LinearMap.add_apply, hy, hz, map_add], ?_⟩
  rw [Matrix.vecMul_add, ← ey, ← ez]
  rfl

/-- A difference of maps has the difference of the matrices. -/
theorem sub (h : HasColourBlock φ M) (h' : HasColourBlock ψ M₁) :
    HasColourBlock (φ - ψ) (M - M₁) := fun x => by
  obtain ⟨y, hy, ey⟩ := h x
  obtain ⟨z, hz, ez⟩ := h' x
  refine ⟨y - z, by rw [LinearMap.sub_apply, hy, hz, map_sub], ?_⟩
  rw [Matrix.vecMul_sub, ← ey, ← ez]
  rfl

/-- A finite sum of maps has the sum of the matrices. -/
theorem sum {ι : Type*} (s : Finset ι)
    {φ : ι → (StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')}
    {M : ι → Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h : ∀ i ∈ s, HasColourBlock (φ i) (M i)) :
    HasColourBlock (∑ i ∈ s, φ i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A multiple by a symmetric polynomial has the multiple of the matrix. -/
theorem smul (p : SymPoly N ℤ) (h : HasColourBlock φ M) :
    HasColourBlock (p • φ)
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p.1 • M) :=
    fun x => by
  obtain ⟨y, hy, ey⟩ := h x
  refine ⟨p • y, by rw [LinearMap.smul_apply, hy, map_smul], ?_⟩
  rw [Matrix.vecMul_smul, ← ey]
  funext γ
  exact Algebra.smul_def p _

/-- The identity has the identity matrix. -/
theorem id : HasColourBlock (LinearMap.id : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) 1 :=
  fun x => ⟨x, rfl, (Matrix.vecMul_one _).symm⟩

/-- A power of a map has the power of its matrix. -/
theorem pow {φ : Module.End (SymPoly N ℤ) (StateSpace N ℤ Γ)}
    {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ))} (h : HasColourBlock φ M) :
    ∀ n : ℕ, HasColourBlock (φ ^ n) (M ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact id
  | n + 1 => by
    rw [pow_succ, pow_succ', Module.End.mul_eq_comp]
    exact h.comp (pow h n)

end HasColourBlock

/-- The map of a slab foam has the block of its colour matrix. -/
theorem SlabFoam.hasColourBlock_map (W : SlabFoam Γ Γ') (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') :
    HasColourBlock (W.map hΓ hΓ') (colourBlock (colourMatrix N W)) := fun x => by
  classical
  refine ⟨_, W.map_classOfVector hΓ hΓ' x, funext fun γ' => ?_⟩
  exact sum_labelling_eq_sum_colourings (N := N)
    (fun γ => x.1 γ * colourMatrix N W γ γ'.1)
    fun γ hγ => by rw [eq_zero_of_mem_colourLattice x.2 hγ, zero_mul]

section Shifted

variable {O : Type} {X Y Z : O → PlaneWeb}
  {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}

/-- Maps over outer choices that commute with the steps there and shift the degree by `d`. -/
def IsShiftedFamily (stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o'))
    (stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')) (d : ℤ)
    (φ : ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)) : Prop :=
  (∀ o j x, x ∈ StateSpace.part N ℤ (X o) j → φ o x ∈ StateSpace.part N ℤ (Y o) (j + d)) ∧
    ∀ o o' x, φ o' (stepX o o' x) = stepY o o' (φ o x)

namespace IsShiftedFamily

variable {d d' : ℤ} {φ ψ : ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)}
  {χ : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o)}

/-- The identities form a family of shift zero. -/
theorem id : IsShiftedFamily stepX stepX 0 fun _ => LinearMap.id :=
  ⟨fun _ j x hx => by rwa [add_zero], fun _ _ _ => rfl⟩

/-- Composites of shifted families are shifted by the sum of the shifts. -/
theorem comp (h : IsShiftedFamily stepX stepY d φ) (h' : IsShiftedFamily stepY stepZ d' χ) :
    IsShiftedFamily stepX stepZ (d + d') fun o => (χ o).comp (φ o) :=
  ⟨fun o j x hx => by
    rw [← add_assoc]
    exact h'.1 o _ _ (h.1 o j x hx), fun o o' x => by simp [h.2, h'.2]⟩

/-- A family shifted by a degree is shifted by any equal degree. -/
theorem cast (h : IsShiftedFamily stepX stepY d φ) (e : d = d') :
    IsShiftedFamily stepX stepY d' φ :=
  e ▸ h

/-- Differences of families of one shift have that shift. -/
theorem sub (h : IsShiftedFamily stepX stepY d φ) (h' : IsShiftedFamily stepX stepY d ψ) :
    IsShiftedFamily stepX stepY d fun o => φ o - ψ o :=
  ⟨fun o j x hx => sub_mem (h.1 o j x hx) (h'.1 o j x hx), fun o o' x => by simp [h.2, h'.2]⟩

/-- Sums of families of one shift have that shift. -/
theorem sum {ι : Type*} (s : Finset ι)
    {φ : ι → ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)}
    (h : ∀ i ∈ s, IsShiftedFamily stepX stepY d (φ i)) :
    IsShiftedFamily stepX stepY d fun o => ∑ i ∈ s, φ i o :=
  ⟨fun o j x hx => by
    rw [LinearMap.sum_apply]
    exact sum_mem fun i hi => (h i hi).1 o j x hx,
  fun o o' x => by
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2 o o' x⟩

/-- A homogeneous scalar of degree `e` adds `2 e` to the shift. -/
theorem smul {p : SymPoly N ℤ} {e : ℕ} (hp : p.1.IsHomogeneous e)
    (h : IsShiftedFamily stepX stepY d φ) :
    IsShiftedFamily stepX stepY (d + 2 * e) fun o => p • φ o :=
  ⟨fun o j x hx => by
    rw [← add_assoc]
    exact StateSpace.smul_mem_part N ℤ hp (h.1 o j x hx), fun o o' x => by simp [h.2]⟩

/-- The `n`th power of a shifted family is shifted by `n` times the shift. -/
theorem pow {φ : ∀ o, Module.End (SymPoly N ℤ) (StateSpace N ℤ (X o))}
    (h : IsShiftedFamily stepX stepX d φ) :
    ∀ n : ℕ, IsShiftedFamily stepX stepX ((n : ℤ) * d) fun o => φ o ^ n
  | 0 => by
    simpa [Module.End.one_eq_id] using (id : IsShiftedFamily stepX stepX 0 fun _ => LinearMap.id)
  | n + 1 => by
    have := (h.comp (pow h n)).cast (show d + (n : ℤ) * d = ((n + 1 : ℕ) : ℤ) * d by
      push_cast
      ring)
    simpa only [pow_succ, Module.End.mul_eq_comp] using this

end IsShiftedFamily

end Shifted

end GlFoam
