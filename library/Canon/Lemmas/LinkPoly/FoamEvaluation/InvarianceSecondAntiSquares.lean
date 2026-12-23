/-
Natural families of squares at an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSplitting

/-!
# Natural families of squares at a bigon

Squares over all choices at the other crossings whose maps commute with the steps there and shift
the degrees as the steps and their inverses do.  Then so do the maps of the splitting.

* `GlFoam.BigonSquares`: the squares.
* `GlFoam.BigonSquares.shift_incl`, `GlFoam.BigonSquares.shift_proj`,
  `GlFoam.BigonSquares.shift_retr`, `GlFoam.BigonSquares.shift_sect`: the maps of the splitting.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

variable {N : ℕ} {O : Type}

/-- The negative of a shifted family is shifted by the same degree. -/
theorem IsShiftedFamily.neg {X Y : O → PlaneWeb}
    {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
    {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')} {d : ℤ}
    {φ : ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)}
    (h : IsShiftedFamily stepX stepY d φ) : IsShiftedFamily stepX stepY d fun o => -φ o :=
  ⟨fun o j x hx => neg_mem (h.1 o j x hx), fun o o' x => by simp [h.2]⟩

variable {A Y Z C V : O → PlaneWeb}

/-- Squares over outer choices with natural maps: the steps shift by one, the ways back by minus
one and the maps of `V` keep the degree. -/
structure BigonSquares
    (stepA : ∀ o o', StateSpace N ℤ (A o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (A o'))
    (stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o'))
    (stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o'))
    (stepC : ∀ o o', StateSpace N ℤ (C o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (C o'))
    (stepV : ∀ o o', StateSpace N ℤ (V o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (V o')) where
  /-- The squares. -/
  corners : ∀ o, BigonSquare (SymPoly N ℤ) (StateSpace N ℤ (A o)) (StateSpace N ℤ (Y o))
    (StateSpace N ℤ (Z o)) (StateSpace N ℤ (C o)) (StateSpace N ℤ (V o))
  /-- The first step is natural. -/
  shift_first₁ : IsShiftedFamily stepA stepY 1 fun o => (corners o).first₁
  /-- So is the other first one. -/
  shift_first₂ : IsShiftedFamily stepA stepZ 1 fun o => (corners o).first₂
  /-- The last step from `Z` is natural. -/
  shift_last₂ : IsShiftedFamily stepZ stepC 1 fun o => (corners o).last₂
  /-- The retraction is natural. -/
  shift_back₁ : IsShiftedFamily stepY stepA (-1) fun o => (corners o).back₁
  /-- So is the section. -/
  shift_back₂ : IsShiftedFamily stepC stepY (-1) fun o => (corners o).back₂
  /-- Going in is natural. -/
  shift_into : IsShiftedFamily stepV stepZ 0 fun o => (corners o).into
  /-- So is coming out. -/
  shift_out : IsShiftedFamily stepZ stepV 0 fun o => (corners o).out

namespace BigonSquares

variable {stepA : ∀ o o', StateSpace N ℤ (A o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (A o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}
  {stepC : ∀ o o', StateSpace N ℤ (C o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (C o')}
  {stepV : ∀ o o', StateSpace N ℤ (V o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (V o')}
  (K : BigonSquares stepA stepY stepZ stepC stepV)

/-- The inclusion is natural. -/
theorem shift_incl : IsShiftedFamily stepV stepY 0 (fun o => (K.corners o).incl₁) ∧
    IsShiftedFamily stepV stepZ 0 fun o => (K.corners o).incl₂ :=
  ⟨(((K.shift_into.comp K.shift_last₂).comp K.shift_back₂).neg).cast (by ring), K.shift_into⟩

/-- So is the projection. -/
theorem shift_proj : IsShiftedFamily stepY stepV 0 (fun o => (K.corners o).proj₁) ∧
    IsShiftedFamily stepZ stepV 0 fun o => (K.corners o).proj₂ :=
  ⟨(((((K.shift_back₁.comp K.shift_first₂).comp K.shift_out).comp K.shift_into).comp
      K.shift_out).neg).cast (by ring),
    ((K.shift_out.comp K.shift_into).comp K.shift_out).cast (by ring)⟩

/-- So is the retraction. -/
theorem shift_retr : IsShiftedFamily stepY stepA (-1) (fun o => (K.corners o).retr₁) ∧
    IsShiftedFamily stepZ stepA (-1) fun o => (K.corners o).retr₂ :=
  ⟨K.shift_back₁.sub (((K.shift_proj.1.comp K.shift_incl.1).comp K.shift_back₁).cast (by ring)),
    (((K.shift_proj.2.comp K.shift_incl.1).comp K.shift_back₁).neg).cast (by ring)⟩

/-- So is the section. -/
theorem shift_sect : IsShiftedFamily stepC stepY (-1) (fun o => (K.corners o).sect₁) ∧
    IsShiftedFamily stepC stepZ (-1) fun o => (K.corners o).sect₂ := by
  have h : IsShiftedFamily stepC stepY (-1) fun o => (K.corners o).preSect :=
    K.shift_back₂.sub
      (((K.shift_back₂.comp K.shift_proj.1).comp K.shift_incl.1).cast (by ring))
  exact ⟨h.sub (((h.comp K.shift_back₁).comp K.shift_first₁).cast (by norm_num)),
    ((((K.shift_back₂.comp K.shift_proj.1).comp K.shift_incl.2).cast (by ring)).neg).sub
      (((h.comp K.shift_back₁).comp K.shift_first₂).cast (by norm_num))⟩

end BigonSquares

end GlFoam
