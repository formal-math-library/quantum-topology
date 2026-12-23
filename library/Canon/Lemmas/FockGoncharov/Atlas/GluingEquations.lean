/-
The equations on flags at the corners and matrices on the edges that glue triangles.
-/
import Canon.Lemmas.FockGoncharov.FlagMinor
import Canon.Lemmas.LinearAlgebra.BruhatChart
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The gluing equations

Near given flags at the corners a configuration consists of strictly lower entries at each corner
and of a matrix on each edge.  The matrix of an edge carries the flags at the ends of its first
side to those at the ends of the second when the entries below the diagonal of two products vanish.

## Main definitions and statements

* `FockGoncharov.GluingData`, `FockGoncharov.cornerFrame`, `FockGoncharov.gluingMap`.
* `FockGoncharov.IsOppositePair`: two frames give opposite flags.
* `FockGoncharov.smul_flag_eq_iff`: the meaning of the equations.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

/-- The places below the diagonal. -/
abbrev LowerPlace (m : ℕ) : Type := inversionSet (Fin.revPerm : Equiv.Perm (Fin m))

/-- Lower entries at the corners and matrices on the edges. -/
abbrev GluingData (F E : Type*) (m : ℕ) : Type _ :=
  (F × Fin 3 → LowerPlace m → ℂ) × (E → Fin m → Fin m → ℂ)

variable {F E : Type*} {m : ℕ} (g₀ : F × Fin 3 → GL (Fin m) ℂ)

/-- The next corner of the triangle. -/
def nextCorner (q : F × Fin 3) : F × Fin 3 :=
  (q.1, q.2 + 1)

/-- The frame at a corner. -/
noncomputable def cornerFrame (z : GluingData F E m) (q : F × Fin 3) :
    Matrix (Fin m) (Fin m) ℂ :=
  (g₀ q : Matrix (Fin m) (Fin m) ℂ) * cellMatrix Fin.revPerm (z.1 q)

/-- The matrix on an edge. -/
def edgeValue (z : GluingData F E m) (e : E) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (z.2 e)

/-- The configurations with invertible matrices on the edges. -/
def edgeDomain (F E : Type*) (m : ℕ) : Set (GluingData F E m) :=
  {z | ∀ e, (edgeValue z e).det ≠ 0}

/-- The matrix on `e` carries the corners of the side `σ e` to those of the side `τ e` in the
opposite order where this map vanishes. -/
noncomputable def gluingMap (σ τ : E → F × Fin 3) (z : GluingData F E m) :
    E × Fin 2 → LowerPlace m → ℂ := fun p r =>
  if p.2 = 0 then
    ((cornerFrame g₀ z (nextCorner (τ p.1))).adjugate * edgeValue z p.1 *
      cornerFrame g₀ z (σ p.1)) r.1.1 r.1.2
  else
    ((cornerFrame g₀ z (τ p.1)).adjugate * edgeValue z p.1 *
      cornerFrame g₀ z (nextCorner (σ p.1))) r.1.1 r.1.2

/-- The flags of two frames are opposite. -/
def IsOppositePair (X Y : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (n : ℕ) (hn : n ≤ m),
    leadingMinor (Equiv.Perm.permMatrix ℂ (Fin.revPerm : Equiv.Perm (Fin m)) * (X.adjugate * Y))
      n hn ≠ 0

theorem det_cellMatrix {K : Type*} [Field K] (s : Equiv.Perm (Fin m))
    (x : inversionSet s → K) : (cellMatrix s x).det = 1 := by
  rw [det_of_isLowerTriangular _ fun i j hij => cellMatrix_of_lt s x hij]
  simp [cellMatrix_self]

theorem det_cornerFrame_ne_zero (z : GluingData F E m) (q : F × Fin 3) :
    (cornerFrame g₀ z q).det ≠ 0 := by
  rw [cornerFrame, det_mul, det_cellMatrix, mul_one]
  exact ((isUnit_iff_isUnit_det _).1 (g₀ q).isUnit).ne_zero

/-- A class carries a flag to another when the entries below the diagonal of a product vanish. -/
theorem smul_flag_eq_iff {K : Type*} [Field K] {m : ℕ} (A g g' : GL (Fin m) K) :
    ProjGenLinGroup.mk A • (g : Flag K m) = (g' : Flag K m) ↔
      ∀ i j : Fin m, j < i → ((g' : Matrix (Fin m) (Fin m) K).adjugate *
        (A : Matrix (Fin m) (Fin m) K) * (g : Matrix (Fin m) (Fin m) K)) i j = 0 := by
  show ((A * g : GL (Fin m) K) : Flag K m) = _ ↔ _
  rw [eq_comm, QuotientGroup.eq]
  have hd := ((isUnit_iff_isUnit_det (g' : Matrix (Fin m) (Fin m) K)).1 g'.isUnit).ne_zero
  have e : ((g'⁻¹ * (A * g) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (g' : Matrix (Fin m) (Fin m) K).det⁻¹ • ((g' : Matrix (Fin m) (Fin m) K).adjugate *
        (A : Matrix (Fin m) (Fin m) K) * (g : Matrix (Fin m) (Fin m) K)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_mul, Matrix.mul_assoc]
  refine ⟨fun h i j hji => ?_, fun h i j hji => ?_⟩
  · have h1 := h (show id j < id i from hji)
    rw [e] at h1
    simpa [hd] using h1
  · rw [e, Matrix.smul_apply, h i j hji, smul_zero]

theorem contDiff_cornerFrame [Fintype F] [Fintype E] (q : F × Fin 3) (i j : Fin m) :
    ContDiff ℂ 1 fun z : GluingData F E m => cornerFrame g₀ z q i j := by
  simp only [cornerFrame, Matrix.mul_apply, cellMatrix_apply]
  refine ContDiff.sum fun k _ => contDiff_const.mul ?_
  split_ifs <;> fun_prop

/-- The equations are polynomial. -/
theorem contDiff_gluingMap [Fintype F] [Fintype E] (σ τ : E → F × Fin 3) :
    ContDiff ℂ 1 (gluingMap g₀ σ τ : GluingData F E m → _) := by
  have hadj : ∀ (q : F × Fin 3) (i j : Fin m),
      ContDiff ℂ 1 fun z : GluingData F E m => (cornerFrame g₀ z q).adjugate i j := fun q i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
    refine ContDiff.sum fun s _ => ContDiff.const_smul _ (contDiff_prod fun k _ => ?_)
    split_ifs
    · exact contDiff_const
    · exact contDiff_cornerFrame g₀ q _ _
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun r => ?_
  simp only [gluingMap, Matrix.mul_apply, edgeValue, Matrix.of_apply]
  split_ifs
  all_goals
    refine ContDiff.sum fun k _ => ?_
    refine ContDiff.mul (ContDiff.sum fun l _ => ?_) (contDiff_cornerFrame g₀ _ _ _)
    exact ContDiff.mul (hadj _ _ _) (by fun_prop)

end FockGoncharov
