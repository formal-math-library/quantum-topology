/-
Doubling a circle in the category of open–closed surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Pants

/-!
# Doubling a circle

In the category `OC^d_Λ` a circle `c` maps to `c ⊗ c` so that closing the second circle by a disc
undoes this.  If an annulus makes the second circle an interval `b` instead, then the result
factors, up to a boundary, through the annulus from an interval `b` to the first circle.

## Main definitions

* `FurtherNotions.CircleCap.fillCircle`: the disc as a morphism from the circle to the unit.
* `FurtherNotions.CircleCap.openCircle`: the annulus from the circle to an interval.
* `FurtherNotions.CircleCap.closeInterval`: the annulus from an interval to the circle.

## Main results

* `FurtherNotions.CircleCap.exists_doubling`: **a circle can be doubled.**
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory ChainFactorization ChainFactorization.CellList ChainDGCategory
  DGSymmetricMonoidalCategory StrictUnitalDGSymmetricMonoidalCategory

variable (K : Type w) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- A surface with nothing to degenerate is closed. -/
theorem boundaryChain_eq_zero {α β : OpenClosedBoundary L} {l : CellList α β} (hl : l.IsNodal)
    (h : boundaryTerms d l = []) : boundaryChain K d α β (chainClass K d l) = 0 := by
  rw [boundaryChain_chainClass hl, boundarySum, h, signedSum_nil]

/-- The disc that closes a circle. -/
def fillCircle : (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ unit := chainClass K d (capDisc L)

theorem fillCircle_mem : fillCircle K d L ∈ homDeg _ _ d := by
  have h := chainClass_mem (K := K) (d := d) (capDisc L)
  rwa [show (capDisc L).degree d = d by
    simp [capDisc, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h

theorem d_fillCircle : ChainDGCategory.d _ _ (fillCircle K d L) = 0 :=
  boundaryChain_eq_zero K d L isNodal_capDisc rfl

variable {L} (b : L)

/-- The annulus from a circle to an interval on its other side. -/
def openCircle : (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ ⟨capInterval b⟩ :=
  chainClass K d (capCell b)

theorem openCircle_mem : openCircle K d b ∈ homDeg _ _ (-d) :=
  degree_capCell d b ▸ chainClass_mem (K := K) (d := d) (capCell b)

theorem d_openCircle : ChainDGCategory.d _ _ (openCircle K d b) = 0 :=
  boundaryChain_eq_zero K d L (isNodal_capCell b) rfl

/-- The annulus from an interval to a circle on its other side. -/
def closeInterval : (⟨capInterval b⟩ : OpenClosed K d L) ⟶ ⟨circleBoundary L⟩ :=
  chainClass K d (annulusCell b)

theorem closeInterval_mem : closeInterval K d b ∈ homDeg _ _ 0 := by
  have h := chainClass_mem (K := K) (d := d) (annulusCell b)
  rwa [show (annulusCell b).degree d = 0 by
    simp [annulusCell, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h

theorem d_closeInterval : ChainDGCategory.d _ _ (closeInterval K d b) = 0 :=
  boundaryChain_eq_zero K d L (isNodal_annulusCell b) rfl

/-- **A circle can be doubled**, so that closing the second circle undoes this, while an interval
on the other side of this circle can be moved to the first one. -/
theorem exists_doubling : ∃ (P : (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶
        tensorObj ⟨circleBoundary L⟩ ⟨circleBoundary L⟩)
      (Q : (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ tensorObj ⟨capInterval b⟩ ⟨capInterval b⟩),
    P ∈ homDeg _ _ (-d) ∧ ChainDGCategory.d _ _ P = 0 ∧
    Q ∈ homDeg _ _ (-(2 * d)) ∧ ChainDGCategory.d _ _ Q = 0 ∧
    P ≫ tensorHom (𝟙 _) (fillCircle K d L) ≫ eqToHom (tensor_unit _) = 𝟙 _ ∧
    P ≫ tensorHom (𝟙 _) (openCircle K d b) - Q ≫ tensorHom (closeInterval K d b) (𝟙 _) ∈
      LinearMap.range (ChainDGCategory.d _ _) := by
  let c : OpenClosed K d L := ⟨circleBoundary L⟩
  let i : OpenClosed K d L := ⟨capInterval b⟩
  obtain ⟨u, hu⟩ := exists_pants_cap (K := K) (d := d) (L := L)
  obtain ⟨v, x, hx⟩ := isAlike_pants_capCell (K := K) (d := d) b
  let P : c ⟶ tensorObj c c := chainClass K d (pants L)
  let Q : c ⟶ tensorObj i i := chainClass K d (slitCell b)
  have hP : P ∈ homDeg _ _ (-d) := by
    have h := chainClass_mem (K := K) (d := d) (pants L)
    rwa [show (pants L).degree d = -d by
      simp [pants, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]] at h
  have hQ : Q ∈ homDeg _ _ (-(2 * d)) := by
    have h := chainClass_mem (K := K) (d := d) (slitCell b)
    rwa [show (slitCell b).degree d = -(2 * d) by
      simp [slitCell, degree, CellItem.degree, CellItem.cellDim, CellItem.detCount, two_mul]] at h
  have hPd : ChainDGCategory.d _ _ P = 0 := boundaryChain_eq_zero K d L isNodal_pants rfl
  have hQd : ChainDGCategory.d _ _ Q = 0 := boundaryChain_eq_zero K d L (isNodal_slitCell b) rfl
  replace hu : P ≫ tensorHom (𝟙 c) (fillCircle K d L) = ((u : ℤ) : K) •
    (OpenClosed.relabelIso (X := c) (Y := tensorObj c unit) (circleUnit L)).hom := hu
  let x' : c ⟶ tensorObj c i := x
  replace hx : ChainDGCategory.d _ _ x' = P ≫ tensorHom (𝟙 c) (openCircle K d b) -
    ((v : ℤ) : K) • (Q ≫ tensorHom (closeInterval K d b) (𝟙 i)) := hx
  obtain ⟨h, e⟩ := OpenClosed.relabelIso_eq_eqToHom (X := c) (Y := tensorObj c unit) (circleUnit L)
    (fun _ => rfl) fun _ => rfl
  refine ⟨((u : ℤ) : K) • P, ((u : ℤ) : K) • ((v : ℤ) : K) • Q, Submodule.smul_mem _ _ hP, ?_,
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hQ), ?_, ?_, ((u : ℤ) : K) • x', ?_⟩
  · rw [map_smul, hPd, smul_zero]
  · rw [map_smul, map_smul, hQd, smul_zero, smul_zero]
  · rw [Linear.smul_comp, ← Category.assoc, hu, e, Linear.smul_comp, eqToHom_trans, eqToHom_refl,
      smul_smul, units_mul_self, one_smul]
  · rw [map_smul, hx, Linear.smul_comp, Linear.smul_comp, Linear.smul_comp, smul_sub]

end FurtherNotions.CircleCap

end
