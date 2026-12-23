/-
Smooth families of classes of invertible real matrices of size two.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Eigenframe
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families in `PGL₂(ℝ)`

A family of classes in `PGL₂(ℝ)` that matters on a set `R` only is smooth at the points of `K` when
there are invertible matrices with smooth entries whose classes agree with it on `R` near `K`.
Products, inverses and eigenframes of smooth families are smooth.

For `R = K = univ` the matrices are a smooth lift of the family.  For `K` a point and `R` a set of
solutions of equations the family extends smoothly to a neighbourhood in the ambient space.

## Main definitions and statements

* `FurtherTheory.Faithful.SmoothClassOn`: smooth families of classes.
* `FurtherTheory.Faithful.SmoothClassOn.mul`, `FurtherTheory.Faithful.SmoothClassOn.inv`.
* `FurtherTheory.Faithful.SmoothClassOn.eigenFrame`: the eigenframe of a monodromy.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R K : Set E}

/-- There are invertible matrices with entries smooth at the points of `K` whose classes are `f` at
the points of `R` near `K`. -/
def SmoothClassOn (R K : Set E) (f : E → PGL(2, ℝ)) : Prop :=
  ∃ F : E → GL (Fin 2) ℝ, ∀ z ∈ K,
    (∀ i j, ContDiffAt ℝ ∞ (fun y => (F y : Matrix (Fin 2) (Fin 2) ℝ) i j) z) ∧
      ∀ᶠ y in 𝓝[R] z, ProjGenLinGroup.mk (F y) = f y

namespace SmoothClassOn

variable {f f' : E → PGL(2, ℝ)}

/-- A constant family is smooth. -/
theorem const (R K : Set E) (a : PGL(2, ℝ)) : SmoothClassOn R K fun _ => a := by
  obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective a
  exact ⟨fun _ => A, fun _ _ => ⟨fun _ _ => contDiffAt_const, .of_forall fun _ => hA⟩⟩

/-- Smoothness depends on the values on the set. -/
theorem congr (h : SmoothClassOn R K f) (e : ∀ y ∈ R, f' y = f y) : SmoothClassOn R K f' := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun z hz => ⟨(hF z hz).1, ?_⟩⟩
  filter_upwards [(hF z hz).2, self_mem_nhdsWithin] with y hy hyR using hy.trans (e y hyR).symm

/-- The product of smooth families is smooth. -/
theorem mul (h : SmoothClassOn R K f) (h' : SmoothClassOn R K f') :
    SmoothClassOn R K fun y => f y * f' y := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨F', hF'⟩ := h'
  refine ⟨fun y => F y * F' y, fun z hz => ⟨fun i j => ?_, ?_⟩⟩
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => ((hF z hz).1 i k).mul ((hF' z hz).1 k j)
  · filter_upwards [(hF z hz).2, (hF' z hz).2] with y hy hy'
    rw [map_mul, hy, hy']

/-- The inverse of a smooth family is smooth. -/
theorem inv (h : SmoothClassOn R K f) : SmoothClassOn R K fun y => (f y)⁻¹ := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun y => (F y)⁻¹, fun z hz => ⟨fun i j => ?_, ?_⟩⟩
  · have hF := (hF z hz).1
    have hdet : ContDiffAt ℝ ∞ (fun y => ((F y : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹) z := by
      simp only [det_fin_two]
      refine (((hF 0 0).mul (hF 1 1)).sub ((hF 0 1).mul (hF 1 0))).inv ?_
      rw [← det_fin_two]
      exact (GeneralLinearGroup.det (F z)).ne_zero
    have e : ∀ y, ((F y)⁻¹ : GL (Fin 2) ℝ).1 i j =
        ((F y : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ *
          (!![(F y).1 1 1, -(F y).1 0 1; -(F y).1 1 0, (F y).1 0 0] : Matrix _ _ ℝ) i j :=
      fun y => by
        rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', adjugate_fin_two]
        rfl
    simp only [e]
    refine hdet.mul ?_
    fin_cases i <;> fin_cases j
    exacts [hF 1 1, (hF 0 1).neg, (hF 1 0).neg, hF 0 0]
  · filter_upwards [(hF z hz).2] with y hy
    rw [map_inv, hy]

/-- A family of homomorphisms is smooth when it is smooth at generators. -/
theorem of_closure {Γ : Type*} [Group Γ] {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    {f : E → Γ →* PGL(2, ℝ)} (h : ∀ γ ∈ S, SmoothClassOn R K fun y => f y γ) (γ : Γ) :
    SmoothClassOn R K fun y => f y γ := by
  induction hS ▸ Subgroup.mem_top γ using Subgroup.closure_induction with
  | mem γ hγ => exact h γ hγ
  | one => exact (const R K 1).congr fun y _ => map_one _
  | mul γ δ _ _ hγ hδ => exact (hγ.mul hδ).congr fun y _ => map_mul _ _ _
  | inv γ _ hγ => exact hγ.inv.congr fun y _ => map_inv _ _

/-- The eigenvectors of a smooth family of triangular classes with distinct diagonals are
smooth. -/
theorem eigenClass (h : SmoothClassOn R K f) (hK : K ⊆ R)
    (hd : ∀ y ∈ K, ∃ d, IsTriangularClass (f y) d ∧ Function.Injective d) :
    SmoothClassOn R K fun y => GarsideBaxter.HigherTeichmuller.eigenClass (f y) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun y => eigenGL (F y : Matrix (Fin 2) (Fin 2) ℝ), fun z hz => ⟨fun i j => ?_, ?_⟩⟩
  · simp only [val_eigenGL]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, eigenMatrix_self]
      exact contDiffAt_const
    · have e : ∀ y, eigenMatrix (F y : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
          (F y).1 0 1 / ((F y).1 1 1 - (F y).1 0 0) := fun y => by
        rw [eigenMatrix_apply, if_neg (by decide),
          show Finset.Ioc (0 : Fin 2) 1 = {1} by decide, Finset.sum_singleton, eigenMatrix_self,
          mul_one]
      simp only [Fin.zero_eta, Fin.mk_one, e]
      refine ((hF z hz).1 0 1).div (((hF z hz).1 1 1).sub ((hF z hz).1 0 0)) ?_
      obtain ⟨d, ⟨B, -, hB, hBd⟩, hd'⟩ := hd z hz
      obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1
        (hB.trans ((hF z hz).2.self_of_nhdsWithin (hK hz)).symm)
      have e' : ∀ i, (F z).1 i i = u * d i := fun i => by
        rw [← hBd, ← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal,
          mul_comm]
      rw [e', e', ← mul_sub]
      exact mul_ne_zero u.ne_zero (sub_ne_zero.2 fun h => absurd (hd' h) (by decide))
    · simp only [Fin.zero_eta, Fin.mk_one, eigenMatrix_of_lt _ (show (0 : Fin 2) < 1 by decide)]
      exact contDiffAt_const
    · simp only [Fin.mk_one, eigenMatrix_self]
      exact contDiffAt_const
  · filter_upwards [(hF z hz).2] with y hy using (eigenClass_mk _).symm.trans (congrArg _ hy)

/-- The eigenframe of a smooth family of monodromies is smooth. -/
theorem eigenFrame (hP : SmoothClassOn R K f) (hX : SmoothClassOn R K f') (hK : K ⊆ R)
    (hd : ∀ y ∈ K, ∃ d, IsTriangularClass (f y * f' y * (f y)⁻¹) d ∧ Function.Injective d) :
    SmoothClassOn R K fun y => GarsideBaxter.HigherTeichmuller.eigenFrame (f y) (f' y) :=
  (((hP.mul hX).mul hP.inv).eigenClass hK hd).inv.mul hP

/-- The class of a crossing with a smooth non-zero edge function is smooth. -/
theorem crossClass {ξ : E → ℕ → ℝ} (hξ : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun y => ξ y 1) z)
    (h0 : ∀ y, ξ y 1 ≠ 0) : SmoothClassOn R K fun y => FockGoncharov.crossClass (ξ y) := by
  have h0' : ∀ y, (crossMatrix (ξ y) : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := fun y =>
    det_crossMatrix_ne_zero fun a ha ham => by
      obtain rfl : a = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ham) (Nat.succ_le_of_lt ha)
      exact h0 y
  refine ⟨fun y => GeneralLinearGroup.mkOfDetNeZero _ (h0' y), fun z hz => ⟨fun i j => ?_,
    .of_forall fun y => by simp only [FockGoncharov.crossClass, dif_pos (h0' y)]⟩⟩
  simp only [GeneralLinearGroup.val_mkOfDetNeZero]
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, contDiffAt_const, hξ z hz]

end SmoothClassOn

end FurtherTheory.Faithful
