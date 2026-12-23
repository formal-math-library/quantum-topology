/-
The complex framings of the complex linear part of the normal operator of the hyperboloid plane.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.FloerApplications.Taubes.PlaneBorders

/-!
# Complex framings along the hyperboloid plane

The complex linear part is bijective, so its complex framings all have the orientation of the
empty border.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.isComplexNormalFraming_empty`: the empty border.
* `FarFloer.Taubes.HyperboloidPlane.exists_det_pos`: complex framings have a positive determinant.
-/

open scoped Manifold ContDiff
open Set EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

open PlaneChart

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

variable {ι : Type} {u : ι → Parametrisation Space3} [Unique ι] [∀ k, T2Space (u k).Domain]
  [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] (P : ∀ k, PlaneChart (u k))

include P

/-- The empty border is a complex framing. -/
theorem isComplexNormalFraming_empty :
    IsComplexNormalFraming form adaptedStructure u
      (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border (SectionAlong u) (FormAlong u)) := by
  refine ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, ?_, fun _ _ i => i.elim0, isFraming_empty P⟩
  refine congrArg (fun z => (⟨0, 0, z⟩ : Border (SectionAlong u) (FormAlong u))) ?_
  exact Prod.ext (funext fun j => j.elim0)
    (Prod.ext (funext fun _ => funext fun i => i.elim0) (Matrix.ext fun i => i.elim0))

/-- **A complex framing has a positive determinant** once its unknowns are solved away. -/
theorem exists_det_pos {c : Border (SectionAlong u) (FormAlong u)}
    (hc : IsComplexNormalFraming form adaptedStructure u c) :
    ∃ (A : ℕ) (ψ : Fin A → FormAlong u) (Q : SectionAlong u → Fin A → ℝ)
      (M : Matrix (Fin A) (Fin A) ℝ), c = ⟨A, A, ψ, Q, M⟩ ∧ Even A ∧
        ∀ h : Fin A → ℂ → ℂ, (∀ j, IsPlaneSection (h j)) →
          (∀ j, formOf P (switchedEquation (fun _ => 1) (h j)) = ψ j) →
            0 < (M - Matrix.of fun i j => Q (sectionOf P (h j)) i).det := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hc⟩ := hc
  have hD := isLinearMap_normalOperator P (1 : (k : ι) → (u k).Domain → ℝ)
  have hidx := SingularInstanton.Border.IsFraming.index_eq (U0 := sectionSpace P)
    (T0 := targetSpace P) hD hc (isFraming_empty P)
  change l * 2 + 0 = 0 + k * 2 at hidx
  obtain rfl : k = l := by omega
  let ψr : Fin (k * 2) → FormAlong u := fun j => if (j.modNat : ℕ) = 0 then ψ j.divNat
    else rotateForm form adaptedStructure u (ψ j.divNat)
  let Qr : SectionAlong u → Fin (k * 2) → ℝ := fun η i =>
    if (i.modNat : ℕ) = 0 then (Q η i.divNat).re else (Q η i.divNat).im
  let Mr : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ := Matrix.of fun i j =>
    if (i.modNat : ℕ) = (j.modNat : ℕ) then (M i.divNat j.divNat).re
    else if (i.modNat : ℕ) = 0 then -(M i.divNat j.divNat).im else (M i.divNat j.divNat).im
  refine ⟨k * 2, ψr, Qr, Mr, rfl, even_two.mul_left k, fun h hh hψ => ?_⟩
  have hsolve : ∀ j, Border.solve (normalOperator form adaptedStructure u 1)
      (sectionSpace P : Set (SectionAlong u)) Fin.elim0 (fun _ => Fin.elim0)
      (0 : Matrix (Fin 0) (Fin 0) ℝ) (ψr j, 0) = (sectionOf P (h j), Fin.elim0) := fun j => by
    refine Border.solve_eq ((isFraming_empty P).2.2.2.2 _ (hc.1 j) 0) ⟨sectionOf_mem P (hh j),
      Prod.ext ?_ (funext fun i => i.elim0)⟩
    simp only [Border.extend, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      normalOperator_eq_switched P 1 (hh j)]
    exact hψ j
  set N := Mr - Matrix.of fun i j => Qr (sectionOf P (h j)) i with hN
  have hne : N.det ≠ 0 := by
    have hr := relSign_empty (U0 := sectionSpace P) (T0 := targetSpace P) hD (isFraming_empty P) hc
    have e : (Matrix.of fun i j => Qr (Border.solve (normalOperator form adaptedStructure u 1)
        (sectionSpace P : Set (SectionAlong u)) Fin.elim0 (fun _ => Fin.elim0)
        (0 : Matrix (Fin 0) (Fin 0) ℝ) (ψr j, 0)).1 i) =
          Matrix.of fun i j => Qr (sectionOf P (h j)) i := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hsolve]
    rw [e] at hr
    intro h0
    rw [← hN, h0, sign_zero] at hr
    exact SingularInstanton.relSign_ne_zero hD hc (isFraming_empty P) hidx hr
  refine lt_of_le_of_ne ?_ hne.symm
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv N]
  have hI : ∀ t, h (part t 1) = fun w => Complex.I * h (part t 0) w := fun t => by
    have hs : IsPlaneSection fun w => Complex.I * h (part t 0) w := by
      obtain ⟨hc', δ, hδ, C, hC⟩ := hh (part t 0)
      exact ⟨contDiff_const.mul hc', δ, hδ, C, fun w => by simpa using hC w⟩
    have h1 := hψ (part t 1)
    have h0 := hψ (part t 0)
    simp only [ψr, divNat_part, modNat_part, Fin.val_one, one_ne_zero, if_false,
      Fin.val_zero, if_true] at h1 h0
    rw [← h0, rotateForm_formOf] at h1
    have := eq_zero_of_dbar ((hh (part t 1)).sub hs) fun w => by
      rw [switchedEquation_sub _ (hh _) hs, congrFun (formOf_injective P h1) w,
        switchedEquation_one_I ((hh _).1.differentiable (by simp)), sub_self]
    exact funext fun w => sub_eq_zero.1 (congrFun this w)
  have hq : ∀ s t, Q (sectionOf P (h (part t 1))) s =
      Complex.I * Q (sectionOf P (h (part t 0))) s := fun s t => by
    rw [hI, ← rotateSection_sectionOf]
    exact hQ _ (sectionOf_mem P (hh _)) s
  refine det_nonneg_of_commutes _ (fun s t => ?_) fun s t => ?_
  all_goals
    simp only [hN, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.of_apply, Mr, Qr]
    simp only [part] at hq
    simp only [divNat_part, modNat_part, hq]
    norm_num [Complex.mul_re, Complex.mul_im]
    try ring

end FarFloer.Taubes.HyperboloidPlane

end
