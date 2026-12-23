/-
Wedge products of volume forms on adapted frames.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial

/-!
# Products of volume forms on adapted frames

A product of forms, the first of which is the pull-back of the volume form of `ℝ^p` and vanishes
on all but the first `p` vectors, is a determinant times the product of the others.  So products of
such forms are computed on frames in which they are block triangular.

## Main results

* `FurtherProofs.SeamWheel.wedgeValue_coordinateDet_append`: the first factor splits off.
* `FurtherProofs.SeamWheel.wedgeValue_append_perm_of_even`: factors of even degree may be
  rearranged.
* `FurtherProofs.SeamWheel.wedgeValue_mul_comm`: forms of top degree are proportional.
-/

open Module Manifold Manifold.WedgeAlgebra BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p d : ℕ}

/-- **The first factor splits off** when it vanishes on the remaining vectors. -/
theorem wedgeValue_coordinateDet_cons (π : V →L[ℝ] (Fin p → ℝ)) {l : List (HomForm V)}
    (hd : degreeSum l = d) (F : Fin (p + d) → V) (hF : ∀ j, π (F (Fin.natAdd p j)) = 0) :
    wedgeValue ((⟨p, coordinateDet π⟩ : HomForm V) :: l) F =
      (Matrix.of fun i j => π (F (Fin.castAdd d i)) j).det *
        wedgeValue l (F ∘ Fin.natAdd p) := by
  set v : Fin p → V := fun i => F (Fin.castAdd d i)
  set w : Fin d → V := fun j => F (Fin.natAdd p j)
  let Φ : (Fin p → ℝ) × (Fin d → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap
    ((Fintype.linearCombination ℝ v).coprod (Fintype.linearCombination ℝ w))
  have hΦ₁ : ∀ i, Φ (Pi.single i (1 : ℝ), 0) = v i := fun i => by
    simp [Φ, Fintype.linearCombination_apply_single]
  have hΦ₂ : ∀ j, Φ (0, Pi.single j (1 : ℝ)) = w j := fun j => by
    simp [Φ, Fintype.linearCombination_apply_single]
  let A : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
    π.comp (Φ.comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (Fin d → ℝ)))
  have hπΦ : π.comp Φ = A.comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin d → ℝ)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hw : π (Φ (0, x.2)) = 0 := by
      show π ((Fintype.linearCombination ℝ v).coprod (Fintype.linearCombination ℝ w) (0, x.2)) = 0
      rw [LinearMap.coprod_apply, map_zero, zero_add, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hF, smul_zero]
    have hx : x = (x.1, 0) + (0, x.2) := by simp
    conv_lhs => rw [hx, ContinuousLinearMap.comp_apply, map_add, map_add, hw, add_zero]
    rfl
  have hu : F = Φ ∘ Fin.append (fun i => (Pi.single i (1 : ℝ), (0 : Fin d → ℝ)))
      fun j => ((0 : Fin p → ℝ), Pi.single j (1 : ℝ)) := by
    refine funext fun a => ?_
    induction a using Fin.addCases with
    | left i => simp [hΦ₁, v]
    | right j => simp [hΦ₂, w]
  have hcomp : (coordinateDet π).compContinuousLinearMap Φ =
      ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap
        A).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _) := by
    ext x
    exact congrArg (AngularForm.detForm (Pi.basisFun ℝ (Fin p)))
      (funext fun i => DFunLike.congr_fun hπΦ (x i))
  have h := wedgeAt_fst ((AngularForm.detForm (Pi.basisFun ℝ (Fin p))).compContinuousLinearMap A)
    ((wedgeForm d l).compContinuousLinearMap Φ) (fun i => Pi.single i (1 : ℝ))
    fun j => Pi.single j (1 : ℝ)
  rw [← hcomp, wedgeAt_compContinuousLinearMap] at h
  rw [wedgeValue_cons_wedgeForm _ l hd rfl, show F ∘ Fin.cast rfl = F from rfl, hu]
  refine h.trans (congrArg₂ (· * ·) ?_ ?_)
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, AngularForm.detForm_apply,
      Basis.det_apply, ← Matrix.det_transpose]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    show (Pi.basisFun ℝ (Fin p)).repr (π (Φ (Pi.single i (1 : ℝ), 0))) j = _
    rw [hΦ₁, Pi.basisFun_repr, ← hu]
    rfl
  · refine (congrArg (wedgeForm d l) (funext fun j => ?_)).trans (wedgeForm_apply l _)
    rw [← hu]
    exact hΦ₂ j

/-- The first factor splits off on vectors of which only the first ones matter for it. -/
theorem wedgeValue_coordinateDet_append (π : V →L[ℝ] (Fin p → ℝ)) {l : List (HomForm V)}
    (hd : degreeSum l = d) (v : Fin p → V) (w : Fin d → V) (hw : ∀ j, π (w j) = 0) :
    wedgeValue ((⟨p, coordinateDet π⟩ : HomForm V) :: l) (Fin.append v w) =
      (Matrix.of fun i => π (v i)).det * wedgeValue l w := by
  rw [wedgeValue_coordinateDet_cons π hd _ fun j => by rw [Fin.append_right, hw]]
  simp only [Fin.append_left]
  exact congrArg (_ * ·) (congrArg (wedgeValue l) (funext fun j => Fin.append_right v w j))

/-- One factor on its own. -/
theorem wedgeValue_coordinateDet_singleton (π : V →L[ℝ] (Fin p → ℝ)) (v : Fin p → V) :
    wedgeValue [(⟨p, coordinateDet π⟩ : HomForm V)] v = (Matrix.of fun i => π (v i)).det := by
  rw [wedgeValue_singleton_apply, coordinateDet,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, AngularForm.detForm_apply,
    Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- A map that vanishes on two families of vectors vanishes on their concatenation. -/
theorem apply_append_eq_zero {W : Type*} [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W]
    {π : V →L[ℝ] W} {q : ℕ} {v : Fin q → V} {w : Fin d → V} (hv : ∀ i, π (v i) = 0)
    (hw : ∀ j, π (w j) = 0) (j : Fin (q + d)) : π (Fin.append v w j) = 0 := by
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left, hv]
  | right i => rw [Fin.append_right, hw]

/-- Factors of even degree in front may be rearranged. -/
theorem wedgeValue_append_perm_of_even {l l' : List (HomForm V)} (h : l.Perm l')
    (hl : ∀ a ∈ l, Even a.1) (r : List (HomForm V)) :
    ∀ {N : ℕ} (w : Fin N → V), wedgeValue (l ++ r) w = wedgeValue (l' ++ r) w := by
  induction h with
  | nil => exact fun _ => rfl
  | cons a h ih =>
    intro N w
    have := wedgeValue_cons_congr a (c := 1) (degreeSum_perm (h.append_right r)) (fun M v => by
      rw [one_mul, ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) v]) w
    rwa [one_mul] at this
  | swap a b l =>
    intro N w
    simp only [List.cons_append]
    rw [wedgeValue_swap, ((hl b List.mem_cons_self).mul_right _).neg_one_pow, one_mul]
  | trans h₁ h₂ ih₁ ih₂ =>
    exact fun w => (ih₁ hl w).trans (ih₂ (fun a ha => hl a (h₁.mem_iff.2 ha)) w)

/-- Forms of top degree are proportional. -/
theorem wedgeValue_mul_comm {N : ℕ} (b : Basis (Fin N) ℝ V) (l l' : List (HomForm V))
    (F : Fin N → V) : wedgeValue l b * wedgeValue l' F = wedgeValue l F * wedgeValue l' b := by
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l N
  obtain ⟨Ω', hΩ'⟩ := exists_alternatingMap_eq_wedgeValue l' N
  have h : ∀ ω : V [⋀^Fin N]→ₗ[ℝ] ℝ, ω F = ω b * b.det F := fun ω => by
    conv_lhs => rw [ω.eq_smul_basis_det b]
    rfl
  rw [← hΩ, ← hΩ', ← hΩ, ← hΩ', h Ω, h Ω']
  ring

/-- A form of top degree that is not zero is not zero on a basis. -/
theorem wedgeValue_basis_ne_zero {N : ℕ} (b : Basis (Fin N) ℝ V) {l : List (HomForm V)}
    {F : Fin N → V} (h : wedgeValue l F ≠ 0) : wedgeValue l b ≠ 0 := fun h0 => by
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l N
  rw [← hΩ, Ω.eq_smul_basis_det b, hΩ, h0, zero_smul] at h
  exact h rfl

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
