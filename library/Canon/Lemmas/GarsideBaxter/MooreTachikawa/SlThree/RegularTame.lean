/-
The points of the trinion of SL₃ with a regular moment.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The trinion of `SL₃` where a moment is regular

Where the third moment has a cyclic covector the quadrics determine the tensor and the cotensor
from one slice, so two points with the same moments differ by a matrix of determinant one on the
first leg that commutes with the moment there.  Over dual numbers this makes the tangent vectors
that kill the moments infinitesimal translations, tangent to the fibre of the moments.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.Relations.exists_act_eq`: points with the same
  moments are translates.
* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_regular`: where a slice is invertible a tangent
  vector that kills the moments kills the functions that vanish on their fibre.
-/

noncomputable section

open Matrix Function

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {A : Type*} [CommRing A]

/-- Tensors with the same slices at three independent vectors are equal. -/
theorem eq_of_slice_eq {Q Q' : Fin 3 → Fin 3 → Fin 3 → A} {W : Matrix (Fin 3) (Fin 3) A}
    (hW : IsUnit W.det) (h : ∀ k, slice Q (W k) = slice Q' (W k)) : Q = Q' := by
  funext i j
  refine Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det W).2 hW)
    (funext fun k ↦ ?_)
  have e := congrFun (congrFun (h k) i) j
  simp only [slice, of_apply] at e
  simp only [mulVec]
  rw [dotProduct_comm, e, dotProduct_comm]

/-- With `w` the cross product of `α` and `Mᵀ α`, the determinant of `w, M w, M² w` times that of
`α, Mᵀ α, (Mᵀ)² α` is minus the cube of `(Mᵀ)² α ⬝ w`. -/
theorem det_mul_det_cross (M : Matrix (Fin 3) (Fin 3) A) (α : Fin 3 → A) :
    Matrix.det (Matrix.of ![α ⨯₃ (Mᵀ *ᵥ α), M *ᵥ (α ⨯₃ (Mᵀ *ᵥ α)),
        M *ᵥ M *ᵥ (α ⨯₃ (Mᵀ *ᵥ α))]) * Matrix.det (Matrix.of ![α, Mᵀ *ᵥ α, Mᵀ *ᵥ Mᵀ *ᵥ α]) =
      -((Mᵀ *ᵥ Mᵀ *ᵥ α) ⬝ᵥ (α ⨯₃ (Mᵀ *ᵥ α))) ^ 3 := by
  set w := α ⨯₃ (Mᵀ *ᵥ α)
  set R := Matrix.of ![w, M *ᵥ w, M *ᵥ M *ᵥ w]
  set C := Matrix.of ![α, Mᵀ *ᵥ α, Mᵀ *ᵥ Mᵀ *ᵥ α]
  have hv : ∀ a b : Fin 3 → A, Mᵀ *ᵥ a ⬝ᵥ b = a ⬝ᵥ M *ᵥ b := fun a b ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have e : ∀ i j, (R * Cᵀ) i j = C j ⬝ᵥ R i := fun i j ↦ by
    simp [mul_apply, dotProduct, mul_comm]
  have h0 : α ⬝ᵥ w = 0 := dot_self_cross _ _
  have h1 : α ⬝ᵥ M *ᵥ w = 0 := by rw [← hv]; exact dot_cross_self _ _
  have e00 : (R * Cᵀ) 0 0 = 0 := (e 0 0).trans h0
  have e01 : (R * Cᵀ) 0 1 = 0 := (e 0 1).trans ((hv _ _).trans h1)
  have e10 : (R * Cᵀ) 1 0 = 0 := (e 1 0).trans h1
  have e02 : (R * Cᵀ) 0 2 = (Mᵀ *ᵥ Mᵀ *ᵥ α) ⬝ᵥ w := e 0 2
  have e11 : (R * Cᵀ) 1 1 = (Mᵀ *ᵥ Mᵀ *ᵥ α) ⬝ᵥ w := (e 1 1).trans (hv _ _).symm
  have e20 : (R * Cᵀ) 2 0 = (Mᵀ *ᵥ Mᵀ *ᵥ α) ⬝ᵥ w :=
    (e 2 0).trans (((hv _ _).trans (hv _ _)).symm)
  rw [← det_transpose C, ← det_mul, det_fin_three, e00, e01, e10, e02, e11, e20]
  ring

namespace Triple

variable [Algebra ℂ A] {x y : Triple A}

/-- Two points with the same moments, at one of which a slice at a covector is invertible, differ
by a matrix on the first leg that commutes with the moment. -/
theorem Relations.exists_act_eq (hx : x.Relations) (hy : y.Relations)
    (hμ : x.moment = y.moment) {α : Fin 3 → A} (hα : IsUnit (slice y.tensor α).det) :
    ∃ g : Matrix (Fin 3) (Fin 3) A, g.det = 1 ∧ g * y.moment 0 = y.moment 0 * g ∧
      x = y.act ![g, 1, 1] := by
  set γ := slice y.tensor α with hγ
  set Γ := slice x.tensor α with hΓ
  have hdet : Γ.det = γ.det := by rw [hx.det_slice, hy.det_slice, hμ]
  obtain ⟨u, hu⟩ := hα
  set g := (↑u⁻¹ : A) • (Γ * γ.adjugate) with hgdef
  have hu' : (↑u⁻¹ : A) * γ.det = 1 := by rw [← hu, Units.inv_mul]
  have hgγ : g * γ = Γ := by
    rw [hgdef, Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, hu', one_smul]
  have cancel : ∀ {X Y : Matrix (Fin 3) (Fin 3) A}, X * γ = Y * γ → X = Y := fun {X Y} e ↦
    ((Matrix.isUnit_iff_isUnit_det γ).2 ⟨u, hu⟩).mul_right_cancel e
  have hg : g.det = 1 := by
    have e := congrArg Matrix.det hgγ
    rw [det_mul, hdet, ← hu] at e
    exact (Units.isUnit u).mul_left_injective (e.trans (one_mul _).symm)
  have hm := hμ ▸ hx.moment_mul_slice
  have hcomm : g * y.moment 0 = y.moment 0 * g := cancel <| by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hgγ, hm, hy.moment_mul_slice, ← hy.slice_mul_moment,
      ← Matrix.mul_assoc, hgγ]
    exact hμ ▸ hx.slice_mul_moment α
  have hadj : g.adjugate * g = 1 := by rw [adjugate_mul, hg, one_smul]
  have hadj' : g * g.adjugate = 1 := by rw [mul_adjugate, hg, one_smul]
  have hcomm' : g.adjugateᵀ * (y.moment 0)ᵀ = (y.moment 0)ᵀ * g.adjugateᵀ := by
    rw [← transpose_mul, ← transpose_mul]
    congr 1
    calc y.moment 0 * g.adjugate = g.adjugate * g * y.moment 0 * g.adjugate := by
          rw [hadj, Matrix.one_mul]
      _ = g.adjugate * y.moment 0 := by
          rw [Matrix.mul_assoc _ g, hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, hadj',
            Matrix.mul_one]
  -- the slices at the three covectors
  have hQ : ∀ β, slice x.tensor β = g * slice y.tensor β →
      slice x.tensor ((y.moment 2)ᵀ *ᵥ β) = g * slice y.tensor ((y.moment 2)ᵀ *ᵥ β) := fun β e ↦ by
    rw [← hm, e, ← hy.moment_mul_slice, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]
  have hm' := hμ ▸ hx.moment_mul_coslice
  have hD : ∀ β, slice x.cotensor β = g.adjugateᵀ * slice y.cotensor β →
      slice x.cotensor (y.moment 2 *ᵥ β) = g.adjugateᵀ * slice y.cotensor (y.moment 2 *ᵥ β) :=
    fun β e ↦ by
      rw [← hm', e, ← hy.moment_mul_coslice, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm']
  have h₀ : slice x.cotensor (α ⨯₃ ((y.moment 2)ᵀ *ᵥ α)) =
      g.adjugateᵀ * slice y.cotensor (α ⨯₃ ((y.moment 2)ᵀ *ᵥ α)) := by
    have e := hx.adjugate_slice α
    rw [hμ] at e
    rw [← e, ← hy.adjugate_slice, ← transpose_mul, ← adjugate_mul_distrib, hgγ]
  set C := Matrix.of ![α, (y.moment 2)ᵀ *ᵥ α, (y.moment 2)ᵀ *ᵥ (y.moment 2)ᵀ *ᵥ α] with hC
  set δ := ((y.moment 2)ᵀ *ᵥ (y.moment 2)ᵀ *ᵥ α) ⬝ᵥ (α ⨯₃ ((y.moment 2)ᵀ *ᵥ α)) with hδ
  have hδu : IsUnit δ := by
    rw [← neg_neg δ, hδ, ← hy.det_slice]
    exact IsUnit.neg ⟨u, hu⟩
  have hCdet : C.det = δ := by
    rw [hδ, hC]
    simp [det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨g, hg, hcomm, Triple.ext ?_ ?_ ?_⟩
  · funext r
    rw [act_moment, hμ]
    fin_cases r <;> simp [adjugate_one, hcomm, Matrix.mul_assoc, hadj']
  · refine eq_of_slice_eq (W := C) (hCdet ▸ hδu) fun k ↦ ?_
    rw [slice_act_tensor]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, transpose_one,
      Matrix.mul_one, Matrix.one_mulVec, hC]
    fin_cases k
    exacts [hgγ.symm, hQ _ hgγ.symm, hQ _ (hQ _ hgγ.symm)]
  · refine eq_of_slice_eq (W := Matrix.of ![α ⨯₃ ((y.moment 2)ᵀ *ᵥ α),
      y.moment 2 *ᵥ (α ⨯₃ ((y.moment 2)ᵀ *ᵥ α)),
      y.moment 2 *ᵥ y.moment 2 *ᵥ (α ⨯₃ ((y.moment 2)ᵀ *ᵥ α))]) ?_ fun k ↦ ?_
    · have e := det_mul_det_cross (y.moment 2) α
      exact isUnit_of_mul_isUnit_left (e ▸ (hδu.pow 3).neg)
    rw [slice_act_cotensor]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, adjugate_one,
      Matrix.mul_one, Matrix.one_mulVec]
    fin_cases k
    exacts [h₀, hD _ h₀, hD _ (hD _ h₀)]

end Triple

/-- The tensor of the translate by `g` on the first leg, at the coordinates. -/
theorem act_first_tensor (g : Matrix (Fin 3) (Fin 3) A) (f : Var → A) (u : Fin 3 → Fin 3) :
    ((Triple.ofCoord f).act ![g, 1, 1]).tensor (u 0) (u 1) (u 2) =
      ∑ k, g (u 0) k * f (.tensor (update u 0 k)) := by
  have hu : ∀ k, ![k, u 1, u 2] = update u 0 k := fun k ↦ by
    funext l; fin_cases l <;> rfl
  have e : slice (Triple.ofCoord f).tensor ((1 : Matrix (Fin 3) (Fin 3) A) (u 2)) =
      .of fun k j ↦ f (.tensor ![k, j, u 2]) := by
    ext k j
    simp [slice, Triple.ofCoord, dotProduct, Matrix.one_apply]
  change ((g * slice (Triple.ofCoord f).tensor ((1 : Matrix (Fin 3) (Fin 3) A) (u 2)) *
    (1 : Matrix (Fin 3) (Fin 3) A)ᵀ) (u 0) (u 1)) = _
  rw [e, transpose_one, Matrix.mul_one, Matrix.mul_apply]
  simp only [of_apply, hu]

/-- The cotensor of the translate by `g` on the first leg, at the coordinates. -/
theorem act_first_cotensor (g : Matrix (Fin 3) (Fin 3) A) (f : Var → A) (u : Fin 3 → Fin 3) :
    ((Triple.ofCoord f).act ![g, 1, 1]).cotensor (u 0) (u 1) (u 2) =
      ∑ k, f (.cotensor (update u 0 k)) * g.adjugate k (u 0) := by
  have hu : ∀ k, ![k, u 1, u 2] = update u 0 k := fun k ↦ by
    funext l; fin_cases l <;> rfl
  have e : slice (Triple.ofCoord f).cotensor
      ((1 : Matrix (Fin 3) (Fin 3) A).adjugateᵀ (u 2)) =
      .of fun k j ↦ f (.cotensor ![k, j, u 2]) := by
    rw [adjugate_one, transpose_one]
    ext k j
    simp [slice, Triple.ofCoord, dotProduct, Matrix.one_apply]
  change ((g.adjugateᵀ * slice (Triple.ofCoord f).cotensor
    ((1 : Matrix (Fin 3) (Fin 3) A).adjugateᵀ (u 2)) *
      (1 : Matrix (Fin 3) (Fin 3) A).adjugate) (u 0) (u 1)) = _
  rw [e, adjugate_one, Matrix.mul_one, Matrix.mul_apply]
  simp only [of_apply, transpose_apply, hu, mul_comm]

section Tame

variable {χ : PantsFunctions →ₐ[ℂ] ℂ} {v : PantsFunctions →ₗ[ℂ] ℂ}

/-- A tangent vector that kills the moments comes, where a slice is invertible, from a traceless
matrix on the first leg commuting with the moment there. -/
theorem exists_move_of_regular (hv : IsTangentAt χ v)
    (hμ : ∀ l i j, v (coord (.moment l i j)) = 0) {α : Fin 3 → ℂ}
    (hα : (slice (fun i j k ↦ χ (coord (.tensor ![i, j, k]))) α).det ≠ 0) :
    ∃ Y : Matrix (Fin 3) (Fin 3) ℂ, Y.trace = 0 ∧
      Y * momentMatrix (χ ∘ coord) 0 = momentMatrix (χ ∘ coord) 0 * Y ∧
      (∀ u, v (coord (.tensor u)) = ∑ k, Y (u 0) k * χ (coord (.tensor (update u 0 k)))) ∧
      ∀ u, v (coord (.cotensor u)) =
        -∑ k, χ (coord (.cotensor (update u 0 k))) * Y k (u 0) := by
  let φ : PantsFunctions →ₐ[ℂ] DualNumber ℂ := dualPoint χ v hv
  let φ₀ : PantsFunctions →ₐ[ℂ] DualNumber ℂ := (Algebra.ofId ℂ (DualNumber ℂ)).comp χ
  have hslice : slice (Triple.ofCoord (φ₀ ∘ coord)).tensor (algebraMap ℂ _ ∘ α) =
      (slice (fun i j k ↦ χ (coord (.tensor ![i, j, k]))) α).map (algebraMap ℂ (DualNumber ℂ)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [slice, Triple.ofCoord, φ₀, dotProduct, Algebra.ofId_apply, map_sum]
  obtain ⟨g, hg, hcomm, hx⟩ := (relations_ofCoord φ).1.exists_act_eq
    (relations_ofCoord φ₀).1 (funext fun l ↦ Matrix.ext fun i j ↦ by
      ext <;> simp [Triple.ofCoord, φ, dualPoint_apply, φ₀, Algebra.ofId_apply, hμ,
        TrivSqZeroExt.algebraMap_eq_inl]) (α := algebraMap ℂ _ ∘ α) (by
      rw [hslice, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (isUnit_iff_ne_zero.2 hα).map _)
  let F := TrivSqZeroExt.fstHom ℂ ℂ ℂ
  have h1 : g.map F = 1 := by
    have e := congrArg (fun x : Triple (DualNumber ℂ) ↦
      (slice x.tensor (algebraMap ℂ _ ∘ α)).map F) hx
    simp only [Triple.slice_act_tensor, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, transpose_one, Matrix.mul_one, Matrix.one_mulVec, hslice] at e
    rw [show (slice (Triple.ofCoord (φ ∘ coord)).tensor (algebraMap ℂ _ ∘ α)).map F =
        slice (fun i j k ↦ χ (coord (.tensor ![i, j, k]))) α from Matrix.ext fun i j ↦ by
          simp [slice, Triple.ofCoord, φ, dualPoint_apply, F, dotProduct, 
      TrivSqZeroExt.algebraMap_eq_inl],
      Matrix.map_mul, Matrix.map_map,
      show (F ∘ algebraMap ℂ (DualNumber ℂ) : ℂ → ℂ) = id from funext fun t ↦ F.commutes t,
      Matrix.map_id] at e
    exact ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hα)).mul_eq_right.1 e.symm
  have hfst : ∀ i j, (g i j).fst = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j ↦
    congrFun (congrFun h1 i) j
  refine ⟨g.map TrivSqZeroExt.snd, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have e := congrArg TrivSqZeroExt.snd hg
    simp [det_fin_three, hfst] at e
    rw [trace_fin_three]
    simp only [Matrix.map_apply]
    linear_combination e
  · ext i j
    have e := congrArg TrivSqZeroExt.snd (congrFun (congrFun hcomm i) j)
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hfst, Matrix.one_apply, Triple.ofCoord,
      momentMatrix,
      φ₀, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl] using e
  · have e := congrArg (fun x : Triple (DualNumber ℂ) ↦ (x.tensor (u 0) (u 1) (u 2)).snd) hx
    simp only [act_first_tensor] at e
    have hu : ![u 0, u 1, u 2] = u := by funext l; fin_cases l <;> rfl
    simpa [Triple.ofCoord, hu, φ, dualPoint_apply, φ₀, Algebra.ofId_apply, 
      TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.snd_sum, mul_comm] using e
  · have e := congrArg (fun x : Triple (DualNumber ℂ) ↦ (x.cotensor (u 0) (u 1) (u 2)).snd) hx
    simp only [act_first_cotensor] at e
    have hu : ![u 0, u 1, u 2] = u := by funext l; fin_cases l <;> rfl
    have hadj : ∀ i j, (g.adjugate i j).snd = -(g i j).snd := fun i j ↦ by
      have d := congrArg TrivSqZeroExt.snd
        (congrFun (congrFun ((mul_adjugate g).trans (by rw [hg, one_smul])) i) j)
      have hadj0 : ∀ i j, (g.adjugate i j).fst = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j :=
        fun i j ↦ by
          have d := congrFun (congrFun (AlgHom.map_adjugate F g) i) j
          rw [AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, h1, adjugate_one] at d
          exact d
      simpa [Matrix.mul_apply, hfst, hadj0, TrivSqZeroExt.snd_sum, Matrix.one_apply,
        Finset.sum_add_distrib,
        apply_ite TrivSqZeroExt.snd, eq_neg_iff_add_eq_zero, add_comm] using d
    simpa [Triple.ofCoord, hu, φ, dualPoint_apply, φ₀, Algebra.ofId_apply, 
      TrivSqZeroExt.algebraMap_eq_inl, hadj,
      TrivSqZeroExt.snd_sum, mul_comm] using e

/-- **Tameness where a moment is regular**: where a slice on the third leg is invertible a tangent
vector killing the moments kills the functions that vanish on their fibre. -/
theorem eq_zero_of_regular (hv : IsTangentAt χ v)
    (hμ : ∀ l i j, v (coord (.moment l i j)) = 0) {α : Fin 3 → ℂ}
    (hα : (slice (fun i j k ↦ χ (coord (.tensor ![i, j, k]))) α).det ≠ 0) {f : PantsFunctions}
    (hf : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l i j, χ' (coord (.moment l i j)) = χ (coord (.moment l i j))) → χ' f = 0) :
    v f = 0 := by
  obtain ⟨Y, htr, hcomm, hQ, hD⟩ := exists_move_of_regular hv hμ hα
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ pantsIdeal f
  let x : Var → ℂ := fun u ↦ χ (coord u)
  have hmk : χ.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal) = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun u ↦ (MvPolynomial.aeval_X x u).symm
  let w : VarPolynomial →ₗ[ℂ] ℂ := v ∘ₗ (Ideal.Quotient.mkₐ ℂ pantsIdeal).toLinearMap
  have hw : IsTangentAt (MvPolynomial.aeval x) w := fun a b ↦ by
    rw [← hmk]
    simpa [w] using hv (Ideal.Quotient.mkₐ ℂ pantsIdeal a) (Ideal.Quotient.mkₐ ℂ pantsIdeal b)
  -- the curve of translates
  let M : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    1 + (Polynomial.X : Polynomial ℂ) • Y.map Polynomial.C
  let d := M.det
  let p : Var → Polynomial ℂ
    | .moment l i j => d ^ 2 * Polynomial.C (x (.moment l i j))
    | .tensor u => d * ∑ k, (M ^ 3) (u 0) k * Polynomial.C (x (.tensor (update u 0 k)))
    | .cotensor u => ∑ k, Polynomial.C (x (.cotensor (update u 0 k))) * (M.adjugate ^ 3) k (u 0)
  let D (N : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) : Matrix (Fin 3) (Fin 3) ℂ :=
    N.map fun q ↦ q.derivative.eval 0
  let E (N : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) : Matrix (Fin 3) (Fin 3) ℂ :=
    N.map fun q ↦ q.eval 0
  have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) (Polynomial ℂ), 
      D (A * B) = D A * E B + E A * D B ∧ E (A * B) = E A * E B := fun A B ↦ by
    constructor <;> ext i j <;>
      simp [D, E, Matrix.mul_apply, Polynomial.eval_finsetSum, Finset.sum_add_distrib]
  have hM : D M = Y ∧ E M = 1 := by
    constructor <;> ext i j <;>
      simp [D, E, M, Matrix.one_apply, apply_ite (Polynomial.derivative (R := ℂ)),
        apply_ite (Polynomial.eval (0 : ℂ))]
  have hd : d.eval 0 = 1 ∧ d.derivative.eval 0 = 0 := by
    have h' := htr
    rw [trace_fin_three] at h'
    constructor <;> simp [d, M, det_fin_three]
    linear_combination h'
  have hadj : D M.adjugate = -Y ∧ E M.adjugate = 1 := by
    have e := mul_adjugate M
    have e0 := (hmul M M.adjugate).2
    have e1 := (hmul M M.adjugate).1
    rw [e, hM.2, Matrix.one_mul] at e0
    have hE : E (M.det • 1) = 1 := by
      ext i j; simp [E, Matrix.one_apply, apply_ite (Polynomial.eval (0 : ℂ)),
        show M.det.eval 0 = 1 from hd.1]
    have hD' : D (M.det • 1) = 0 := by
      ext i j
      simp [D, Matrix.one_apply, apply_ite (Polynomial.derivative (R := ℂ)),
        apply_ite (Polynomial.eval (0 : ℂ))]
      simp [show (M.det).derivative.eval 0 = 0 from hd.2]
    rw [e, hD', hM.1, hM.2, ← e0, hE, Matrix.mul_one, Matrix.one_mul] at e1
    exact ⟨eq_neg_of_add_eq_zero_right e1.symm, (e0.symm.trans hE)⟩
  have hcube : ∀ A, E A = 1 → D (A ^ 3) = (3 : ℂ) • D A ∧ E (A ^ 3) = 1 := fun A hA ↦ by
    refine ⟨?_, by simp [pow_succ, (hmul _ _).2, hA]⟩
    simp [pow_succ, (hmul _ _).1, (hmul _ _).2, hA]
    module
  have key := sum_mul_pderiv_eq_zero_of_curve (x := x) p (d ^ 2) (by simp [hd.1]) (fun u ↦ ?_)
    (f := P) fun s hs ↦ ?_
  · have hy : ∀ u, (p u).derivative.eval 0 - x u * (d ^ 2).derivative.eval 0 =
        3 * w (MvPolynomial.X u) := fun u ↦ by
      have h3 := fun i j ↦ congrFun (congrFun (hcube M hM.2).1 i) j
      have h4 := fun i j ↦ congrFun (congrFun (hcube M hM.2).2 i) j
      have h5 := fun i j ↦ congrFun (congrFun (hcube _ hadj.2).1 i) j
      simp only [D, E, Matrix.map_apply, hM.1, hadj.1, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply] at h3 h4 h5
      rcases u with ⟨l, i, j⟩ | u | u
      · rw [show w (MvPolynomial.X (.moment l i j)) = 0 from hμ l i j]
        simp [p, hd.1, hd.2, Polynomial.derivative_pow]
      · rw [show w (MvPolynomial.X (.tensor u)) = _ from hQ u]
        simp [p, hd.1, hd.2, h3, h4, Polynomial.derivative_pow, Polynomial.eval_finsetSum,
          Finset.mul_sum, x, mul_assoc]
      · rw [show w (MvPolynomial.X (.cotensor u)) = _ from hD u]
        simp [p, hd.1, hd.2, h5, Polynomial.derivative_pow, Polynomial.eval_finsetSum,
          Finset.mul_sum, x, mul_left_comm]
    simp only [hy, mul_assoc, ← Finset.mul_sum] at key
    refine (hw.eq_sum_mul_pderiv P).trans ?_
    simpa [MvPolynomial.aeval_eq_eval] using key
  · have h4 := fun i j ↦ congrFun (congrFun (hcube M hM.2).2 i) j
    have h6 := fun i j ↦ congrFun (congrFun (hcube _ hadj.2).2 i) j
    simp only [E, Matrix.map_apply] at h4 h6
    rcases u with ⟨l, i, j⟩ | u | u <;>
      simp [p, hd.1, h4, h6, Polynomial.eval_finsetSum, Matrix.one_apply]
  · -- the translate lies in the fibre
    have hs' : d.eval s ≠ 0 := fun h ↦ hs (by simp [h])
    let Ms : Matrix (Fin 3) (Fin 3) ℂ := (Polynomial.aeval s).mapMatrix M
    have hMs : Ms = 1 + s • Y := by
      ext i j
      simp [Ms, M, Matrix.one_apply, apply_ite (Polynomial.eval s), mul_comm s]
    have hdet : Ms.det = d.eval s := (AlgHom.map_det (Polynomial.aeval s) M).symm
    let A := ((d.eval s) ^ 2)⁻¹ • Ms.adjugate ^ 3
    have hA : A.det = 1 := by
      simp [A, det_adjugate, hdet, ← pow_mul]
      field_simp
    have hA' : A.adjugate = (d.eval s)⁻¹ • Ms ^ 3 := by
      simp [A, adjugate_smul, adjugate_pow, adjugate_adjugate, hdet, smul_pow, smul_smul]
      congr 1
      field_simp
    have hAμ : A.adjugate * momentMatrix x 0 * A = momentMatrix x 0 := by
      have hc : Commute (momentMatrix x 0) (A.adjugate) := by
        rw [hA', hMs]
        exact (((Commute.one_right _).add_right
          (Commute.smul_right (show Commute (momentMatrix x 0) Y from hcomm.symm) s)).pow_right
            3).smul_right _
      rw [← hc.eq, Matrix.mul_assoc, adjugate_mul, hA, one_smul, Matrix.mul_one]
    have hy : ∀ u, (p u).eval s / (d ^ 2).eval s = legVar 0 A x u := fun u ↦ by
      rcases u with ⟨l, i, j⟩ | u | u
      · simp only [legVar, p]
        split_ifs with hl
        · subst hl
          rw [hAμ]
          simp [momentMatrix, hs']
        · simp [hs']
      · simp only [legVar, p, hA']
        rw [show Ms ^ 3 = ((Polynomial.aeval s).mapMatrix (M ^ 3)) from (map_pow _ M 3).symm]
        simp [Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp
      · simp only [legVar, p, A]
        rw [show Ms.adjugate ^ 3 = (Polynomial.aeval s).mapMatrix (M.adjugate ^ 3) by
          rw [map_pow, AlgHom.map_adjugate]]
        simp [Polynomial.eval_finsetSum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp
    simp only [hy]
    let h : SpecialLinearGroup (Fin 3) ℂ := ⟨A, hA⟩
    have hh : ∀ Q, MvPolynomial.aeval (legVar 0 A x) Q = MvPolynomial.aeval x (legAct 0 h Q) :=
      DFunLike.congr_fun (g := (MvPolynomial.aeval x).comp (legAct 0 h))
        (MvPolynomial.algHom_ext fun u ↦ by
          rw [AlgHom.comp_apply, algHom_legAct_X, MvPolynomial.aeval_X]
          simp [h, Function.comp_def, Algebra.algebraMap_self])
    let χ' : PantsFunctions →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ pantsIdeal
      (MvPolynomial.aeval (legVar 0 A x)) fun Q hQ' ↦ by
        rw [hh, ← hmk]
        simp [Ideal.Quotient.eq_zero_iff_mem.2 (legAct_mem_pantsIdeal 0 h hQ')]
    have hχ' := hf χ' fun l i j ↦ by
      refine (MvPolynomial.aeval_X _ _).trans ?_
      simp only [legVar]
      split_ifs with hl
      · subst hl
        rw [hAμ]
        rfl
      · rfl
    rw [← MvPolynomial.aeval_eq_eval]
    exact hχ'

end Tame

end GarsideBaxter.MooreTachikawa.SlThree
