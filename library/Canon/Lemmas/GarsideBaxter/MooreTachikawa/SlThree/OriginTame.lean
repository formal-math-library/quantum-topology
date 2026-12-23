/-
The trinion of SL₃ is tame at the origin.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsSymmetries

/-!
# Tameness of the trinion of `SL₃` at the origin

The points of the plane near `0`, translated by diagonal matrices, run into the axis of an entry
of the tensor; the shifts and the duality carry it to the axes of all entries of the tensor and of
the cotensor.  These axes lie in the zero fibre of the moments, and with the moments their
directions are all directions.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_origin`: tameness at the origin.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The axis of the entry `(0, 0, 0)` of the tensor lies on the trinion. -/
theorem aeval_single_tensor_zero (δ : ℂ) {f : VarPolynomial} (hf : f ∈ pantsIdeal) :
    aeval (Pi.single (.tensor 0) δ : Var → ℂ) f = 0 := by
  let p : Var → Polynomial ℂ
    | .moment l i j => if i = j then Polynomial.X ^ 6 * Polynomial.C (![0, δ, -δ] i) else 0
    | .tensor u =>
      if u = fun _ ↦ 0 then Polynomial.C δ
      else if u = fun _ ↦ 1 then Polynomial.C (-2 * δ) * Polynomial.X ^ 9
      else if u = fun _ ↦ 2 then Polynomial.C δ * Polynomial.X ^ 9 else 0
    | .cotensor u =>
      if u = fun _ ↦ 0 then Polynomial.C δ * Polynomial.X ^ 12
      else if u = fun _ ↦ 1 then Polynomial.C δ * Polynomial.X ^ 3
      else if u = fun _ ↦ 2 then Polynomial.C (-2 * δ) * Polynomial.X ^ 3 else 0
  have hp : ∀ s : ℂ, s ≠ 0 → (aeval fun x ↦ (p x).eval s) f = 0 := fun s hs ↦ by
    have hdet : (diagonal ![(s ^ 2)⁻¹, s, s]).det = 1 := by
      simp [det_diagonal, Fin.prod_univ_three]
      field_simp
    let a : SpecialLinearGroup (Fin 3) ℂ := ⟨diagonal ![(s ^ 2)⁻¹, s, s], hdet⟩
    have hinv : a⁻¹.1 = diagonal ![s ^ 2, s⁻¹, s⁻¹] := by
      have hd : (diagonal ![s ^ 2, s⁻¹, s⁻¹]).det = 1 := by
        simp [det_diagonal, Fin.prod_univ_three]
        field_simp
      let a' : SpecialLinearGroup (Fin 3) ℂ := ⟨_, hd⟩
      have : a * a' = 1 := Subtype.ext (by
        show diagonal ![(s ^ 2)⁻¹, s, s] * diagonal ![s ^ 2, s⁻¹, s⁻¹] = 1
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        fin_cases i <;> simp [hs])
      rw [inv_eq_of_mul_eq_one_right this]
    have hprod : ∀ (d : Fin 3 → ℂ) (u : Fin 3 → Fin 3) m,
        ∏ l, diagonal d (u l) m = if u = fun _ ↦ m then d m ^ 3 else 0 := fun d u m ↦ by
      split_ifs with h
      · simp [h]
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
        exact Finset.prod_eq_zero (Finset.mem_univ l) (diagonal_apply_ne _ hl)
    have hprod' : ∀ (d : Fin 3 → ℂ) (u : Fin 3 → Fin 3) m,
        ∏ l, diagonal d m (u l) = if u = fun _ ↦ m then d m ^ 3 else 0 := fun d u m ↦ by
      rw [← hprod]
      exact Finset.prod_congr rfl fun l _ ↦ congrFun (congrFun (diagonal_transpose d) (u l)) m
    have hconst : ∀ m m' : Fin 3, ((fun _ : Fin 3 ↦ m) = fun _ ↦ m') ↔ m = m' :=
      fun m m' ↦ ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩
    refine Eq.trans (congrArg (fun y : Var → ℂ ↦ (aeval y) f) (funext fun x ↦ ?_))
      (mem_pantsIdeal.1 hf (fun _ ↦ a) ![0, s ^ 6 * δ, -(s ^ 6 * δ)]
        (by simp [Fin.sum_univ_three]))
    cases x with
    | moment l i j =>
      fin_cases i <;> fin_cases j <;>
        simp [p, orbitPoint, a, hinv, Fin.sum_univ_three] <;> field_simp
    | tensor u =>
      simp only [p, orbitPoint, a, hprod, Fin.sum_univ_three]
      by_cases h0 : u = fun _ ↦ 0
      · simp [h0, hconst]
        field_simp
      by_cases h1 : u = fun _ ↦ 1
      · simp [h1, hconst]
        ring
      by_cases h2 : u = fun _ ↦ 2 <;> simp [h0, h1, h2, hconst]
      ring
    | cotensor u =>
      simp only [p, orbitPoint, hinv, hprod', Fin.sum_univ_three]
      by_cases h0 : u = fun _ ↦ 0
      · simp [h0, hconst]
        ring
      by_cases h1 : u = fun _ ↦ 1
      · simp [h1, hconst]
        field_simp
      by_cases h2 : u = fun _ ↦ 2 <;> simp [h0, h1, h2, hconst]
      field_simp
      ring
  have heval : ∀ (s : ℂ) (g : VarPolynomial),
      (aeval p g).eval s = (aeval fun x ↦ (p x).eval s) g := fun s g ↦
    (DFunLike.congr_fun (comp_aeval (Polynomial.aeval (R := ℂ) s) (f := p)) g)
  have hzero : aeval p f = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs ↦ (heval s f).trans (hp s hs))
  have h0 : (Pi.single (.tensor 0) δ : Var → ℂ) = fun x ↦ (p x).eval 0 := funext fun x ↦ by
    cases x with
    | moment l i j => by_cases h : i = j <;> simp [p, h]
    | tensor u =>
      rcases eq_or_ne u 0 with rfl | h
      · simp [p, Pi.zero_def]
      · have h' : u ≠ fun _ ↦ 0 := h
        simp [p, h, h', apply_ite (Polynomial.eval (0 : ℂ))]
    | cotensor u => simp [p, apply_ite (Polynomial.eval (0 : ℂ))]
  rw [h0, ← heval, hzero, Polynomial.eval_zero]

/-- The axes of the entries of the tensor and of the cotensor lie on the trinion. -/
theorem aeval_single_eq_zero {x : Var} (hx : ∀ l i j, x ≠ .moment l i j) (δ : ℂ)
    {f : VarPolynomial} (hf : f ∈ pantsIdeal) : aeval (Pi.single x δ : Var → ℂ) f = 0 := by
  have key : ∀ (u : Fin 3 → Fin 3) (δ : ℂ) {f : VarPolynomial}, f ∈ pantsIdeal →
      aeval (Pi.single (.tensor u) δ : Var → ℂ) f = 0 := fun u δ f hf ↦ by
    have := aeval_single_tensor_zero δ (rename_shiftVar_mem_pantsIdeal (-u) hf)
    rw [aeval_rename] at this
    convert this using 2
    congr 1
    funext y
    cases y <;> simp [shiftVar, Pi.single_apply, ← eq_sub_iff_add_eq]
  cases x with
  | moment l i j => exact absurd rfl (hx l i j)
  | tensor u => exact key u δ hf
  | cotensor u =>
    have := key u (-δ) (dualHom_mem_pantsIdeal hf)
    rw [dualHom, ← AlgHom.comp_apply, comp_aeval] at this
    convert this using 2
    congr 1
    funext y
    cases y <;> simp [dualVar, Pi.single_apply, neg_ite]

/-- The trinion is tame at the origin. -/
theorem eq_zero_of_origin {χ : PantsFunctions →ₐ[ℂ] ℂ} (hχ : ∀ x, χ (coord x) = 0)
    {v : PantsFunctions →ₗ[ℂ] ℂ} (hv : IsTangentAt χ v)
    (hmoment : ∀ l i j, v (coord (.moment l i j)) = 0) {f : PantsFunctions}
    (hf : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l i j, χ' (coord (.moment l i j)) = χ (coord (.moment l i j))) → χ' f = 0) :
    v f = 0 := by
  classical
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  let π := Ideal.Quotient.mkₐ ℂ pantsIdeal
  have hv' : IsTangentAt (χ.comp π) (v ∘ₗ π.toLinearMap) := fun a b ↦
    (congrArg v (map_mul π a b)).trans (hv _ _)
  rw [show v (Ideal.Quotient.mk pantsIdeal g) = (v ∘ₗ π.toLinearMap) g from rfl,
    hv'.eq_sum_mul_pderiv]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : ∀ l i j, x ≠ .moment l i j
  · refine mul_eq_zero_of_right _ ?_
    have h := sum_mul_pderiv_eq_zero_of_line (x := (0 : Var → ℂ)) (y := Pi.single x 1) (f := g)
      fun s ↦ by
        rw [zero_add, ← Pi.single_smul', smul_eq_mul, mul_one, ← aeval_eq_eval]
        exact hf (Ideal.Quotient.liftₐ pantsIdeal (aeval (Pi.single x s : Var → ℂ))
          fun _ h ↦ aeval_single_eq_zero hx s h) fun l i j ↦ by
            rw [hχ]
            exact (aeval_X _ _).trans (Pi.single_eq_of_ne (hx l i j).symm _)
    rw [Finset.sum_eq_single x (fun u _ hu ↦ by simp [hu]) (by simp)] at h
    rw [aeval_unique (χ.comp π), show (χ.comp π) ∘ X = (0 : Var → ℂ) from funext hχ]
    simpa using h
  · push Not at hx
    obtain ⟨l, i, j, rfl⟩ := hx
    exact mul_eq_zero_of_left (hmoment l i j) _

end GarsideBaxter.MooreTachikawa.SlThree
