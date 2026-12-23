/-
The trinion of SL₃ is tame on the part u = 0 of the cell.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Cell
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellMoments
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations

/-!
# Tameness where the first rows vanish

Up to a power of `t` every function is a polynomial in the coordinates of the cell.  A tangent
vector killing the moments at a point with `u = 0` is tangent to the part `u = 0` and `h` constant,
whose points have the moments `cellMoment`; there the kernel is spanned by tangents of rational
curves in the fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_cell`: tameness at these points.
-/

noncomputable section

open MvPolynomial Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {P : PoissonAlgebra ℂ PantsFunctions}
  (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
include hP

/-- The trinion is tame where the corner of the tensor is not zero and the first rows of the
moments are zero off the diagonal. -/
theorem eq_zero_of_cell {χ : PantsFunctions →ₐ[ℂ] ℂ} {v : PantsFunctions →ₗ[ℂ] ℂ}
    (hv : IsTangentAt χ v) (hμ : ∀ l i j, v (coord (.moment l i j)) = 0)
    (ht : χ (coord (.tensor 0)) ≠ 0)
    (hu : ∀ l (i : Fin 2), χ (coord (.moment l 0 i.succ)) = 0) {f : PantsFunctions}
    (hf : ∀ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ l i j, χ' (coord (.moment l i j)) = χ (coord (.moment l i j))) → χ' f = 0) :
    v f = 0 := by
  classical
  let c (i : CellVar) : PantsFunctions := coord (cellVar i)
  set h := χ (c .h)
  set t := χ (c .t)
  have ht' : t ≠ 0 := ht
  set dt := v (c .t)
  let w : Fin 3 → Fin 2 → ℂ := fun l i ↦ χ (c (.v l i)) / t
  let dw : Fin 3 → Fin 2 → ℂ := fun l i ↦ (v (c (.v l i)) - w l i * dt) / t
  let z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ .of fun i j ↦ χ (c (.z ![i, j, a]))
  let dz : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ .of fun i j ↦ v (c (.z ![i, j, a]))
  let σ : CellVar → MvPolynomial SliceVar ℂ
    | .t => X (.inr (.inr 0))
    | .v l i => X (.inr (.inr 0)) * X (.inl (l, i))
    | .u _ _ => 0
    | .z k => X (.inr (.inl (k 2, k 0, k 1)))
    | .h => C h
  set x := slicePoint w z t t⁻¹
  set y := slicePoint dw dz dt (-dt / t ^ 2)
  let D : MvPolynomial SliceVar ℂ →ₗ[ℂ] ℂ :=
    ∑ u, y u • ((aeval x : MvPolynomial SliceVar ℂ →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (pderiv u).toLinearMap)
  have hD : ∀ g, D g = ∑ u, y u * eval x (pderiv u g) := fun g ↦ by simp [D, aeval_eq_eval]
  have hDt : IsTangentAt (aeval x) D := fun a b ↦ by
    simp only [hD, Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_eq_eval, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hDX : ∀ u, D (X u) = y u := fun u ↦ by
    rw [hD, Finset.sum_eq_single u (fun v _ hv ↦ by simp [pderiv_X, hv.symm])
      fun e ↦ absurd (Finset.mem_univ u) e]
    simp
  have hval : ∀ i, eval x (σ i) = χ (c i) := by
    rintro (_ | ⟨l, i⟩ | ⟨l, i⟩ | k | _)
    · simp [σ, x, slicePoint, scaledPoint, t]
    · simp [σ, x, slicePoint, scaledPoint, w]
      field_simp
    · simpa [σ, c, cellVar] using (hu l i).symm
    · simp [σ, x, slicePoint, scaledPoint, z]
      congr
      funext r
      fin_cases r <;> rfl
    · simp [σ, h]
  have hder : ∀ i, D (σ i) = v (c i) := by
    rintro (_ | ⟨l, i⟩ | ⟨l, i⟩ | k | _)
    · simp [σ, hDX, y, slicePoint, scaledPoint, dt]
    · simp only [σ, hDt _ _, hDX]
      simp [x, y, slicePoint, scaledPoint, w, dw]
      field_simp
      ring
    · simpa [σ, c, cellVar] using (hμ l 0 i.succ).symm
    · simp [σ, hDX, y, slicePoint, scaledPoint, dz]
      congr
      funext r
      fin_cases r <;> rfl
    · simpa [σ, hD, c, cellVar] using (hμ 0 0 0).symm
  -- the derivatives of polynomials in the coordinates of the cell
  have hchain : ∀ G, D (aeval σ G) = v (aeval c G) := fun G ↦ by
    have h₁ : IsTangentAt ((aeval x).comp (aeval σ)) (D ∘ₗ (aeval σ : _ →ₐ[ℂ] _).toLinearMap) :=
      fun a b ↦ (congrArg D (map_mul (aeval σ) a b)).trans (hDt _ _)
    have h₂ : IsTangentAt (χ.comp (aeval c)) (v ∘ₗ (aeval c : _ →ₐ[ℂ] _).toLinearMap) :=
      fun a b ↦ (congrArg v (map_mul (aeval c) a b)).trans (hv _ _)
    refine (h₁.eq_sum_mul_pderiv G).trans (Eq.trans ?_ (h₂.eq_sum_mul_pderiv G).symm)
    rw [comp_aeval, comp_aeval, show (fun i ↦ aeval x (σ i)) = fun i ↦ χ (c i) from funext hval]
    simp [hder]
  -- the points of this part of the cell
  have hpt : ∀ w' z' t', t' ≠ 0 → ∃ χ' : PantsFunctions →ₐ[ℂ] ℂ,
      (∀ G : MvPolynomial CellVar ℂ, eval (slicePoint w' z' t' t'⁻¹) (aeval σ G) = χ' (aeval c G)) ∧
      χ' (c .t) = t' ∧ ∀ l i j, χ' (coord (.moment l i j)) = cellMoment h w' z' t'⁻¹ l i j := by
    intro w' z' t' hne
    obtain ⟨χ', hχ', -⟩ := existsUnique_cellPoint hP
      (fun i ↦ eval (slicePoint w' z' t' t'⁻¹) (σ i))
      (isUnit_iff_ne_zero.2 (by simpa [σ, slicePoint, scaledPoint] using hne))
    refine ⟨χ', fun G ↦ ?_, by simpa [σ, slicePoint, scaledPoint, c] using hχ' .t, fun l i j ↦ ?_⟩
    · rw [← aeval_eq_eval, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval,
        funext hχ']
      rfl
    obtain ⟨r₁, r₂, r₃⟩ := relations_ofCoord χ'
    set T := Triple.ofCoord (χ' ∘ coord)
    have hT : T.tensor 0 0 0 = t' := by
      simpa [σ, slicePoint, scaledPoint, T, Triple.ofCoord, cellVar] using
        (congrArg (fun u ↦ χ' (coord (.tensor u))) (vecCons_three_eta (0 : Fin 3 → Fin 3))).trans
          (hχ' .t)
    have hvT : ∀ (l : Fin 3) (i : Fin 2),
        χ' (coord (.tensor (Function.update (0 : Fin 3 → Fin 3) l i.succ))) = t' * w' l i :=
      fun l i ↦ by simpa [σ, slicePoint, scaledPoint, cellVar] using hχ' (.v l i)
    have hw : ∀ (l : Fin 3) (i : Fin 2) (u : Fin 3 → Fin 3),
        Function.update (0 : Fin 3 → Fin 3) l i.succ = u →
        w' l i = χ' (coord (.tensor u)) / T.tensor 0 0 0 := fun l i u hu ↦ by
      rw [← hu, hT, hvT, mul_div_cancel_left₀ _ hne]
    have hform := Triple.moment_eq_cellMoment r₁ r₂ r₃ (hT ▸ hne) (w := w')
      (fun l i ↦ by simpa [σ, cellVar, T, Triple.ofCoord] using hχ' (.u l i))
      (fun i ↦ hw 0 i _ (funext fun r ↦ by fin_cases r <;> rfl))
      (fun i ↦ hw 1 i _ (funext fun r ↦ by fin_cases r <;> rfl))
      (fun i ↦ hw 2 i _ (funext fun r ↦ by fin_cases r <;> rfl)) l
    have hz : T.innerSlices = z' := by
      funext a
      ext i j
      refine Eq.trans ?_ ((hχ' (.z ![i, j, a])).trans (by simp [σ, slicePoint, scaledPoint]))
      simp only [Triple.innerSlices, T, Triple.ofCoord, Matrix.of_apply, Function.comp_apply,
        cellVar]
      exact congrArg (fun u ↦ χ' (coord (.cotensor u))) (funext fun r ↦ by fin_cases r <;> rfl)
    have hh : T.moment 0 0 0 = h := by
      simpa [σ, cellVar, T, Triple.ofCoord] using hχ' .h
    rw [hT, hz, hh] at hform
    exact congrFun (congrFun hform i) j
  -- the moments and the function as polynomials
  obtain ⟨G, N, hG⟩ := exists_cellPolynomial hP f
  choose M k hM using fun l i j ↦ exists_cellPolynomial hP (coord (.moment l i j))
  have hpow : ∀ n : ℕ, D (X (.inr (.inr 1)) ^ n) = n * t⁻¹ ^ (n - 1) * (-dt / t ^ 2) ∧
      v (c .t ^ n) = n * t ^ (n - 1) * dt := fun n ↦ by
    induction n with
    | zero => simp [hDt.map_one_eq_zero, hv.map_one_eq_zero]
    | succ n ih =>
      rcases n with _ | n
      · simp [hDX, y, slicePoint, scaledPoint, dt]
      · constructor
        · rw [pow_succ, hDt, ih.1, hDX]
          simp [x, y, slicePoint, scaledPoint, pow_succ]
          ring
        · rw [pow_succ, hv, ih.2]
          simp [pow_succ, t, dt]
          ring
  let Q l i j : MvPolynomial SliceVar ℂ := X (.inr (.inr 1)) ^ k l i j * aeval σ (M l i j)
  have hQ : ∀ l i j w' z' t', t' ≠ 0 →
      eval (slicePoint w' z' t' t'⁻¹) (Q l i j) = cellMoment h w' z' t'⁻¹ l i j := by
    intro l i j w' z' t' hne
    obtain ⟨χ', hσ, htc, hm⟩ := hpt w' z' t' hne
    have e := congrArg χ' (hM l i j)
    rw [map_mul, map_pow, show χ' (coord (cellVar .t)) = t' from htc, hm] at e
    simp only [Q, map_mul, map_pow, eval_X, hσ]
    rw [show aeval c (M l i j) = aeval (coord ∘ cellVar) (M l i j) from rfl, ← e, ← mul_assoc,
      ← mul_pow]
    simp [slicePoint, scaledPoint, hne]
  have hker : ∀ l i j, D (Q l i j) = 0 := fun l i j ↦ by
    have eM : aeval c (M l i j) = c .t ^ k l i j * coord (.moment l i j) := (hM l i j).symm
    rw [show Q l i j = X (.inr (.inr 1)) ^ k l i j * aeval σ (M l i j) from rfl, hDt, hchain, eM,
      hv, hμ, (hpow _).1, (hpow _).2, show aeval x (aeval σ (M l i j)) = χ (aeval c (M l i j)) from
        DFunLike.congr_fun (show (aeval x).comp (aeval σ) = χ.comp (aeval c) by
          rw [comp_aeval, comp_aeval]; exact congrArg _ (funext hval)) _, eM, map_mul, map_pow]
    rcases Nat.eq_zero_or_pos (k l i j) with e | e
    · simp [e]
    · obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le e
      simp [e, x, slicePoint, scaledPoint, t, pow_add, inv_pow]
      field_simp
      ring
  have key := eq_zero_of_cellSlice Q hQ ht' (w := w) (dw := dw) (z := z) (dz := dz) (dt := dt)
    (fun l i j ↦ by rw [← hD]; exact hker l i j) (g := aeval σ G) fun w' z' t' hne he ↦ by
      obtain ⟨χ', hσ, htc, hm⟩ := hpt w' z' t' hne
      obtain ⟨χ₀, hσ₀, htc₀, hm₀⟩ := hpt w z t ht'
      have hsame : χ = χ₀ := (existsUnique_cellPoint hP (fun i ↦ χ (c i))
        (isUnit_iff_ne_zero.2 ht')).unique (fun _ ↦ rfl) fun i ↦ by
          rw [← hval]
          simpa using (hσ₀ (X i)).symm
      rw [hσ, show aeval c G = aeval (coord ∘ cellVar) G from rfl, ← hG, map_mul, hf χ'
        fun l i j ↦ ?_, mul_zero]
      rw [hm, ← hQ _ _ _ _ _ _ hne, he, hQ _ _ _ _ _ _ ht', hsame, hm₀]
  rw [← hD, hchain, show aeval c G = aeval (coord ∘ cellVar) G from rfl, ← hG, hv, hf χ
    fun _ _ _ ↦ rfl, mul_zero, add_zero, map_pow] at key
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero N ht')

end GarsideBaxter.MooreTachikawa.SlThree
