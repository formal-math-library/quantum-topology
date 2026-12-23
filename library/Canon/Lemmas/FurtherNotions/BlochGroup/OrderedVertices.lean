import Canon.Hyperbolic.RefinedBlochInvariant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Bloch invariant as a sum of cross-ratios without signs

The class of a degree-one ideal triangulation is defined with the tetrahedra in the order of their
vertices, a sign recording whether this order agrees with the orientation.  Neumann and Yang take
the vertices of each ideal simplex in an order that agrees with the orientation and add up the
symbols of the cross-ratios.  Both sums are the same, whichever such orders are taken, since over
`ℂ` the five-term relations alone make the symbol change its sign with every exchange of vertices.

## Main results

* `PreBloch.symbol_shape_comp`: permuting the vertices of an ideal tetrahedron multiplies the
  symbol of its cross-ratio by the sign of the permutation.
* `Hyperbolic.DegreeOneTriangulation.blochClass_eq_sum_shape`: the class is the sum of the symbols
  of the cross-ratios for orders of the vertices that agree with the orientation.
-/

noncomputable section

namespace PreBloch

/-- The symbol of a complex number, zero at `0` and `1`. -/
def symbolAt : ℂ → Group :=
  Function.extend (Subtype.val : Shape → ℂ) Group.symbol 0

/-- At a shape this is the symbol. -/
theorem symbolAt_coe (z : Shape) : symbolAt z = Group.symbol z :=
  Subtype.val_injective.extend_apply _ _ z

/-- The five-term relation. -/
theorem sum_symbolAt (x : Fin 5 → OnePoint ℂ) (hx : Function.Injective x) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • symbolAt (crossRatio (x (i.succAbove 0)) (x (i.succAbove 1))
      (x (i.succAbove 2)) (x (i.succAbove 3))) = 0 := by
  have h : (QuotientAddGroup.mk' fiveTermRelations) (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      Finsupp.single (shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)) 1) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)
  rw [map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_zsmul]
  exact congrArg _ (symbolAt_coe (shape (x ∘ i.succAbove) _))

open OnePoint in
/-- The relation for two orders of the first two points. -/
theorem symbolAt_add_inv_relation {c d e : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : symbolAt (d / e) + symbolAt (e / d) +
      (symbolAt (c / d) + symbolAt (d / c)) = symbolAt (c / e) + symbolAt (e / c) := by
  have h := sum_symbolAt ![∞, (0 : ℂ), c, d, e] fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
  have h' := sum_symbolAt ![(0 : ℂ), ∞, c, d, e] fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all
  simp [Fin.sum_univ_five, Fin.succAbove, crossRatio, det, coord] at h h'
  linear_combination (norm := module) h + h'

/-- The symbol vanishes outside the shapes. -/
theorem symbolAt_eq_zero {z : ℂ} (hz : ¬(z ≠ 0 ∧ z ≠ 1)) : symbolAt z = 0 :=
  Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hz (hw ▸ w.2)

/-- Inversion changes the sign of a symbol. -/
theorem symbolAt_inv (z : ℂ) : symbolAt z⁻¹ = -symbolAt z := by
  by_cases hz : z ≠ 0 ∧ z ≠ 1
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    have h₀ : s ≠ 0 := fun h => hz.1 (by simp [h])
    have h₁ : s ≠ 1 := fun h => hz.2 (by simp [h])
    have h := symbolAt_add_inv_relation h₀ one_ne_zero hz.1 h₁
      (fun h => h₁ (mul_left_cancel₀ h₀ (by linear_combination -h))) hz.2.symm
    have e : s / s ^ 2 = s⁻¹ := by field_simp
    have e' : s ^ 2 / s = s := by field_simp
    rw [one_div, div_one, div_one, one_div, e, e'] at h
    linear_combination (norm := module) h
  · rw [symbolAt_eq_zero hz, symbolAt_eq_zero fun h => hz (by simpa using h), neg_zero]

open OnePoint in
/-- The relation for two orders of the second and the third point. -/
theorem symbolAt_add_relation {z w : ℂ} (hz : z ≠ 0 ∧ z ≠ 1) (hw : w ≠ 0 ∧ w ≠ 1) (h : z ≠ w) :
    symbolAt z + symbolAt (z / (z - 1)) = symbolAt w + symbolAt (w / (w - 1)) := by
  have r := sum_symbolAt ![∞, (0 : ℂ), (1 : ℂ), (z⁻¹ : ℂ), (w⁻¹ : ℂ)] fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have r' := sum_symbolAt ![∞, (1 : ℂ), (0 : ℂ), (z⁻¹ : ℂ), (w⁻¹ : ℂ)] fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simp [Fin.sum_univ_five, Fin.succAbove, crossRatio, det, coord] at r r'
  have e : ∀ {u : ℂ}, u ≠ 0 → (1 - u⁻¹)⁻¹ = u / (u - 1) := fun {u} hu => by
    rw [inv_eq_one_div u, one_sub_div hu, inv_div]
  rw [← inv_div, symbolAt_inv, e hz.1, e hw.1] at r'
  linear_combination (norm := module) r + r'

/-- The symbol of `z / (z - 1)` is minus the symbol of `z`. -/
theorem symbolAt_div_sub_one (z : ℂ) : symbolAt (z / (z - 1)) = -symbolAt z := by
  by_cases hz : z ≠ 0 ∧ z ≠ 1
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by decide)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 - w + 1 = 0 := ⟨(1 + s) / 2, by linear_combination hs / 4⟩
    have h₀ : w ≠ 0 := fun h => by simp [h] at hw
    have h₁ : w ≠ 1 := fun h => by simp [h] at hw
    have h : symbolAt w + symbolAt (w / (w - 1)) = 0 := by
      have e : w / (w - 1) = w⁻¹ := by
        rw [div_eq_iff (sub_ne_zero.2 h₁), ← mul_right_inj' h₀]
        field_simp
        linear_combination hw
      rw [e, symbolAt_inv, add_neg_cancel]
    by_cases hzw : z = w
    · exact eq_neg_of_add_eq_zero_right (hzw ▸ h)
    · exact eq_neg_of_add_eq_zero_right ((symbolAt_add_relation hz ⟨h₀, h₁⟩ hzw).trans h)
  · have hz' : z = 0 ∨ z = 1 := by simpa only [not_and_or, not_not] using hz
    rw [symbolAt_eq_zero hz, symbolAt_eq_zero fun h => h.1 ?_, neg_zero]
    rcases hz' with rfl | rfl <;> simp

/-- An exchange of neighbouring vertices changes the sign of the symbol. -/
theorem symbol_shape_comp_swap (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) (i : Fin 3) :
    Group.symbol (shape (v ∘ Equiv.swap i.castSucc i.succ) (hv.comp (Equiv.injective _))) =
      -Group.symbol (shape v hv) := by
  rw [← symbolAt_coe, ← symbolAt_coe]
  fin_cases i
  · change symbolAt (crossRatio (v 1) (v 0) (v 2) (v 3)) =
      -symbolAt (crossRatio (v 0) (v 1) (v 2) (v 3))
    rw [← symbolAt_inv, crossRatio, crossRatio, inv_div]
  · change symbolAt (crossRatio (v 0) (v 2) (v 1) (v 3)) =
      -symbolAt (crossRatio (v 0) (v 1) (v 2) (v 3))
    have hv' : Function.Injective ![v 0, v 1, v 2, v 3] := by
      rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
    have n : det (v 3) (v 1) * det (v 2) (v 0) ≠ 0 := mul_ne_zero
      (mt (det_eq_zero_iff _ _).1 (hv.ne (by decide)))
      (mt (det_eq_zero_iff _ _).1 (hv.ne (by decide)))
    rw [← symbolAt_div_sub_one, ← neg_sub 1 (crossRatio (v 0) _ _ _), (crossRatio_spec hv').2.2,
      ← neg_div, crossRatio, crossRatio, div_div_div_cancel_right₀ n, ← neg_div_neg_eq]
    congr 2 <;> simp only [det] <;> ring
  · change symbolAt (crossRatio (v 0) (v 1) (v 3) (v 2)) =
      -symbolAt (crossRatio (v 0) (v 1) (v 2) (v 3))
    rw [← symbolAt_inv, crossRatio, crossRatio, inv_div, mul_comm, mul_comm (det (v 2) (v 1))]

/-- Permuting the vertices of an ideal tetrahedron multiplies the symbol of its shape by the sign
of the permutation. -/
theorem symbol_shape_comp (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 4)) :
    Group.symbol (shape (v ∘ σ) (hv.comp σ.injective)) =
      (Equiv.Perm.sign σ : ℤ) • Group.symbol (shape v hv) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) :=
    Equiv.Perm.mclosure_swap_castSucc_succ 3 ▸ Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction_right with
  | one => simp
  | mul_right τ _ s hs ih =>
    obtain ⟨i, rfl⟩ := hs
    have h := symbol_shape_comp_swap (v ∘ τ) (hv.comp τ.injective) i
    rw [ih] at h
    refine h.trans ?_
    rw [map_mul, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne, mul_neg_one, Units.val_neg,
      neg_smul]

end PreBloch

open PreBloch

/-- **The Bloch invariant.**  Let the vertices of each tetrahedron be taken in an order that agrees
with the orientation of the gluing.  Then the class is `∑ [zⱼ]`, where `zⱼ` is the cross-ratio of
the `j`-th ideal simplex in that order. -/
theorem Hyperbolic.DegreeOneTriangulation.blochClass_eq_sum_shape
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (R : Hyperbolic.DegreeOneTriangulation Γ)
    (σ : Fin R.gluing.numTet → Equiv.Perm (Fin 4))
    (hσ : ∀ t, (Equiv.Perm.sign (σ t) : ℤ) = R.sign t) :
    R.blochClass = ∑ t, Group.symbol (shape (R.idealization.point t ∘ σ t)
      ((R.idealization.distinct t).comp (σ t).injective)) :=
  Finset.sum_congr rfl fun t _ => by
    rw [symbol_shape_comp, hσ]
    rfl
