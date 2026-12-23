/-
Terms of order zero in coordinates that depend on the point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.JetChange

/-!
# Pulled back terms of order zero

An equation `∂U/∂s + j ∂U/∂t + b = 0` with a term `b` of order zero becomes, in coordinates
`U = P (x, η)` along a piece of the strip, one with the coefficients of `j` and one term more, the
fibre derivative of `P` applied backwards to `b`.  If `b` is the value of the equation at a one-form
of the source that changes with the coordinates, then so does the pulled back equation, by the
same factor.

## Main definitions

* `BorderedFloer.Strips.pullTerm`: the pulled back term.

## Main results

* `BorderedFloer.Strips.pulled_equation_term`: the pulled back equation.
* `BorderedFloer.Strips.pullTerm_change`: its change from one chart to another.
-/

open scoped ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

section General

variable {d : ℕ} {Q : Type*}

/-- The term `b` of order zero in the coordinates `P`. -/
def pullTerm (P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)) (b : TR.ZeroCoeff d Q) : TR.ZeroCoeff d Q :=
  fun x z =>
  (fderiv ℝ (P x) z.2).inverse (b x (z.1, P x z.2))

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {S : Set (ℝ × ℝ)} {B : Set (Fin d → ℂ)}
  {P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)} {j : TR.LeadCoeff d Q} {b : TR.ZeroCoeff d Q}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- A further term of order zero is a summand of the equation. -/
theorem jetExpr_add (a : TR.LeadCoeff d Q) (b b' : TR.ZeroCoeff d Q) (x : ℝ × ℝ)
    (z : Q × TR.Jet d) :
    TR.jetExpr a (b + b') x z = TR.jetExpr a b x z + b' x (z.1, z.2.1) := by
  simp only [TR.jetExpr, Pi.add_apply, add_assoc]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- **The pulled back equation** with a term of order zero. -/
theorem pulled_equation_term (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {η : ℝ × ℝ → (Fin d → ℂ)} {x : ℝ × ℝ}
    (hx : x ∈ S) (hη : MapsTo η S B) (hd : DifferentiableWithinAt ℝ η S x) (c : Q) :
    fderivWithin ℝ (fun y => P y (η y)) S x (1, 0) +
        j x (c, P x (η x)) (fderivWithin ℝ (fun y => P y (η y)) S x (0, 1)) + b x (c, P x (η x)) =
      fderiv ℝ (P x) (η x) (TR.jetExpr (pullLead P j) (pullZero S P j + pullTerm P b) x
        (c, η x, fderivWithin ℝ η S x (1, 0), fderivWithin ℝ η S x (0, 1))) := by
  rw [jetExpr_add, map_add, ← pulled_equation hS hB hP hinv hx hη hd c]
  simp only [pullTerm, (hinv x hx _ (hη hx)).self_apply_inverse]

/-- The pulled back term is smooth. -/
theorem contDiffOn_pullTerm (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {U : Set Q} {T : Set (Fin d → ℂ)}
    (hPT : ∀ x ∈ S, ∀ v ∈ B, P x v ∈ T)
    (hb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => b q.1 q.2) (S ×ˢ U ×ˢ T)) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => pullTerm P b q.1 q.2) (S ×ˢ U ×ˢ B) := by
  obtain ⟨-, hi, hv⟩ := contDiffOn_fibre hS hB hP hinv (U := U)
  exact hi.clm_apply (hb.comp (contDiffOn_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hv))
      fun q hq => ⟨hq.1, hq.2.1, hPT _ hq.1 _ hq.2.2⟩)

end General

/-- The value of the equation of a deformed source at the linear map `M`. -/
def deformedValue (A S M : ℂ →L[ℝ] ℂ) : ℂ :=
  M 1 + deformedLead A S (M Complex.I)

/-- **The change of the pulled back term** of a one-form. -/
theorem pullTerm_change {Qi Qk : Type*} [NormedAddCommGroup Qi] [NormedSpace ℝ Qi]
    [NormedAddCommGroup Qk] [NormedSpace ℝ Qk] {Pi Pk : ℝ × ℝ → (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    {bi : TR.ZeroCoeff 1 Qi} {bk : TR.ZeroCoeff 1 Qk} {x y : ℝ × ℝ} {vi vk : Fin 1 → ℂ} {qi : Qi}
    {qk : Qk} {A A' S S' G D : ℂ →L[ℝ] ℂ} {c : ℂ} (hA : ∀ v, A (A v) = -v)
    (hA' : ∀ v, A' (A' v) = -v) (hS : ∀ v, S (S v) = -v) (hc : c ≠ 0)
    (hSc : ∀ v, c * S' v = S (c * v)) (hG : ∀ v, A' (G v) = G (A v))
    (hPi : (fderiv ℝ (Pi y) vi).IsInvertible)
    (hbi : bi y (qi, Pi y vi) = scalarEquiv.symm (deformedValue A S D))
    (hbk : bk x (qk, Pk x vk) = scalarEquiv.symm
      (deformedValue A' S' (G.comp (D.comp (c • ContinuousLinearMap.id ℝ ℂ))))) :
    pullTerm Pk bk x (qk, vk) = pulledFactor (fderiv ℝ (Pi y) vi) (fderiv ℝ (Pk x) vk)
      (valueFactor A S c G) (pullTerm Pi bi y (qi, vi)) := by
  have h := deformedValue_change hA hA' hS hc hSc hG D
  simp only [pullTerm, pulledFactor, ContinuousLinearMap.comp_apply, hPi.self_apply_inverse,
    hbi, hbk]
  congr 1
  apply scalarEquiv.injective
  rw [scalarEquiv_scalarMap, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, deformedValue, deformedValue, ← h]
  simp

end BorderedFloer.Strips
