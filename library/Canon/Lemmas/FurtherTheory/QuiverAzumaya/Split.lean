/-
Representations of a quiver split along its greatest arrows.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FamilyHom
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Ungauge

/-!
# Splitting a representation along the greatest arrows

Let the arrows in `p` be greater than the others.  The moment matrices are the products of those of
the two sets of arrows.  If those of `p` have invertible corner blocks, then the matrices of the
other arrows are a gauge transform of a family that commutes with the matrices of `p`.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] [Fintype Q.I₁] {d : Q.I₀ → ℕ} {B : Type*} [Ring B] [Algebra k B]
  {p p' : Q.I₁ → Prop} [DecidablePred p] [DecidablePred p'] (hc : ∀ e, p' e ↔ ¬ p e)
  (hord : ∀ e f, p' e → p f → e < f)

section Moment

variable {c : k} {G : Q.MatrixFamily d B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

omit [DecidableEq Q.I₀] in
include hc hord in
/-- The descending list of the arrows begins with those in `p`. -/
theorem sort_reverse_split : (Finset.univ : Finset Q.I₁).sort.reverse =
    (Finset.univ : Finset {e // p e}).sort.reverse.map Subtype.val ++
      (Finset.univ : Finset {e // p' e}).sort.reverse.map Subtype.val := by
  have hp : (Finset.univ : Finset Q.I₁).sort.reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise
  refine List.Pairwise.eq_of_mem_iff hp (List.pairwise_append.2 ⟨List.pairwise_map.2
    (List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise), List.pairwise_map.2
    (List.pairwise_reverse.2 (Finset.sortedLT_sort _).pairwise), ?_⟩) fun a => ?_
  · simp only [List.mem_map, Subtype.exists, exists_and_right, exists_eq_right]
    rintro a ⟨ha, -⟩ b ⟨hb, -⟩
    exact hord b a hb ha
  · simp [hc, em]

include hc hord in
/-- **The moment matrices are products of those of the two sets of arrows.** -/
theorem momentProduct_split (v : Q.I₀) : momentProduct c G Gs Gt v =
    momentProduct (Q := subquiver Q p) c (restrictFamily p G) (fun e => Gs e.1) (fun e => Gt e.1) v *
      momentProduct (Q := subquiver Q p') c (restrictFamily p' G) (fun e => Gs e.1)
        (fun e => Gt e.1) v := by
  rw [momentProduct, sort_reverse_split hc hord, List.map_append, List.prod_append, List.map_map,
    List.map_map]
  rfl

end Moment

section Commuting

variable {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

include hc hord in
/-- **A representation splits into two commuting ones** if the moment matrices of the greater arrows
have invertible corner blocks. -/
theorem exists_commute_of_hasCorners (h : IsLocalizedFamily q G Gs Gt)
    (h₁ : ∀ v, HasCorners (momentProduct (Q := subquiver Q p) ((q : k) - ↑q⁻¹) (restrictFamily p G)
      (fun e => Gs e.1) (fun e => Gt e.1) v))
    (h₂ : ∀ v, HasCorners (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)) {m : ℕ}
    (hq : q ^ (2 * m + 1) = 1) :
    ∃ (π₁ : DetLocalizedQuantumQuiverAlgebra q (subquiver Q p) d →ₐ[k] B)
      (π₂ : DetLocalizedQuantumQuiverAlgebra q (subquiver Q p') d →ₐ[k] B),
      (∀ a b, Commute (π₁ a) (π₂ b)) ∧ (∀ v, HasCorners (momentValue π₁ v)) ∧
        ∀ v, HasCorners (momentValue π₂ v) := by
  obtain ⟨π₁, hg₁, hμ₁⟩ := exists_algHom_of_isLocalizedFamily (h.restrict p)
  have hc₁ : ∀ v, HasCorners (momentValue π₁ v) := fun v => by rw [hμ₁]; exact h₁ v
  choose U U' L L' hUL using fun v => (hc₁ v).exists_isUpperLower
  set S : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B := fun v => gaussMat (U v) (L' v) m with hSdef
  set S' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B := fun v =>
    Matrix.diagonal (fun i => U' v i i ^ m) * L v with hS'def
  have hS : IsExchangeFamily d q S S' := isExchangeFamily_gaussMat hUL hq
  have hI : ∀ x, Intertwines q S (restrictFamily p G x) := fun x => by
    rw [← hg₁ x]
    exact intertwines_gaussMat hUL hq fun v σ => isGauged_detLambdaHom_gen v σ x
  let H : (subquiver Q p').MatrixFamily d B :=
    gaugeFamily (Q := subquiver Q p') S' S (restrictFamily p' G)
  have hH : gaugeFamily (Q := subquiver Q p') S S' H = restrictFamily p' G := funext fun x => by
    change S _ * (S' _ * restrictFamily p' G x * S _) * S' _ = _
    simp only [Matrix.mul_assoc, hS.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hS.mul_inv, Matrix.one_mul]
  have hHG : ∀ x y i j a b, Commute (H x i j) (restrictFamily p G y a b) := fun x y =>
    commute_of_isBraidPair hS (hI y) (by
      have e' := congrFun hH x
      change S _ * H x * S' _ = _ at e'
      rw [e']
      rcases x with e | e <;> rcases y with f | f
      exacts [h.braid (.inl e.1) (.inl f.1) (hord _ _ e.2 f.2),
        h.braid (.inl e.1) (.inr f.1) (hord _ _ e.2 f.2),
        h.braid (.inr e.1) (.inl f.1) (hord _ _ e.2 f.2),
        h.braid (.inr e.1) (.inr f.1) (hord _ _ e.2 f.2)])
  have hHπ : ∀ x i j a, Commute (H x i j) (π₁ a) := fun x i j =>
    commute_apply_of_forall π₁ fun y a b => by
      have e := congrFun (congrFun (hg₁ y) a) b
      rw [Matrix.map_apply] at e
      rw [e]
      exact hHG x y i j a b
  have hHS : ∀ x w i j a b, Commute (H x i j) (S w a b) := fun x w i j a b => by
    have e := (hUL w).commute (z := H x i j) fun _ _ => hHπ x i j _
    have e' : S w a b = L' w a b * U w b b ^ m := Matrix.mul_diagonal _ _ _ _
    rw [e']
    exact (e a b).2.2.mul_right ((e b b).1.pow_right m)
  have h₃ := isLocalizedFamily_of_gauge (Q := subquiver Q p') hS hHS
    (hH.symm ▸ h.restrict p')
  obtain ⟨π₂, hg₂, hμ₂⟩ := exists_algHom_of_isLocalizedFamily h₃
  refine ⟨π₁, π₂, fun a => commute_apply_of_forall π₂ fun x i j => ?_, hc₁, fun v => ?_⟩
  · have e := congrFun (congrFun (hg₂ x) i) j
    rw [Matrix.map_apply] at e
    rw [e]
    exact (hHπ x i j a).symm
  · obtain ⟨eD, eD'⟩ := diagonal_pow_mul_inv hUL v m
    have hm : momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v =
        U v * L v * (S v * momentValue π₂ v * S' v) := by
      have hc' : ∀ (w : Q.I₀) (M : Matrix (Fin (d w)) (Fin (d w)) B),
          S w * (S' w * M * S w) * S' w = M := fun w M => by
        simp only [Matrix.mul_assoc, hS.mul_inv, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hS.mul_inv, Matrix.one_mul]
      rw [momentProduct_split hc hord, ← hμ₁, (hUL v).eq_mul, hμ₂,
        ← momentProduct_gauge (Q := subquiver Q p') hS, hH]
      simp only [hc']
    have e : momentValue π₂ v = Matrix.diagonal (fun i => U' v i i ^ m) * U' v *
        momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v * S v := by
      rw [hm]
      simp only [Matrix.mul_assoc, hS.inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc (U' v), (hUL v).upper'_mul, Matrix.one_mul, ← Matrix.mul_assoc (L v),
        ← Matrix.mul_assoc (Matrix.diagonal _), ← Matrix.mul_assoc (Matrix.diagonal _),
        hS.inv_mul v, Matrix.one_mul]
    rw [e]
    exact (h₂ v).mul_mul ((Matrix.blockTriangular_diagonal _).mul (hUL v).upper')
      ((hUL v).upper.mul (Matrix.blockTriangular_diagonal _))
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U' v), (hUL v).upper'_mul, Matrix.one_mul, eD'])
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), eD, Matrix.one_mul,
        (hUL v).mul_upper'])
      ((hUL v).lower'.mul (Matrix.blockTriangular_diagonal _))
      ((Matrix.blockTriangular_diagonal _).mul (hUL v).lower) (hS.mul_inv v) (hS.inv_mul v)

end Commuting

end FurtherTheory.QuiverAzumaya

end
