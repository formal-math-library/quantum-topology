/-
The pairing of the class of the module of the box with that of the module of the reversed cap.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxClass

/-!
# The pairing of the two modules of the box

For the labels `(λ, λ*)` let `L` be the module of the box and `M` a module with the graded
dimensions of the box of the reversed cap, placed on the right of both red strands. The class of
`L` is a combination of the triples, and at the graded dimensions of `M` this combination is the
inverse of the factor of the shift of a cup: contracting the vector of the cup with the lowest
line of its right end leaves the highest vector of the left end. So the Euler characteristic of
`L ⊗ M` is one monomial, with the sign `(-1) ^ 2ρ^∨(λ)` (compare Webster, Proposition 7.22).

## Main results

* `FloerLinks.Webster.exists_boxEulerPairing`
-/

noncomputable section

universe u v

open scoped LaurentPolynomial TensorProduct
open CategoryTheory MonoidalCategory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

/-- The contraction of a row of two ends by the lowest line on the right and the highest one on
the left. -/
def endContraction (D : ℕ) (a : (I → ℕ) × Bool) :
    Module.Dual ℤ[T;T⁻¹] (endRow col [(a.1, !a.2), a]).obj.V :=
  rowFun col (endTop col) [a] [[]] ∘ₗ topPart col (endLow col D (a.1, !a.2)) ∘ₗ
    (endUncons col (a.1, !a.2) [a]).hom.1

omit hQ in
/-- The functional of one end is the coefficient of its highest vector. -/
theorem rowFun_singleton (a : (I → ℕ) × Bool) (y : (endObj col a).obj.V) :
    rowFun col (endTop col) [a] [[]]
        ((endCons col a []).hom.1 (y ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) =
      endTop col a y := by
  refine (rowFun_nil_cons col _ a [] [] _).trans ((congrArg (topPart col (endTop col a))
    (endUncons_endCons col a []
      (show (endObj col a ⊗ endRow col []).obj.V from y ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])))).trans ?_)
  exact (topPart_tmul col (Y := endRow col []) (endTop col a) y
    (show (endRow col []).obj.V from (1 : ℤ[T;T⁻¹]))).trans (mul_one (endTop col a y))

omit hQ in
/-- The contraction of a vector of groups sees the right end alone. -/
theorem endContraction_rowVec (a : (I → ℕ) × Bool) (u b : List I) :
    endContraction col D a (rowVec col [(a.1, !a.2), a] [u, b]) =
      if b = [] then
        endLow col D (a.1, !a.2)
          (applyF (endObj col (a.1, !a.2)).obj u (col.signedVec (a.1, !a.2)))
      else 0 := by
  classical
  let Y := endRow col [a]
  let φ : Module.Dual ℤ[T;T⁻¹] Y.obj.V := rowFun col (endTop col) [a] [[]]
  let va : Y.obj.V := (endCons col a []).hom.1 (col.signedVec a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))
  have hφ : ∀ b : List I, φ (applyF Y.obj b va) = if b = [] then 1 else 0 := fun b => by
    have hb : applyF Y.obj b va = (endCons col a []).hom.1
        (applyF (endObj col a).obj b (col.signedVec a) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])) :=
      (congrArg (applyF Y.obj b) (one_smul ℤ[T;T⁻¹] _)).trans (one_smul ℤ[T;T⁻¹] _).symm
    rw [hb, show φ ((endCons col a []).hom.1 (applyF (endObj col a).obj b (col.signedVec a)
      ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]))) = _ from rowFun_singleton col a _]
    split_ifs with hb
    · subst hb
      exact (endTop_spec col a).1
    · have hL := isTopFunctional_endTop col fun _ _ => 0
      exact (endTop_spec col a).2 _
        (fun e => lettersWeight_map_inl_ne_zero hC (fun _ _ => 0) hb (add_eq_left.1 e)) _
        (applyF_mem (endObj col a).obj (fun _ _ => 0) b (hL.mem a))
  let G : (endObj col (a.1, !a.2) ⊗ Y).obj.V →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    φ ∘ₗ topPart col (endLow col D (a.1, !a.2))
  have key : ∀ (u : List I) {x : I → ℤ} {z : (endObj col (a.1, !a.2)).obj.V},
      z ∈ (endObj col (a.1, !a.2)).obj.weight x → ∀ b : List I,
      G (applyF (endObj col (a.1, !a.2) ⊗ Y).obj u (z ⊗ₜ[ℤ[T;T⁻¹]] applyF Y.obj b va)) =
        endLow col D (a.1, !a.2) (applyF (endObj col (a.1, !a.2)).obj u z) *
          φ (applyF Y.obj b va) := by
    intro u
    induction u with
    | nil => exact fun _ b => (congrArg φ (topPart_tmul col _ _ _)).trans (map_smul φ _ _)
    | cons i u ih =>
      intro x z hz b
      let W := (endObj col (a.1, !a.2) ⊗ Y).obj
      let L : W.V →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := G ∘ₗ lowerEnd W u
      have hL : ∀ v, L v = G (applyF W u v) := fun v => congrArg G (lowerEnd_apply W u v)
      have hb : lowerOne Y.obj i (applyF Y.obj b va) = applyF Y.obj (b ++ [i]) va :=
        (applyF_append Y.obj b [i] va).symm
      refine (hL _).symm.trans ((congrArg L (lowerOne_tmul _ _ i hz _)).trans
        ((map_add L _ _).trans ((congrArg₂ (· + ·) ((hL _).trans
          (ih (lowerOne_mem _ (fun _ _ => (0 : ℤ)) i hz) b)) ?_).trans (add_zero _))))
      refine (map_smul L _ _).trans ((congrArg (_ • ·) ?_).trans (smul_zero _))
      refine (hL _).trans ?_
      rw [hb, ih hz (b ++ [i]), hφ (b ++ [i]), if_neg (by simp), mul_zero]
  refine (congrArg (fun y => φ (topPart col (endLow col D (a.1, !a.2)) y))
    ((congrArg _ (hom_applyF (endCons col (a.1, !a.2) [a]) u _).symm).trans
      (endUncons_endCons col _ _ _))).trans ?_
  refine (key u ((isTopFunctional_endTop col fun _ _ => 0).mem _) b).trans ?_
  rw [hφ b]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

variable [NeZero D] (hD : (D : ℤ) = C.index)
include hD

omit hQ [NeZero D] in
/-- The contraction of the vector of a cup is `1`. -/
theorem endContraction_cupVector (μ : I → ℕ) :
    endContraction col D (μ, true) (cupVector S.datum (col.obj μ) true) = 1 := by
  have htop : topPart col (endLow col D (μ, false))
      ((endUncons col (μ, false) [(μ, true)]).hom.1 (cupVector S.datum (col.obj μ) true)) =
        cupFactor C D w μ • dualTensorHom ℤ[T;T⁻¹] (col.obj μ).obj.V (col.obj μ).obj.V
          (cupVector S.datum (col.obj μ) true) (col.vec μ) := by
    show TensorProduct.lid ℤ[T;T⁻¹] _ ((cupFactor C D w μ •
      Module.Dual.eval ℤ[T;T⁻¹] (col.obj μ).obj.V (col.vec μ)).rTensor _
        (cupVector S.datum (col.obj μ) true)) = _
    rw [LinearMap.rTensor_smul]
    exact (map_smul (TensorProduct.lid ℤ[T;T⁻¹] _) _ _).trans
      (congrArg (cupFactor C D w μ • ·) (lid_rTensor_eval _ _))
  show rowFun col (endTop col) [(μ, true)] [[]] (topPart col (endLow col D (μ, false))
    ((endUncons col (μ, false) [(μ, true)]).hom.1 (cupVector S.datum (col.obj μ) true))) = 1
  rw [htop, dualTensorHom_cupVector_true_apply S.datum (col.obj μ) (col.vec_mem μ), smul_smul,
    ← pivotUnit_eq_cupFactor S hD, Units.mul_inv, one_smul]
  refine (congrArg (rowFun col (endTop col) [(μ, true)] [[]])
    (one_smul ℤ[T;T⁻¹] (col.vec μ)).symm).trans ?_
  exact (rowFun_singleton col (μ, true) (col.vec μ)).trans (endTop_spec col (μ, true)).1

variable (Q) in
/-- **The pairing of the box with the reversed one**: the module of the box has the class of a
combination of the triples, and at the graded dimensions of the reversed box this combination is
inverse to the factor of the shift of a cup. -/
theorem exists_boxEulerPairing (lam : I → ℕ) :
    ∃ b : StendhalTriple ![lam, dualWeight C w lam] (content C w lam) → QSeries,
      (∀ u, pieceSeries u (boxObj C D Q w lam) =
        ∑ t, b t * gram C Q D ![lam, dualWeight C w lam] u t) ∧
      ∀ p : StendhalTriple ![lam, dualWeight C w lam] (content C w lam) → QSeries,
        (∀ t, (t.kappa 1 : ℕ) ≠ 0 → p t = 0) →
        (∀ t, (t.kappa 1 : ℕ) = 0 → p t = algebraMap ℤ[T;T⁻¹] QSeries
          (endLow col D (lam, false) (applyF (endObj col (lam, false)).obj (List.ofFn t.seq.1)
            (col.signedVec (lam, false))))) →
        algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w lam) * ∑ t, b t * p t = 1 := by
  classical
  obtain ⟨b, hb0, hL, hcup⟩ := exists_boxObj_class_cupVector (Q := Q) col (lam, true) hD
  refine ⟨b, fun u => hL u, fun p hp0 hp1 => ?_⟩
  · let R := endRow col [(lam, false), (lam, true)]
    let ψ : Module.Dual ℤ[T;T⁻¹] R.obj.V := endContraction col D (lam, true)
    let g : QSeries ⊗[ℤ[T;T⁻¹]] R.obj.V →ₗ[ℤ[T;T⁻¹]] QSeries :=
      (TensorProduct.rid ℤ[T;T⁻¹] QSeries).toLinearMap ∘ₗ ψ.lTensor QSeries
    have hg : ∀ e x, g (e ⊗ₜ[ℤ[T;T⁻¹]] x) = algebraMap ℤ[T;T⁻¹] QSeries (ψ x) * e := fun e x =>
      (TensorProduct.rid_tmul e (ψ x)).trans (Algebra.smul_def _ _)
    have hval : ∀ t, b t * p t = b t * algebraMap ℤ[T;T⁻¹] QSeries
        (ψ (rowVec col [(lam, false), (lam, true)] [blacksAfter t 1, blacksAfter t 0])) :=
      fun t => by
      by_cases h0 : kappaOrCard t 0 = 0
      swap
      · rw [show b t = 0 from hb0 t h0, zero_mul, zero_mul]
      rw [show ψ (rowVec col [(lam, false), (lam, true)] [blacksAfter t 1, blacksAfter t 0]) = _
        from endContraction_rowVec col (lam, true) (blacksAfter t 1) (blacksAfter t 0)]
      have h0' : (t.kappa 0 : ℕ) = 0 := h0
      by_cases h1 : (t.kappa 1 : ℕ) = 0
      · have e0 : blacksAfter t 0 = [] := by simp [blacksAfter, kappaOrCard, h0', h1]
        have e1 : blacksAfter t 1 = List.ofFn t.seq.1 := by
          simp [blacksAfter, kappaOrCard, h1]
        rw [if_pos e0, e1, hp1 t h1]
        rfl
      · have e0 : blacksAfter t 0 ≠ [] := by
          have := (t.kappa 1).isLt
          simp [blacksAfter, kappaOrCard, h0']
          refine ⟨fun e => h1 (by simp [e]), fun e => ?_⟩
          have := (congrArg Multiset.card e).trans Multiset.card_zero
          omega
        rw [hp0 t h1, if_neg e0, map_zero, mul_zero]
    have h := congrArg g hcup
    rw [map_sum, hg, show ψ (cupVector S.datum (col.obj lam) true) = 1 from
      endContraction_cupVector col hD lam, map_one, one_mul] at h
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans h.symm
    rw [hval t, hg, ← mul_assoc, mul_comm]
    rfl

end FloerLinks.Webster

end
