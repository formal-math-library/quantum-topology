import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.FloerLinks.Webster.ClassScale

/-!
# The bimodules of cups and caps at two triples

The bimodules of a cup and of a cap are the two readings of one bimodule of a coevaluation, so
their corners at a pair of triples are the same. Likewise the graded dimensions of the algebra
between two triples do not depend on their order, by the reflection.

## Main results

* `FloerLinks.Webster.gram_comm`
* `FloerLinks.Webster.pieceSeries_cupBimodule_projObj`
-/

universe u v

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The reflection exchanges the two triples of a graded dimension. -/
theorem gram_comm (s t : StendhalTriple ls ν) :
    gram C Q D ls s t = gram C Q D ls t s := by
  refine qSeries_ext fun j => ?_
  rw [coeff_gram, coeff_gram]
  refine congrArg Nat.cast ?_
  let φ : TensorProductAlgebra Q ls ν ≃ₗ[k] TensorProductAlgebra Q ls ν :=
    LinearEquiv.ofInvolutive (TensorProductAlgebra.flip Q ls) (TensorProductAlgebra.flip_flip Q ls)
  have hcut : ∀ u v : StendhalTriple ls ν, ∀ x,
      φ (cutMap Q ls u v x) = cutMap Q ls v u (φ x) := fun u v x => by
    show TensorProductAlgebra.flip Q ls
        (TensorProductAlgebra.idem Q ls u * x * TensorProductAlgebra.idem Q ls v) =
      TensorProductAlgebra.idem Q ls v * TensorProductAlgebra.flip Q ls x *
        TensorProductAlgebra.idem Q ls u
    rw [TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul,
      TensorProductAlgebra.flip_idem, TensorProductAlgebra.flip_idem, mul_assoc]
  have hmap : ((grading C Q D ls ν j).map (cutMap Q ls s t)).map φ.toLinearMap =
      (grading C Q D ls ν j).map (cutMap Q ls t s) := by
    have hflip : ∀ x ∈ grading C Q D ls ν j, φ x ∈ grading C Q D ls ν j := fun x hx =>
      TensorProductAlgebra.flip_mem_grading Q ls (form C D) (symmetrizer C D) (form_comm C D) hx
    ext y
    simp only [Submodule.mem_map, exists_exists_and_eq_and]
    refine ⟨fun ⟨x, hx, hy⟩ => ⟨φ x, hflip x hx, (hcut s t x).symm.trans hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨φ x, hflip x hx, ?_⟩⟩
    refine ((hcut s t (φ x)).trans ?_).trans hy
    exact congrArg (cutMap Q ls t s) (TensorProductAlgebra.flip_flip Q ls x)
  rw [gramDim, gramDim, ← hmap, LinearEquiv.finrank_map_eq]

variable [Fintype I] [DecidableEq I] {w : List I} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

omit [Fintype I] in
/-- **A cup at the triples `t` above and `s` below has the dimensions of the cap at `s` and
`t`.** -/
theorem pieceSeries_cupBimodule_projObj
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (capBimodule C Q D w lamPlus j ν).carrier)]
    (t : StendhalTriple (lamPlus ∘ gapSkip j) ν)
    (s : StendhalTriple lamPlus (ν + capContent C w lamPlus j)) :
    pieceSeries s ((tensorWith (cupBimodule C Q D w lamPlus j ν)).obj (projObj C Q D t)) =
      pieceSeries t ((tensorWith (capBimodule C Q D w lamPlus j ν)).obj (projObj C Q D s)) := by
  refine qSeries_ext fun i => ?_
  rw [coeff_pieceSeries, coeff_pieceSeries, finrank_piece_tensorWith_projObj,
    finrank_piece_tensorWith_projObj]
  refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
  let N := coevaluationBimodule C Q D w lamPlus j ν
  let A := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν
  let B := TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)
  let c := Algebra.TensorProduct.comm k B A
  let et : A := TensorProductAlgebra.idem Q (lamPlus ∘ gapSkip j) t
  let es : B := TensorProductAlgebra.idem Q lamPlus s
  have hone : ∀ p : N.carrier, c 1 • p = p := fun p => by rw [map_one, one_smul]
  have hs : unop (TensorProductAlgebra.flipHom Q lamPlus es) = es :=
    TensorProductAlgebra.flip_idem Q lamPlus s
  have ht : unop (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et) = et :=
    TensorProductAlgebra.flip_idem Q _ t
  let below : N.carrier → N.carrier := fun p =>
    ((1 : A) ⊗ₜ[k] unop (TensorProductAlgebra.flipHom Q lamPlus es)) • p
  let above : N.carrier → N.carrier := fun p =>
    (unop (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j) et) ⊗ₜ[k] (1 : B)) • p
  have habove : ∀ p : N.carrier, above p = (et ⊗ₜ[k] (1 : B)) • p := fun p => by
    simp only [above, ht]
  have hbelow : ∀ p : N.carrier, below p = ((1 : A) ⊗ₜ[k] es) • p := fun p => by
    simp only [below, hs]
  exact
    { toFun := fun p => ⟨⟨(show N.carrier from p.1), hone _⟩, p.2.1,
        Subtype.ext ((hbelow _).symm.trans p.2.2.2), Subtype.ext ((habove _).trans p.2.2.1)⟩
      invFun := fun p => ⟨p.1.1, p.2.1, (habove _).symm.trans (congrArg Subtype.val p.2.2.2),
        (hbelow _).trans (congrArg Subtype.val p.2.2.1)⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      map_add' := fun p p' => rfl
      map_smul' := fun r p => Subtype.ext (Subtype.ext (by
        show (algebraMap k A r ⊗ₜ[k] (1 : B)) • (show N.carrier from p.1) =
          ((1 : A) ⊗ₜ[k] algebraMap k B r) • (show N.carrier from p.1)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul])) }

end FloerLinks.Webster
