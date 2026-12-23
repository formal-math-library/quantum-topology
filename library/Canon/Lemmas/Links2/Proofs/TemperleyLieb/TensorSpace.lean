import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.WeightMatrix
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Uncappable
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightMap

/-!
# Morphisms of the Temperley–Lieb category on tensor powers

The proofs send a combination of planar matchings to a matrix between tensor powers, from two forms
that straighten each other. This is the matrix of the official map of the corresponding combination
of diagrams, transposed. The spin-model value of a combination of matchings of one line, at a
colouring of the points by signs, is an entry of this matrix for one form on two letters.

## Main results

* `officialMatrix`: the matrix of the official map of a combination of matchings.
* `weightMap_eq_officialMatrix`: the matrices of a morphism agree.
* `spinValue_eq_officialMatrix`: the values of the spin model are entries of the official matrix.
-/

noncomputable section

open CategoryTheory Canon Canon.PlanarMatching Published3.TemperleyLieb

namespace Published2.Links.TemperleyLieb

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {n m : ℕ}

/-- The matrix of the official map of a combination of diagrams, as a linear map on the morphisms of
the proofs. -/
def officialMatrix (E : GL ι R) (δ : R) (n m : ℕ) :
    (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] Matrix (Fin m → ι) (Fin n → ι) R :=
  LinearMap.toMatrix'.toLinearMap ∘ₗ tensorMap E ∘ₗ (homEquiv δ n m).toLinearMap

/-- The official matrix of a single matching is that of its diagram. -/
theorem officialMatrix_basis (E : GL ι R) (δ : R) (D : PlanarMatching n m) :
    officialMatrix E δ n m (TL.basis δ n m D) = tensorMatrix E (matchingEquiv n m D) := by
  have h : homEquiv δ n m (TL.basis δ n m D) =
      (Finsupp.single (matchingEquiv n m D) 1 : TemperleyLiebB.Diagram n m →₀ R) := homEquiv_basis D
  refine (congrArg (fun x => LinearMap.toMatrix' (tensorMap (m := n) (n := m) E x)) h).trans ?_
  rw [tensorMap_single, one_smul, LinearMap.toMatrix'_toLin']

/-- **The matrices of morphisms agree**: for two forms that straighten each other, the matrix that
the proofs attach to a combination of planar matchings is the transposed matrix of the official map
of the combination of the diagrams with the same arcs. -/
theorem weightMap_eq_officialMatrix {c d : ι → ι → R} (h : IsSnakePair c d)
    (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m) :
    TL.weightMap c d f = (officialMatrix (formUnit h) _ n m f).transpose := by
  refine LinearMap.congr_fun (f := TL.weightMap c d)
    (g := (Matrix.transposeLinearEquiv _ _ R R).toLinearMap ∘ₗ officialMatrix (formUnit h) _ n m)
    ((TL.basis _ n m).ext fun D => ?_) f
  rw [TL.basis_apply, TL.weightMap_diagram, weightMatrix_eq_tensorMatrix h, ← TL.basis_apply]
  exact congrArg Matrix.transpose (officialMatrix_basis _ _ D).symm

/-- The form of the spin model, with the value `1` on the signs `+`, `-` and the value `q` on the
signs `-`, `+`. -/
def spinForm (q : Rˣ) : GL Bool R where
  val := Matrix.of fun x y => if y = x then 0 else if y then (q : R) else 1
  inv := Matrix.of fun x y => if y = x then 0 else if y then 1 else ((q⁻¹ : Rˣ) : R)
  val_inv := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply]
  inv_val := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply]

/-- The weight of a diagram in the spin model is an entry of the official matrix. -/
theorem spinWeight_eq_tensorMatrix (q : Rˣ) (D : PlanarMatching n 0) (w : Fin n → Bool)
    (v : Fin 0 → Bool) :
    spinWeight (q : R) D w = tensorMatrix (spinForm q) (matchingEquiv n 0 D) v w := by
  let F (a : Fin n) : R := spinFactor q (w a) (w (D.mate a)) (D.mate a < a)
  have h1 : ∏ a, (if D.mate a < a then F a else 1) =
      ∏ a, if a < D.mate a then F (D.mate a) else 1 :=
    Fintype.prod_equiv ⟨D.mate, D.mate, D.mate_mate, D.mate_mate⟩ _ _ fun a => by
      change _ = if D.mate a < D.mate (D.mate a) then F (D.mate (D.mate a)) else 1
      rw [D.mate_mate]
  have h2 : spinWeight (q : R) D w =
      ∏ a, (if a < D.mate a then F a else 1) * if D.mate a < a then F a else 1 := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rcases (D.mate_ne a).lt_or_gt with h | h <;> simp [h, h.not_gt, F]
  rw [h2, Finset.prod_mul_distrib, h1, ← Finset.prod_mul_distrib, tensorMatrix,
    Fintype.prod_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [matchingEquiv_val, D.partner_inl_eq, arcFactor]
  by_cases h : a < D.mate a
  · simp only [h, if_true, F, D.mate_mate, spinFactor, h.not_gt, spinForm]
    cases w a <;> cases w (D.mate a) <;> simp
  · simp [h]

/-- **The values of the spin model are entries of the official matrix**, for every unit `q`: the
value of a combination of matchings of one line at a colouring `w` of its points is the entry of the
official matrix at the empty word and the word `w`. -/
theorem spinValue_eq_officialMatrix {δ : R} (q : Rˣ) (f : TLCat.of δ n ⟶ TLCat.of δ 0)
    (w : Fin n → Bool) (v : Fin 0 → Bool) :
    TL.spinValue (q : R) f w = officialMatrix (spinForm q) δ n 0 f v w := by
  refine LinearMap.congr_fun (f := (LinearMap.proj w).comp (TL.spinValue (δ := δ) (q : R)))
    (g := (Matrix.entryLinearMap R R v w).comp (officialMatrix (spinForm q) δ n 0))
    ((TL.basis δ n 0).ext fun D => ?_) f
  change TL.spinValue (q : R) (TL.basis δ n 0 D) w =
    officialMatrix (spinForm q) δ n 0 (TL.basis δ n 0 D) v w
  rw [officialMatrix_basis, TL.basis_apply, TL.spinValue_diagram, spinWeight_eq_tensorMatrix q D w v]

end Published2.Links.TemperleyLieb
