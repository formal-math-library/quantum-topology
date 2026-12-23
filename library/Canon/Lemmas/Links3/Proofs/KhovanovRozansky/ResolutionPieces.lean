import Canon.Lemmas.KhovanovRozansky.VertexKoszul
import Canon.Lemmas.MatrixFactorization.TensorUnit
import Canon.Published3.KhovanovRozansky.ResolutionPieces

/-!
# The pieces of the factorization of a resolution

The pairs of polynomials of a resolved crossing and of a resolution, the tensor product of a list of
factorizations, and the decomposition of the factorization of a circle into two summands: those of
the proofs are the official ones.

## Main results

* `Published3.Links.ResolutionPieces.crossingPair_eq`: the pairs of a crossing.
* `Published3.Links.ResolutionPieces.vertexPairs_eq`: the pairs of a resolution.
* `Published3.Links.ResolutionPieces.nonempty_nestedTensor_iso`: the tensor products.
* `Published3.Links.ResolutionPieces.circleSplitting_eq`: the summands of a circle.
-/

open CategoryTheory MatrixFactorization GradedFactorization MvPolynomial
open Published3.KhovanovRozansky (crossingPairs tensorProduct circleSummand)
open _root_.KhovanovRozansky (crossingPair₁ crossingPair₂ Marking loopFactor)
open _root_.KhovanovRozansky.complex

namespace Published3.Links.ResolutionPieces

variable {ι : Type}

/-- **The pairs of a crossing.** -/
theorem crossingPair_eq (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (wide : Bool) :
    ![crossingPair₁ n i₁ i₂ i₃ i₄ wide, crossingPair₂ n i₁ i₂ i₃ i₄ wide] =
      crossingPairs n wide (X i₁ : MvPolynomial ι ℚ) (X i₂) (X i₃) (X i₄) := by
  cases wide <;> rfl

/-- **The pairs of a resolution.** The list of the proofs consists of the two pairs of every
crossing, with a flag attached to each of them. -/
theorem vertexPairs_eq {a b : ℕ} (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (t f₁ f₂ : Fin D.numCrossings → Bool) :
    vertexPairs n D o m t f₁ f₂ = (List.ofFn fun c : Fin D.numCrossings =>
      let p := crossingPairs n (isPositive D o c == t c)
        (X (crossingMarks D o m c).1 : MvPolynomial (m.Mark o) ℚ) (X (crossingMarks D o m c).2.1)
        (X (crossingMarks D o m c).2.2.1) (X (crossingMarks D o m c).2.2.2)
      [((p 0).1, (p 0).2, f₁ c), ((p 1).1, (p 1).2, f₂ c)]).flatten := by
  simp only [vertexPairs, ← crossingPair_eq, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- An isomorphism of the second factors of a tensor product. -/
private theorem nonempty_tensor_iso {n : ℕ} {w₁ w₂ w₃ : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w₁) {N : GradedFactorization ι n w₂}
    {N' : GradedFactorization ι n w₃} (h : w₂ = w₃) (e : N.ofEq h ≅ N') :
    Nonempty ((M.tensor N).ofEq (congrArg (w₁ + ·) h) ≅ M.tensor N') := by
  subst h
  exact ⟨⟨tensorMap (𝟙 M) e.hom, tensorMap (𝟙 M) e.inv,
    (tensorMap_id_comp M e.hom e.inv).symm.trans (e.hom_inv_id ▸ tensorMap_id M N),
    (tensorMap_id_comp M e.inv e.hom).symm.trans (e.inv_hom_id ▸ tensorMap_id M N')⟩⟩

/-- **The tensor product of a list.** The product of the proofs is isomorphic to the official one,
which has the polynomial ring as one more factor at the end. -/
theorem nonempty_nestedTensor_iso {n : ℕ} :
    ∀ l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w),
      ∃ h : (nestedTensor l).1 = (l.map Sigma.fst).sum,
        Nonempty ((nestedTensor l).2.ofEq h ≅ tensorProduct n l)
  | [] => ⟨rfl, ⟨Iso.refl _⟩⟩
  | [p] => ⟨(add_zero _).symm, ⟨(tensorRightUnitor p.2 rfl (add_zero _).symm).symm⟩⟩
  | p :: q :: l => by
    obtain ⟨h, ⟨e⟩⟩ := nonempty_nestedTensor_iso (q :: l)
    exact ⟨congrArg (p.1 + ·) h, nonempty_tensor_iso p.2 h e⟩

/-- **The two summands of a circle.** The splitting of the proofs consists of the two official
summands, in degree `0`, and the inclusions of the summands are the official ones. -/
theorem circleSplitting_eq (b : Bool) :
    (_root_.KhovanovRozansky.circleSplitting ι).deg b = 0 ∧
      ∃ h : (_root_.KhovanovRozansky.circleSplitting ι).obj b =
          circleSummand ι 2 (finTwoEquiv.symm b),
        (_root_.KhovanovRozansky.circleSplitting ι).ι 0 b ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (loopFactor ι 2)).hom ≫
              (Published3.KhovanovRozansky.circleSplitting ι 2).hom =
          eqToHom h ≫ directSumι (circleSummand ι 2) (finTwoEquiv.symm b) := by
  have h : (_root_.KhovanovRozansky.circleSplitting ι).obj b =
      circleSummand ι 2 (finTwoEquiv.symm b) := by cases b <;> rfl
  have h1 : (_root_.KhovanovRozansky.circleSplitting ι).ι 0 b =
      zeroDifferentialι (Fin 2) (fun _ => 1) (fun i => 2 * (i : ℤ) + 1 - (2 : ℕ))
        (finTwoEquiv.symm b) rfl (by cases b <;> rfl) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (loopFactor ι 2)).inv := by
    simp only [_root_.KhovanovRozansky.circleSplitting, Splitting.ofZeroDifferential,
      Splitting.singleOfSummands, dite_true, eqToHom_refl, Category.comp_id]
    rfl
  have h2 : zeroDifferentialι (Fin 2) (fun _ => 1) (fun i => 2 * (i : ℤ) + 1 - (2 : ℕ))
        (finTwoEquiv.symm b) rfl (by cases b <;> rfl) ≫
          (Published3.KhovanovRozansky.circleSplitting ι 2).hom =
      eqToHom h ≫ directSumι (circleSummand ι 2) (finTwoEquiv.symm b) := by
    have key (i : Fin 2) : (Published3.KhovanovRozansky.circleSplitting ι 2).hom.1
        (Finsupp.single i 1 : Fin 2 →₀ MvPolynomial ι ℚ) =
          (DFinsupp.single i (Finsupp.single () 1 : Unit →₀ MvPolynomial ι ℚ) :
            Π₀ _ : Fin 2, Unit →₀ MvPolynomial ι ℚ) :=
      (congrArg _ (congrFun Finsupp.coe_basisSingleOne i).symm).trans
        ((loopFactor ι 2).basis.constr_basis ℕ _ i)
    have hι (i : Fin 2) : (Finsupp.lsingle i ∘ₗ Finsupp.lapply () :
        (Unit →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] Fin 2 →₀ MvPolynomial ι ℚ)
          (Finsupp.single () 1) = Finsupp.single i 1 := by simp
    cases b
    all_goals
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine Subtype.ext (Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_)
      exact (congrArg _ (hι _)).trans (key _)
  refine ⟨rfl, h, (congrArg (· ≫ _) h1).trans ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans h2)

end Published3.Links.ResolutionPieces
