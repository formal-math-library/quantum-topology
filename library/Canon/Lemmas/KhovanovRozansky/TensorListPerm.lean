/-
The tensor product of a list of graded factorizations up to isomorphism.
-/
import Canon.KhovanovRozansky.ClosedGraph
import Canon.Lemmas.MatrixFactorization.TensorUnit

/-!
# Tensor products of lists of graded factorizations up to isomorphism

A graded factorization with its potential is a pair `⟨w, M⟩`.  Two such pairs are isomorphic
(`KhovanovRozansky.FactorIso`) when the potentials are equal and the factorizations are
isomorphic.  This relation is an equivalence, the tensor product respects it and is associative
and commutative up to it; hence the tensor product `KhovanovRozansky.tensorList` of a list of
factorizations only depends, up to isomorphism, on the list up to permutation.
-/

open CategoryTheory MatrixFactorization TensorProduct

namespace MatrixFactorization.GradedFactorization

variable {ι : Type} {n : ℕ}

/-- The tensor product of two isomorphisms of graded factorizations. -/
noncomputable def tensorMapIso
    {w v : MvPolynomial ι ℚ} {M M' : GradedFactorization ι n w}
    {N N' : GradedFactorization ι n v} (e : M ≅ M') (e' : N ≅ N') :
    M.tensor N ≅ M'.tensor N' where
  hom := tensorMap e.hom e'.hom
  inv := tensorMap e.inv e'.inv
  hom_inv_id := by
    rw [← tensorMap_comp, e.hom_inv_id, e'.hom_inv_id,
      tensorMap_id]
  inv_hom_id := by
    rw [← tensorMap_comp, e.inv_hom_id, e'.inv_hom_id,
      tensorMap_id]

/-- The differential of the tensor product of a factorization `M` with the unit, on a basis
element: if `d` takes the basis element `g` of `M` to `c` times the basis element `g'`, then the
differential of `M ⊗ R` takes the basis element `(g, ())` to `c` times `(g', ())`. -/
theorem tensor_tensorUnit_d_basis {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    {g g' : M.Gen} {c : MvPolynomial ι ℚ} (h : M.d (M.basis g) = c • M.basis g')
    (u : (tensorUnit ι n).Gen) :
    (M.tensor (tensorUnit ι n)).d ((M.tensor (tensorUnit ι n)).basis (g, u))
      = c • (M.tensor (tensorUnit ι n)).basis (g', u) := by
  have hb : ∀ x : M.Gen, (M.tensor (tensorUnit ι n)).basis (x, u)
      = M.basis x ⊗ₜ[MvPolynomial ι ℚ] unitOne ι n := fun x =>
    (Module.Basis.tensorProduct_apply M.basis (tensorUnit ι n).basis x u).trans
      (congrArg (fun y => M.basis x ⊗ₜ[MvPolynomial ι ℚ] y) (tensorUnit_basis u))
  rw [hb, hb, tensor_d_tmul, tensorUnit_d, TensorProduct.tmul_zero, h]
  exact (add_zero _).trans (TensorProduct.smul_tmul' _ _ _).symm

end MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {ι : Type} {n : ℕ}

/-- Two graded factorizations with their potentials are isomorphic: the potentials are equal and
the factorizations are isomorphic. -/
def FactorIso (P Q : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) : Prop :=
  ∃ h : P.1 = Q.1, Nonempty ((ofEqFunctor h).obj P.2 ≅ Q.2)

namespace FactorIso

/-- An isomorphism of factorizations of one potential is an isomorphism of the pairs. -/
theorem of_iso {w : MvPolynomial ι ℚ} {M N : GradedFactorization ι n w} (e : M ≅ N) :
    FactorIso (⟨w, M⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) ⟨w, N⟩ :=
  ⟨rfl, ⟨e⟩⟩

/-- Every pair is isomorphic to itself. -/
theorem refl (P : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) : FactorIso P P :=
  ⟨rfl, ⟨Iso.refl _⟩⟩

/-- The isomorphism relation of pairs is symmetric. -/
theorem symm {P Q : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w} (h : FactorIso P Q) :
    FactorIso Q P := by
  obtain ⟨w, M⟩ := P
  obtain ⟨w', N⟩ := Q
  obtain ⟨h, ⟨e⟩⟩ := h
  dsimp only at h
  subst h
  exact ⟨rfl, ⟨e.symm⟩⟩

/-- The isomorphism relation of pairs is transitive. -/
theorem trans {P Q R : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w} (h : FactorIso P Q)
    (h' : FactorIso Q R) : FactorIso P R := by
  obtain ⟨w, M⟩ := P
  obtain ⟨w', N⟩ := Q
  obtain ⟨w'', K⟩ := R
  obtain ⟨h, ⟨e⟩⟩ := h
  obtain ⟨h', ⟨e'⟩⟩ := h'
  dsimp only at h h'
  subst h h'
  exact ⟨rfl, ⟨e ≪≫ e'⟩⟩

/-- The tensor product of factorizations respects isomorphisms. -/
theorem tensor {P P' Q Q' : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w}
    (h : FactorIso P P') (h' : FactorIso Q Q') :
    FactorIso (⟨P.1 + Q.1, P.2.tensor Q.2⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨P'.1 + Q'.1, P'.2.tensor Q'.2⟩ := by
  obtain ⟨w, M⟩ := P
  obtain ⟨w', M'⟩ := P'
  obtain ⟨v, N⟩ := Q
  obtain ⟨v', N'⟩ := Q'
  obtain ⟨h, ⟨e⟩⟩ := h
  obtain ⟨h', ⟨e'⟩⟩ := h'
  dsimp only at h h'
  subst h h'
  exact ⟨rfl, ⟨GradedFactorization.tensorMapIso (M := M) (M' := M') (N := N) (N' := N') e e'⟩⟩

/-- A factorization with its potential rewritten along an equality is isomorphic to the
factorization. -/
theorem ofEq {w w' : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (h : w = w') :
    FactorIso (⟨w', M.ofEq h⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) ⟨w, M⟩ := by
  subst h
  exact FactorIso.refl _

/-- Two factorizations that are isomorphic with their potentials are isomorphic as factorizations
of one of the two potentials. -/
theorem nonempty_iso {w w' : MvPolynomial ι ℚ} {M : GradedFactorization ι n w}
    {M' : GradedFactorization ι n w'}
    (h : FactorIso (⟨w, M⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) ⟨w', M'⟩)
    (h' : w' = w) : Nonempty (M ≅ M'.ofEq h') := by
  obtain ⟨h₁, ⟨e⟩⟩ := h
  dsimp only at h₁
  subst h₁
  exact ⟨e⟩

end FactorIso

/-- The tensor product of factorizations is commutative up to isomorphism. -/
theorem factorIso_tensor_comm (P Q : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :
    FactorIso (⟨P.1 + Q.1, P.2.tensor Q.2⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨Q.1 + P.1, Q.2.tensor P.2⟩ :=
  ⟨add_comm P.1 Q.1, ⟨GradedFactorization.tensorBraiding P.2 Q.2 (add_comm P.1 Q.1) rfl⟩⟩

/-- The tensor product of factorizations is associative up to isomorphism. -/
theorem factorIso_tensor_assoc (P Q R : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :
    FactorIso
      (⟨P.1 + Q.1 + R.1, (P.2.tensor Q.2).tensor R.2⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨P.1 + (Q.1 + R.1), P.2.tensor (Q.2.tensor R.2)⟩ :=
  ⟨add_assoc P.1 Q.1 R.1,
    ⟨GradedFactorization.tensorAssoc P.2 Q.2 R.2 (add_assoc P.1 Q.1 R.1) rfl⟩⟩

/-- The unit is a right unit for the tensor product of factorizations, up to isomorphism. -/
theorem factorIso_tensor_unit (P : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :
    FactorIso
      (⟨P.1 + 0, P.2.tensor (GradedFactorization.tensorUnit ι n)⟩ :
        Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) P :=
  ⟨add_zero P.1, ⟨GradedFactorization.tensorRightUnitor P.2 (add_zero P.1) rfl⟩⟩

/-- The tensor products of two lists of factorizations that differ by a permutation are
isomorphic. -/
theorem factorIso_tensorList_of_perm
    {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)} (h : l.Perm l') :
    FactorIso (⟨_, tensorList n l⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, tensorList n l'⟩ := by
  induction h with
  | nil => exact FactorIso.refl _
  | cons P _ ih => exact (FactorIso.refl P).tensor ih
  | swap P Q l =>
    exact ((factorIso_tensor_assoc Q P ⟨_, tensorList n l⟩).symm.trans
      ((factorIso_tensor_comm Q P).tensor (FactorIso.refl _))).trans
        (factorIso_tensor_assoc P Q ⟨_, tensorList n l⟩)
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The tensor product of the concatenation of two lists of factorizations is isomorphic to the
tensor product of their tensor products. -/
theorem factorIso_tensorList_append
    (l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    FactorIso (⟨_, tensorList n (l ++ l')⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
      ⟨_, (tensorList n l).tensor (tensorList n l')⟩ := by
  induction l with
  | nil =>
    exact ((factorIso_tensor_unit ⟨_, tensorList n l'⟩).symm.trans
      (factorIso_tensor_comm ⟨_, tensorList n l'⟩ ⟨0, GradedFactorization.tensorUnit ι n⟩))
  | cons P l ih =>
    exact ((FactorIso.refl P).tensor ih).trans
      (factorIso_tensor_assoc P ⟨_, tensorList n l⟩ ⟨_, tensorList n l'⟩).symm

/-- The tensor product of a list with a single factorization is isomorphic to it. -/
theorem factorIso_tensorList_singleton (P : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) :
    FactorIso (⟨_, tensorList n [P]⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w) P :=
  factorIso_tensor_unit P

/-- The number of basis elements of the tensor product of a list of factorizations is the product
of the numbers of basis elements of the factors. -/
theorem natCard_gen_tensorList (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    Nat.card (tensorList n l).Gen = (l.map fun P => Nat.card P.2.Gen).prod := by
  induction l with
  | nil => exact (Nat.card_unique : Nat.card Unit = 1)
  | cons P l ih =>
    show Nat.card (P.2.Gen × (tensorList n l).Gen)
      = Nat.card P.2.Gen * (l.map fun P => Nat.card P.2.Gen).prod
    rw [Nat.card_prod, ih]

end KhovanovRozansky
