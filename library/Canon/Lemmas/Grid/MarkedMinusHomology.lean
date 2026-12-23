/-
The minus grid homology as a module over the polynomial ring in the variables of chosen `O`s:
first properties and values.
-/
import Canon.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.HopfFourVariables
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.SignedVariableHomotopy
import Canon.Lemmas.Grid.VariableHomotopy

/-!
# The minus homology over the chosen variables

The module `Grid.Diagram.markedMinusHomology` has the elements of `Grid.Diagram.minusHomology`,
with the polynomial ring in the variables of the chosen columns as ring of scalars.

* `Grid.Diagram.markedMinusHomology_smul`, `Grid.Diagram.markedMinusHomology_X_smul`: the action
  of a polynomial, and of a variable, of the chosen ones.
* `Grid.Diagram.markedLinearEquiv`: an additive isomorphism of the minus homologies of two
  diagrams that commutes with the chosen variables is linear over their polynomial ring.
* `Grid.Diagram.exists_markedMinusHomology_linearEquiv_of_comp_eq`: the module does not depend on
  the column chosen on each component.
* `Grid.Diagram.unknotTwo_nonempty_markedMinusHomology_linearEquiv`: for the unknot diagram of
  grid number two and one chosen column the module is free of rank one.
* `Grid.Diagram.hopfFour_exists_markedMinusHomology_X_smul_ne`: for the Hopf link the variables
  of columns on the two components act differently.
-/

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {k : Type*} [CommRing k]

/-- A polynomial `p` in the chosen variables acts on `G.markedMinusHomology k S marked` as the
polynomial `MvPolynomial.rename marked p` in the variables of all the columns acts on the minus
homology. -/
theorem markedMinusHomology_smul (G : Diagram n) (S : EmptyRectB n → ℤˣ) (marked : Fin l → Fin n)
    (p : MvPolynomial (Fin l) k) (ξ : G.minusHomology k S) :
    (p • (show G.markedMinusHomology k S marked from ξ) : G.markedMinusHomology k S marked) =
      (MvPolynomial.rename marked p • ξ : G.minusHomology k S) :=
  rfl

/-- The variable number `i` of the chosen ones acts on `G.markedMinusHomology k S marked` as the
variable of the column `marked i` acts on the minus homology. -/
theorem markedMinusHomology_X_smul (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (marked : Fin l → Fin n) (i : Fin l) (ξ : G.minusHomology k S) :
    ((MvPolynomial.X i : MvPolynomial (Fin l) k) •
        (show G.markedMinusHomology k S marked from ξ) : G.markedMinusHomology k S marked) =
      ((MvPolynomial.X (marked i) : MvPolynomial (Fin n) k) • ξ : G.minusHomology k S) := by
  rw [markedMinusHomology_smul, MvPolynomial.rename_X]

/-- An additive isomorphism `Φ` between the minus homologies of two grid diagrams that carries
the action of every polynomial in the variables of the columns `marked i` of the first diagram
to the action of the same polynomial in the variables of the columns `marked' i` of the second
is an isomorphism of modules over the polynomial ring in these variables. -/
noncomputable def markedLinearEquiv {G : Diagram n} {G' : Diagram n'} {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB n' → ℤˣ} {marked : Fin l → Fin n} {marked' : Fin l → Fin n'}
    (Φ : G.minusHomology k S ≃+ G'.minusHomology k S')
    (hΦ : ∀ (p : MvPolynomial (Fin l) k) (ξ : G.minusHomology k S),
      Φ (MvPolynomial.rename marked p • ξ) = MvPolynomial.rename marked' p • Φ ξ) :
    G.markedMinusHomology k S marked ≃ₗ[MvPolynomial (Fin l) k]
      G'.markedMinusHomology k S' marked' where
  toFun := Φ
  invFun := Φ.symm
  map_add' := Φ.map_add
  map_smul' := hΦ
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv

/-- The image of a subgroup of the minus homology under `Grid.Diagram.markedLinearEquiv` is its
image under the additive isomorphism from which it is made. -/
theorem map_markedLinearEquiv {G : Diagram n} {G' : Diagram n'} {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB n' → ℤˣ} {marked : Fin l → Fin n} {marked' : Fin l → Fin n'}
    (Φ : G.minusHomology k S ≃+ G'.minusHomology k S')
    (hΦ : ∀ (p : MvPolynomial (Fin l) k) (ξ : G.minusHomology k S),
      Φ (MvPolynomial.rename marked p • ξ) = MvPolynomial.rename marked' p • Φ ξ)
    (P : AddSubgroup (G.minusHomology k S)) :
    P.map (markedLinearEquiv Φ hΦ).toAddMonoidHom = P.map Φ.toAddMonoidHom :=
  rfl

/-- Restricting the scalars of a module along a ring homomorphism that fixes every element
changes nothing. -/
theorem nonempty_restrictScalars_linearEquiv_of_forall_eq {R : Type*} [CommRing R] (f : R →+* R)
    (hf : ∀ r, f r = r) (M : ModuleCat R) :
    Nonempty ((ModuleCat.restrictScalars f).obj M ≃ₗ[R] M) :=
  ⟨{ toFun := fun ξ => ξ
     invFun := fun ξ => ξ
     map_add' := fun _ _ => rfl
     map_smul' := fun r ξ => congrArg (fun q : R => q • (show M from ξ)) (hf r)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- With every column chosen, in the order of the columns, the module over the chosen variables
is the minus homology module itself. -/
theorem nonempty_markedMinusHomology_id_linearEquiv (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    Nonempty (G.markedMinusHomology k S id ≃ₗ[MvPolynomial (Fin n) k] G.minusHomology k S) :=
  nonempty_restrictScalars_linearEquiv_of_forall_eq
    (MvPolynomial.rename (R := k) (id : Fin n → Fin n)).toRingHom MvPolynomial.rename_id_apply
    (G.minusHomology k S).toModule

/-- **The module over the chosen variables does not depend on the column chosen on each
component.**  For signs that can serve over `k`, let `marked` and `marked'` be two choices of
columns such that `marked i` and `marked' i` lie on the same component of the link for every
`i`.  Then the identity of the minus homology is an isomorphism of the two modules over the
polynomial ring in the chosen variables. -/
theorem exists_markedMinusHomology_linearEquiv_of_comp_eq (G : Diagram n) {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (marked marked' : Fin l → Fin n)
    (h : ∀ i, G.comp (marked i) = G.comp (marked' i)) :
    ∃ ε : G.markedMinusHomology k S marked ≃ₗ[MvPolynomial (Fin l) k]
        G.markedMinusHomology k S marked',
      ∀ ξ : G.minusHomology k S, ε ξ = ξ :=
  ⟨markedLinearEquiv (AddEquiv.refl _)
    fun p ξ => G.rename_smul_eq_rename_smul k hS marked marked' h p ξ, fun _ => rfl⟩

/-- A linear isomorphism of modules over a ring `B` is a linear isomorphism over a ring `A` that
acts through a ring homomorphism from `A` to `B`. -/
noncomputable def restrictScalarsLinearEquiv {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    {M N : ModuleCat B} (e : M ≃ₗ[B] N) :
    (ModuleCat.restrictScalars f).obj M ≃ₗ[A] (ModuleCat.restrictScalars f).obj N where
  toFun := e
  invFun := e.symm
  map_add' := e.map_add
  map_smul' := fun a m => e.map_smul (f a) m
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- The quotient of the polynomial ring in two variables by the difference of the variables is
free of rank one over the polynomial ring in one variable, which acts through either
variable. -/
theorem nonempty_restrictScalars_quotient_linearEquiv (c : Fin 2) :
    Nonempty ((ModuleCat.restrictScalars (MvPolynomial.rename (R := k) ![c]).toRingHom).obj
        (ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ Ideal.span
          {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})) ≃ₗ[
        MvPolynomial (Fin 1) k] MvPolynomial (Fin 1) k) := by
  set I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)} with hI
  set f : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 2) k := MvPolynomial.rename ![c] with hf
  -- the evaluation of both variables at the one variable
  set ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 1) k :=
    MvPolynomial.aeval (fun _ => MvPolynomial.X 0) with hψ
  have hψf : ∀ p, ψ (f p) = p := by
    intro p
    rw [hψ, hf, MvPolynomial.aeval_rename]
    have h1 : ((fun _ : Fin 2 => (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) ∘ ![c]) =
        MvPolynomial.X := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [h1, MvPolynomial.aeval_X_left_apply]
  have hψI : ∀ q ∈ I, ψ q = 0 := by
    intro q hq
    rw [hI, Ideal.mem_span_singleton] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [map_mul, map_sub, hψ, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_self, zero_mul]
  -- modulo the ideal every polynomial is a polynomial in the variable `c`
  have hX : ∀ a b : Fin 2,
      (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin 2) k) ∈ I := by
    intro a b
    rw [hI, Ideal.mem_span_singleton]
    fin_cases a <;> fin_cases b
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  have hmk : ∀ q : MvPolynomial (Fin 2) k,
      Ideal.Quotient.mk I (f (ψ q)) = Ideal.Quotient.mk I q := by
    have h2 : ((Ideal.Quotient.mkₐ k I).comp (f.comp ψ)) = Ideal.Quotient.mkₐ k I := by
      refine MvPolynomial.algHom_ext fun j => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [hψ, MvPolynomial.aeval_X, hf, MvPolynomial.rename_X, Ideal.Quotient.eq]
      exact hX _ _
    intro q
    exact AlgHom.congr_fun h2 q
  let φ : MvPolynomial (Fin 1) k →ₗ[MvPolynomial (Fin 1) k]
      (ModuleCat.restrictScalars f.toRingHom).obj
        (ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ I)) :=
    { toFun := fun p => Ideal.Quotient.mk I (f p)
      map_add' := fun p q => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun q p => by
        rw [smul_eq_mul, map_mul, map_mul]
        rfl }
  have hφ : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have h3 : Ideal.Quotient.mk I (f p) = Ideal.Quotient.mk I (f q) := hpq
      rw [Ideal.Quotient.eq] at h3
      have h4 := hψI _ h3
      rw [map_sub, hψf, hψf, sub_eq_zero] at h4
      exact h4
    · intro m
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) m
      exact ⟨ψ q, hmk q⟩
  exact ⟨(LinearEquiv.ofBijective φ hφ).symm⟩

/-- **The minus homology of the unknot over one chosen variable.**  For the grid diagram of the
unknot of grid number two, a sign assignment and a domain of coefficients, the minus homology is
a free module of rank one over the polynomial ring in the variable of either column. -/
theorem unknotTwo_nonempty_markedMinusHomology_linearEquiv [IsDomain k] (S : SignAssignment 2)
    (c : Fin 2) :
    Nonempty (unknotTwo.markedMinusHomology k S.sign ![c] ≃ₗ[MvPolynomial (Fin 1) k]
      MvPolynomial (Fin 1) k) := by
  obtain ⟨e⟩ := unknotTwo_minusHomology_linearEquiv_of_signAssignment k S
  obtain ⟨e'⟩ := nonempty_restrictScalars_quotient_linearEquiv (k := k) c
  exact ⟨(restrictScalarsLinearEquiv
    (MvPolynomial.rename (R := k) ![c]).toRingHom
    (M := (unknotTwo.minusHomology k S.sign).toModule)
    (N := ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k ⧸ Ideal.span
      {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})) e).trans e'⟩

/-- The two columns of the grid diagram of the unknot of grid number two lie on the same
component. -/
theorem unknotTwo_comp_eq (i j : Fin 2) : unknotTwo.comp i = unknotTwo.comp j := by
  revert i j
  decide +kernel

/-- The columns `0` and `2` of the grid diagram of the Hopf link of grid number four lie on the
same component. -/
theorem hopfFour_comp_zero_eq_comp_two : hopfFour.comp 0 = hopfFour.comp 2 := by decide +kernel

/-- **For the Hopf link the variables of the two components act differently.**  Over the field
with two elements, the minus homology of `Grid.Diagram.hopfFour` over the variables of the
columns `0` and `1`, which lie on different components, has a class whose products with the two
variables are different. -/
theorem hopfFour_exists_markedMinusHomology_X_smul_ne (S : EmptyRectB 4 → ℤˣ) :
    ∃ ξ : hopfFour.markedMinusHomology (ZMod 2) S ![0, 1],
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) • ξ ≠
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) • ξ := by
  obtain ⟨ξ, hξ⟩ := hopfFour_exists_X_smul_ne S
  refine ⟨ξ, fun h => hξ ?_⟩
  have h0 := markedMinusHomology_X_smul (k := ZMod 2) hopfFour S ![0, 1] 0 ξ
  have h1 := markedMinusHomology_X_smul (k := ZMod 2) hopfFour S ![0, 1] 1 ξ
  exact h0.symm.trans (h.trans h1)

end Diagram

end Grid
