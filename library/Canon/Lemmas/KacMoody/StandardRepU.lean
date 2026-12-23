/-
The standard representation of `sl₃` and the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.StandardRep
import Canon.Lemmas.KacMoody.FixedPoint.Torsion

/-!
# The standard representation of `sl₃` seen from the 2-category of Khovanov and Lauda

The scalars of the standard representation of `sl₃` (`Canon.Lemmas.KacMoody.StandardRep`)
satisfy the relations of Rouquier's 2-category `KacMoody.A` between the words supported on its
three weights, for the matrix `Q a b` with `Q_{false,true}(u, v) = a u + b v` and
`Q_{true,false}(u, v) = b u + a v`. Brundan's substitution `KacMoody.imgUA` sends the relations
of the 2-category `KacMoody.U` of Khovanov and Lauda to relations of `A`
(`KacMoody.subst_imgUA_mem_rel_of_cartanDatum`) when `a` and `b` are units and the bubble
parameters satisfy `c (λ + α_j) i = t_{ij} c λ i`, where `t_{false,true} = a`,
`t_{true,false} = b` and `t_{ii} = 1`. So over a non-zero commutative ring the identity
2-morphisms of the supported 1-morphisms of `U` are not zero:

* `KacMoody.StandardRep.one_notMem_rel_U`: the empty diagram of a supported word is not a
  relation of `U`;
* `KacMoody.StandardRep.U_id_ne_zero_of_supported`: `𝟙 f ≠ 0` for a 1-morphism `f` of `U`
  with a supported word;
* `KacMoody.StandardRep.U_id_E_false_ne_zero`, `KacMoody.StandardRep.U_id_E_true_ne_zero`: the
  two generating 1-morphisms `E_false 1_{ε₂}` and `E_true 1_{ε₃}`.

Here `t_{false,true} ≠ t_{true,false}` is allowed, so the law of the bubble parameters is seen
with its indices and its leading coefficients.
-/

namespace KacMoody.StandardRep

open PresentedBicategory CategoryTheory

variable {k : Type*} [CommRing k]

/-- The Cartan datum of `sl₃`: the Cartan matrix with off-diagonal entries `-1`, with
symmetrizers `1`. -/
def cartanDatum : QuantumGroup.CartanDatum Bool where
  cartan := fun i j => if i = j then 2 else -1
  d := fun _ => 1
  cartan_diag := fun i => if_pos rfl
  cartan_nonpos := fun i j hij => by simp [hij]
  d_pos := fun _ => Nat.one_pos
  symm := fun i j => by simp [eq_comm]

/-- The simple roots and coroots of `sl₃` pair to its Cartan matrix. -/
theorem coroot_root (i j : Bool) : coroot i (root j) = cartanDatum.cartan i j := by
  cases i <;> cases j <;> rfl

/-- The matrix `Q a b` vanishes on the diagonal. -/
theorem Q_self (a b : k) (i : Bool) : Q a b i i = 0 := by simp [Q]

/-- The matrix `Q a b` is symmetric up to the exchange of the two variables. -/
theorem Q_symm (a b : k) (i j : Bool) :
    Q a b i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q a b j i) := by
  cases i <;> cases j <;> simp [Q, add_comm]

/-- The entries of the matrix `Q a b` are homogeneous of degree `2` for the weights `2` of the
two variables. -/
theorem Q_homogeneous (a b : k) (i j : Bool) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![cartanDatum.pairing i i, cartanDatum.pairing j j]
      (Q a b i j) (-(2 * cartanDatum.pairing i j)) := by
  have h1 : ∀ (r s : k), MvPolynomial.IsWeightedHomogeneous (![2, 2] : Fin 2 → ℤ)
      (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) k) 2 := fun r s =>
    ((MvPolynomial.isWeightedHomogeneous_X k (![2, 2] : Fin 2 → ℤ) 0).C_mul r).add
      ((MvPolynomial.isWeightedHomogeneous_X k (![2, 2] : Fin 2 → ℤ) 1).C_mul s)
  cases i <;> cases j <;> first | exact absurd rfl hij | skip
  · simpa [Q, QuantumGroup.CartanDatum.pairing, cartanDatum] using h1 a b
  · simpa [Q, QuantumGroup.CartanDatum.pairing, cartanDatum] using h1 b a

/-- The coefficient of `u` in `Q_{false,true}` is `a` and in `Q_{true,false}` is `b`. -/
theorem coeff_Q (a b : kˣ) (i j : Bool) (hij : i ≠ j) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-cartanDatum.cartan i j).toNat)
        (Q (a : k) b i j) =
      ((if i = j then 1 else if j then a else b : kˣ) : k) := by
  have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at this
  cases i <;> cases j <;> first | exact absurd rfl hij | skip
  · simp [Q, cartanDatum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01]
  · simp [Q, cartanDatum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01]

variable [Nontrivial k] (a b : kˣ) (c : ℤ × ℤ → Bool → kˣ)
  (hc : ∀ lam i j, c (lam + root j) i = (if i = j then 1 else if j then a else b) * c lam i)

include hc

/-- In the 2-category of Khovanov and Lauda of `sl₃` over a non-zero commutative ring, with the
matrix `Q a b` for units `a`, `b` and bubble parameters `c` with
`c (λ + α_j) i = t_{ij} c λ i`, the empty diagram of a word supported on the weights of the
standard representation is not a relation. -/
theorem one_notMem_rel_U {lam : ℤ × ℤ} {x : List (Letter Bool)}
    (hx : Supported (act root) support lam x) :
    (1 : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (LeftGen Bool (ℤ × ℤ)))) ∉
      U.rel root coroot k (Q (a : k) b) c lam x x := by
  intro h
  have hR := subst_imgUA_mem_rel_of_cartanDatum cartanDatum root coroot coroot_root k
    (Q (a : k) b) (Q_self _ _) (Q_symm _ _) (Q_homogeneous _ _)
    (fun i j => if i = j then 1 else if j then a else b) (coeff_Q a b)
    (fun i => if_pos rfl) c hc
  have h' := subst_mem_ideal (imgUA_mem_cells k root coroot c) hR h
  rw [map_one] at h'
  have h0 := charHom_eq_zero_of_mem_ideal (charHom_A (a : k) b (0 : Bool → k) (by simp))
    hx hx h'
  rw [map_one] at h0
  exact one_ne_zero h0

variable [Fact (IsBubbleCompatible root coroot (Q (a : k) b) c)]

/-- In the 2-category of Khovanov and Lauda of `sl₃` over a non-zero commutative ring, with the
matrix `Q a b` for units `a`, `b` and bubble parameters `c` with
`c (λ + α_j) i = t_{ij} c λ i`, the identity 2-morphism of a 1-morphism whose word is supported
on the weights of the standard representation is not zero. -/
theorem U_id_ne_zero_of_supported {x y : U k root coroot (Q (a : k) b) c} (f : x ⟶ y)
    (hf : Supported (act root) support x.as f.1) : 𝟙 f ≠ 0 := fun h0 =>
  one_notMem_rel_U a b c hc hf
    ((cell_eq_zero_iff (f := f) (g := f) (m := 1) (hm := one_mem_cells x.as f.1)).1 h0)

/-- The identity 2-morphism of `E_false 1_{ε₂}` is not zero. -/
theorem U_id_E_false_ne_zero :
    𝟙 (U.E k root coroot (Q (a : k) b) c false (-1, 1) ((-1, 1) + root false) rfl) ≠ 0 :=
  U_id_ne_zero_of_supported a b c hc _ (by simp [U.E, U.obj, homMk, PresentedBicategory.as,
    PresentedBicategory.mk, wordAct, act, root, support])

/-- The identity 2-morphism of `E_true 1_{ε₃}` is not zero. -/
theorem U_id_E_true_ne_zero :
    𝟙 (U.E k root coroot (Q (a : k) b) c true (0, -1) ((0, -1) + root true) rfl) ≠ 0 :=
  U_id_ne_zero_of_supported a b c hc _ (by simp [U.E, U.obj, homMk, PresentedBicategory.as,
    PresentedBicategory.mk, wordAct, act, root, support])

end KacMoody.StandardRep
