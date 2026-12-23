import Canon.LieSuper.EnvelopingValue
import Canon.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.IntervalDescent
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.LieSuper.Enveloping
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The image of the tensor of a diagram in the universal enveloping superalgebra

The image in the universal enveloping superalgebra `U(g)` of the tensor of a numbered diagram
does not depend on the homogeneous basis in which it is computed, and a homomorphism of algebras
on `U(g)` sends it to the same sum with the images of the basis vectors. For a closed diagram cut
at a point it does not depend on the numbering of the trivalent vertices either. The proofs test
the elements of `U(g)` against linear forms: a linear form `ξ` turns the products of basis
vectors along the loop into a scalar factor of the state sum of the diagram, and the defining
relation of `U(g)` is the exchange identity of this factor.

## Main statements

* `LieSuperalgebraB.envelopingValue_eq_of_basis`: independence of the homogeneous basis.
* `LieSuperalgebraB.algHom_envelopingValue`: the image under a homomorphism of algebras.
* `LieSuperalgebraB.stuOn_wordWeight`: the exchange identity of the factor of a linear form.
* `LieSuperalgebraB.envelopingValue_map_eq_of_numbering`: independence of the numbering of the
  trivalent vertices of a closed diagram.
* `LieSuperalgebraB.supertrace_algHom_envelopingValue`: the supertrace of the image under a
  homomorphism of algebras to the matrices.
-/


noncomputable section

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LieSuper

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

omit [AddCommGroup L] [Module K L] in
/-- Two vectors on which all linear forms agree are equal. -/
theorem eq_of_forall_dual_apply_eq {V : Type*} [AddCommGroup V] [Module K V] {u v : V}
    (h : ∀ ξ : Module.Dual K V, ξ u = ξ v) : u = v :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K (u - v)).mp fun ξ => by
    rw [map_sub, h ξ, sub_self])

section BasisChange

omit [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The product of the images under a linear map of vectors of a basis `b'`, expanded in a
basis `b`. -/
theorem prod_ofFn_map_basis_eq_sum {A : Type*} [Semiring A] [Algebra K A]
    (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) (f : L →ₗ[K] A) {m : ℕ}
    (a' : Fin m → ι') :
    (List.ofFn fun i => f (b' (a' i))).prod = ∑ a : Fin m → ι,
      (∏ l : Fin m, b.repr (b' (a' l)) (a l)) • (List.ofFn fun i => f (b (a i))).prod := by
  have e : ∀ i' : ι', f (b' i') = ∑ j, b.repr (b' i') j • f (b j) := by
    intro i'
    conv_lhs => rw [← b.sum_repr (b' i')]
    simp only [map_sum, map_smul]
  calc (List.ofFn fun i => f (b' (a' i))).prod
      = MultilinearMap.mkPiAlgebraFin K m A (fun i => ∑ j, b.repr (b' (a' i)) j • f (b j)) := by
        rw [MultilinearMap.mkPiAlgebraFin_apply]
        congr 2
        funext i
        exact e _
    _ = ∑ a : Fin m → ι, MultilinearMap.mkPiAlgebraFin K m A
          (fun i => b.repr (b' (a' i)) (a i) • f (b (a i))) :=
        MultilinearMap.map_sum _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]

/-- The image in `U(g)` of the tensor of a diagram with numbered vertices and legs does not
depend on the homogeneous basis in which it is computed; the two bases may be indexed by
different types, and nothing is asked of the form. -/
theorem envelopingValue_eq_of_basis (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι')
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    g.envelopingValue B b' D = g.envelopingValue B b D := by
  unfold envelopingValue
  have h1 : ∀ a' : Fin m → ι', g.tensorCoeff B b' D a' •
      (List.ofFn fun i => UniversalEnveloping.ι g (b'.basis (a' i))).prod =
      ∑ a : Fin m → ι, (g.tensorCoeff B b' D a' *
        ∏ l : Fin m, b.basis.repr (b'.basis (a' l)) (a l)) •
        (List.ofFn fun i => UniversalEnveloping.ι g (b.basis (a i))).prod := by
    intro a'
    rw [prod_ofFn_map_basis_eq_sum b.basis b'.basis (UniversalEnveloping.ι g) a', Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_tensorCoeff_mul_prod_repr b b' D a, Finset.sum_smul]

/-- A homomorphism of algebras on `U(g)` sends the image of the tensor of a diagram to the sum,
over the labellings of the legs, of the coefficient of the tensor times the product of the
images of the basis vectors. -/
theorem algHom_envelopingValue {A : Type*} [Semiring A] [Algebra K A]
    (Φ : UniversalEnveloping g →ₐ[K] A) (b : g.HomogeneousBasis ι) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) :
    Φ (g.envelopingValue B b D) = ∑ a : Fin m → ι, g.tensorCoeff B b D a •
      (List.ofFn fun i => Φ (UniversalEnveloping.ι g (b.basis (a i)))).prod := by
  unfold envelopingValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_list_prod, List.map_ofFn]
  rfl

end BasisChange

section Dual

/-- The factor that a linear form `ξ` on `U(g)` gives to a list of labels: the value of `ξ` on
the product of the images in `U(g)` of the basis vectors with these labels. -/
def wordWeight (g : LieSuperalgebraB K L) (b : Module.Basis ι K L)
    (ξ : Module.Dual K (UniversalEnveloping g)) (m : List ι) : K :=
  ξ (m.map fun i => UniversalEnveloping.ι g (b i)).prod

omit [DecidableEq ι] in
/-- A linear form on the image in `U(g)` of the tensor of a diagram: the sum over the labellings
of the legs of the coefficient of the tensor times the factor of the list of the labels. -/
theorem dual_envelopingValue [DecidableEq ι] (b : g.HomogeneousBasis ι)
    (ξ : Module.Dual K (UniversalEnveloping g)) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    ξ (g.envelopingValue B b D) =
      ∑ a : Fin m → ι, g.tensorCoeff B b D a * wordWeight g b.basis ξ (List.ofFn a) := by
  unfold envelopingValue wordWeight
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, List.map_ofFn]
  rfl

variable (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)

include h in
/-- The defining relation of `U(g)` is the exchange identity, at every place, of the factor that
a linear form on `U(g)` gives to the lists of labels. -/
theorem stuOn_wordWeight (ξ : Module.Dual K (UniversalEnveloping g)) (k r : ℕ) :
    StuOn b.degree (casimirMatrix B b.basis)
      (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
      (wordWeight g b.basis ξ) k r := by
  intro m₁ x y m₂ _ _
  have hb := b.mem_part
  have hG := h.isUnit_det_toMatrix b.basis
  set P₁ := (m₁.map fun i => UniversalEnveloping.ι g (b.basis i)).prod with hP₁
  set P₂ := (m₂.map fun i => UniversalEnveloping.ι g (b.basis i)).prod with hP₂
  have hw1 : ∀ j, wordWeight g b.basis ξ (m₁ ++ j :: m₂) =
      ξ (P₁ * (UniversalEnveloping.ι g (b.basis j) * P₂)) := by
    intro j
    unfold wordWeight
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have hw2 : ∀ u v, wordWeight g b.basis ξ (m₁ ++ u :: v :: m₂) =
      ξ (P₁ * (UniversalEnveloping.ι g (b.basis u) *
        (UniversalEnveloping.ι g (b.basis v) * P₂))) := by
    intro u v
    unfold wordWeight
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons]
  have hX : g.bracket (b.basis y) (b.basis x) ∈ g.part (b.degree y + b.degree x) :=
    g.bracket_mem _ _ _ _ (hb y) (hb x)
  have key := sum_casimirMatrix_form h hb hG
    (fun α _ => -(ksgn K (b.degree x) (b.degree y) *
      (ksgn K α (b.degree x) * ksgn K α (b.degree y)))) hX
    (fun e => ξ (P₁ * (UniversalEnveloping.ι g (b.basis e) * P₂)))
  have hL : (∑ i, ∑ j, ksgn K (b.degree x) (b.degree y) *
        (ksgn K (b.degree i) (b.degree x) * ksgn K (b.degree i) (b.degree y)) *
        casimirMatrix B b.basis i j *
        -B (g.bracket (b.basis i) (b.basis y)) (b.basis x) *
        wordWeight g b.basis ξ (m₁ ++ j :: m₂)) =
      ∑ a, ∑ e, -(ksgn K (b.degree x) (b.degree y) *
        (ksgn K (b.degree a) (b.degree x) * ksgn K (b.degree a) (b.degree y))) *
        casimirMatrix B b.basis a e *
        B (b.basis a) (g.bracket (b.basis y) (b.basis x)) *
        ξ (P₁ * (UniversalEnveloping.ι g (b.basis e) * P₂)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.invariant (b.basis i) (b.basis y) (b.basis x), hw1]
    ring
  have hsum : (∑ e, b.basis.repr (g.bracket (b.basis y) (b.basis x)) e *
      ξ (P₁ * (UniversalEnveloping.ι g (b.basis e) * P₂))) =
      ξ (P₁ * (UniversalEnveloping.ι g (g.bracket (b.basis y) (b.basis x)) * P₂)) := by
    conv_rhs => rw [← b.basis.sum_repr (g.bracket (b.basis y) (b.basis x))]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, smul_eq_mul]
  have hι : UniversalEnveloping.ι g (g.bracket (b.basis y) (b.basis x)) =
      UniversalEnveloping.ι g (b.basis y) * UniversalEnveloping.ι g (b.basis x) -
        ksgn K (b.degree y) (b.degree x) •
          (UniversalEnveloping.ι g (b.basis x) * UniversalEnveloping.ι g (b.basis y)) := by
    rw [UniversalEnveloping.ι_mul_ι (hb y) (hb x), neg_one_pow_val_mul]
    abel
  rw [hL, key, hsum, hι, hw2, hw2]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul,
    mul_assoc]
  have k1 := ksgn_contract (R := K) (b.degree x) (b.degree y)
  have k2 := ksgn_mul_self (R := K) (b.degree x) (b.degree y)
  rw [ksgn_comm (b.degree y) (b.degree x)]
  linear_combination
    (-(ksgn K (b.degree x) (b.degree y) *
      (ξ (P₁ * (UniversalEnveloping.ι g (b.basis y) *
          (UniversalEnveloping.ι g (b.basis x) * P₂))) -
        ksgn K (b.degree x) (b.degree y) *
          ξ (P₁ * (UniversalEnveloping.ι g (b.basis x) *
            (UniversalEnveloping.ι g (b.basis y) * P₂)))))) * k1 +
    ξ (P₁ * (UniversalEnveloping.ι g (b.basis x) *
      (UniversalEnveloping.ι g (b.basis y) * P₂))) * k2

include h in
/-- A linear form on the image in `U(g)` of the tensor of a closed diagram cut at a point, for
any numbering of the trivalent vertices: the state sum of the diagram with the factor that the
linear form gives to the lists of labels. -/
theorem dual_envelopingValue_map (ξ : Module.Dual K (UniversalEnveloping g))
    (D : TangleDiagram Unit) {n : ℕ} (e : D.V ≃ Fin n) :
    ξ (g.envelopingValue B b (D.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex))) =
      TangleDiagram.closedSum b.degree (casimirMatrix B b.basis)
        (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
        (wordWeight g b.basis ξ) D := by
  have hb := b.mem_part
  have hG := h.isUnit_det_toMatrix b.basis
  rw [dual_envelopingValue, TangleDiagram.closedSum_eq_sum_superStateSum _ _ _ _
    (fun i j (hij : b.degree i ≠ b.degree j) => casimirMatrix_eq_zero h hb hG hij)
    (casimirMatrix_symm h hb hG)
    (fun i j k (hijk : b.degree i + b.degree j + b.degree k ≠ 0) =>
      structure_eq_zero h hb hijk) D e]
  rfl

include h in
/-- The image in `U(g)` of the tensor of a closed diagram cut at a point does not depend on the
numbering of the trivalent vertices. -/
theorem envelopingValue_map_eq_of_numbering (D : TangleDiagram Unit) {n n' : ℕ} (e : D.V ≃ Fin n)
    (e' : D.V ≃ Fin n') :
    g.envelopingValue B b (D.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) =
      g.envelopingValue B b (D.graph.map
        (Equiv.sumCongr (Equiv.prodCongr e' (Equiv.refl (Fin 3))) D.legIndex)) :=
  eq_of_forall_dual_apply_eq fun ξ => by
    rw [dual_envelopingValue_map h b ξ D e, dual_envelopingValue_map h b ξ D e']

end Dual

section Small

/-- The image in `U(g)` of the tensor of a diagram without trivalent vertices and without legs is
the unit. -/
theorem envelopingValue_eq_one (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι) {n m : ℕ}
    (hn : n = 0) (hm : m = 0) (D : Diagram (Fin n) (Fin m)) : g.envelopingValue B b D = 1 := by
  subst hn hm
  unfold envelopingValue
  rw [Fintype.sum_unique]
  simp [tensorCoeff, superStateSum, edgeWeight, Jacobi.Diagram.koszul]

/-- The tensor of a diagram without trivalent vertices on two legs, which are then joined by an
edge, is the Casimir tensor of the form. -/
theorem tensorCoeff_of_isEmpty_fin_two (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι)
    (D : Diagram (Fin 0) (Fin 2)) (a : Fin 2 → ι) :
    g.tensorCoeff B b D a = casimirMatrix B b.basis (a 0) (a 1) := by
  have h : ∀ l : Fin 2, D.pair (Sum.inr l) = Sum.inr (Equiv.swap 0 1 l) := by
    intro l
    have hne := D.pair_ne (Sum.inr l)
    rcases hx : D.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact v.elim0
    · rw [hx] at hne
      have hl : l' ≠ l := fun e => hne (by rw [e])
      congr 1
      revert hl
      fin_cases l <;> fin_cases l' <;> simp
  unfold tensorCoeff superStateSum
  rw [Fintype.sum_unique, Finset.prod_of_isEmpty, mul_one]
  simp [edgeWeight, Jacobi.Diagram.koszul, edgeRank, h, rank, Fintype.prod_sum_type,
    Fin.prod_univ_two]

/-- The image in `U(g)` of the tensor of a diagram without trivalent vertices on two legs is the
Casimir element of the form: the sum of the Casimir coefficients times the products of the images
of two basis vectors. -/
theorem envelopingValue_eq_sum_casimirMatrix (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (hn : n = 0) (hm : m = 2)
    (D : Diagram (Fin n) (Fin m)) :
    g.envelopingValue B b D = ∑ i, ∑ j, casimirMatrix B b.basis i j •
      (UniversalEnveloping.ι g (b.basis i) * UniversalEnveloping.ι g (b.basis j)) := by
  subst hn hm
  unfold envelopingValue
  rw [← Equiv.sum_comp (finTwoArrowEquiv ι).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tensorCoeff_of_isEmpty_fin_two]
  simp

end Small

section Representation

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The supertrace of the image of the tensor of a diagram whose vertices and legs are numbered
under a linear map `ρ` to the matrices, computed in a homogeneous basis `b`: the sum, over the
labellings `a` of the legs by basis vectors, of the coefficient of the tensor of the diagram
times the supertrace of the product of the matrices `ρ (b (a 0)), …, ρ (b (a (m - 1)))`. -/
def closedValue {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) (b : g.HomogeneousBasis ι)
    (ε : κ → ZMod 2) (ρ : L →ₗ[R] Matrix κ κ R) {n m : ℕ} (D : Jacobi.Diagram (Fin n) (Fin m)) :
    R :=
  ∑ a : Fin m → ι,
    g.tensorCoeff B b D a * Matrix.supertrace ε (List.ofFn fun i => ρ (b.basis (a i))).prod

/-- The supertrace of the image, under a homomorphism of algebras from `U(g)` to the matrices
that restricts to `ρ` on `g`, of the image in `U(g)` of the tensor of a numbered diagram: the sum
over the labellings of the legs of the coefficient of the tensor times the supertrace of the
product of the matrices of the labels. -/
theorem supertrace_algHom_envelopingValue (b : g.HomogeneousBasis ι) (ε : κ → ZMod 2)
    {ρ : L →ₗ[K] Matrix κ κ K} (Φ : UniversalEnveloping g →ₐ[K] Matrix κ κ K)
    (hΦ : ∀ x, Φ (UniversalEnveloping.ι g x) = ρ x) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    Matrix.supertrace ε (Φ (g.envelopingValue B b D)) = g.closedValue B b ε ρ D := by
  rw [algHom_envelopingValue, map_sum]
  unfold closedValue
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [hΦ]

end Representation

end LieSuperalgebraB
