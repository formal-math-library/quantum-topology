import Canon.KLR.TensorProductK0
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.OneStrand
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Lemmas.KLR.TensorProductK0
import Canon.Lemmas.KTheory.EulerSeries

/-!
# The Euler form of Webster's tensor product algebras

Facts on the Euler form `⟨[P], [P']⟩ = dim_q Hom(P, P')` of `K₀(T^λ) = ⨁_ν K₀(T^λ_ν)`, with
values in the Laurent series `ℤ((q))` (`KLR.TensorProductAlgebra.K0.IsEulerForm`): it is the
orthogonal sum of the Euler forms of the blocks, there is at most one, it exists when all
blocks are finite-dimensional, it is antilinear in the first variable and linear in the second
for the shift, and on the classes of the projective modules of two Stendhal triples it is the
graded dimension of the corner `e(s) T^λ e(t)`. In the block without black strands, where
`T^λ_0 = k`, the class of the projective module has Euler form `1` with itself. For one red
strand with weight `λ` and one black strand with label `i`, where `T^λ = k[y]/(y ^ λ^i)`, it is
`1 + q ^ (2 d_i) + ⋯ + q ^ (2 d_i (λ^i - 1))`; for any number of red strands and one black
strand it is the graded dimension of the corners `e(q) T^λ e(p)`. For a symmetric form the
Euler form is symmetric on the classes of the projective modules of the triples, by the
reflection of diagrams.
-/

universe u v

namespace KLR

namespace TensorProductAlgebra

namespace K0

open KTheory IdemModule LaurentPolynomial CategoryTheory DirectSum

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ)

/-- A biadditive map on `K₀(T^λ)` is the Euler form exactly when the summands of different
blocks are orthogonal and its restriction to each block is the Euler form of the block. -/
theorem isEulerForm_iff
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ} :
    IsEulerForm c d Q lam B ↔
      (∀ (ν ν' : Multiset I) (x : GradedK0 (grading c d Q lam ν))
        (y : GradedK0 (grading c d Q lam ν')), ν ≠ ν' →
        B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν x)
          (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν' y) = 0) ∧
      ∀ ν, GradedK0.IsEulerSeries (blockForm B ν) :=
  Iff.rfl

/-- The orthogonal sum of the Euler forms of the blocks is the Euler form of `K₀(T^λ)`. -/
theorem isEulerForm_sumForm
    {B : ∀ ν : Multiset I, GradedK0 (grading c d Q lam ν) →+
      GradedK0 (grading c d Q lam ν) →+ LaurentSeries ℤ}
    (hB : ∀ ν, GradedK0.IsEulerSeries (B ν)) : IsEulerForm c d Q lam (sumForm B) := by
  refine ⟨fun ν ν' x y h => sumForm_of_of_ne B h x y, fun ν P P' hP hP' n => ?_⟩
  rw [sumForm_of_of_self]
  exact hB ν P P' hP hP' n

/-- There is at most one Euler form on `K₀(T^λ)`. -/
theorem IsEulerForm.eq
    {B B' : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (h' : IsEulerForm c d Q lam B') : B = B' := by
  refine DirectSum.addHom_ext fun ν x => DirectSum.addHom_ext fun ν' y => ?_
  by_cases hν : ν = ν'
  · subst hν
    have key := GradedK0.IsEulerSeries.eq (((isEulerForm_iff c d Q lam).1 h).2 ν)
      (((isEulerForm_iff c d Q lam).1 h').2 ν)
    exact DFunLike.congr_fun (DFunLike.congr_fun key x) y
  · rw [h.1 ν ν' x y hν, h'.1 ν ν' x y hν]

/-- If all blocks `T^λ_ν` are finite-dimensional, `K₀(T^λ)` has an Euler form. -/
theorem exists_isEulerForm (hfin : ∀ ν, Module.Finite k (TensorProductAlgebra Q lam ν)) :
    ∃ B, IsEulerForm c d Q lam B := by
  have h : ∀ ν : Multiset I, ∃ B : GradedK0 (grading c d Q lam ν) →+
      GradedK0 (grading c d Q lam ν) →+ LaurentSeries ℤ, GradedK0.IsEulerSeries B := fun ν =>
    haveI := hfin ν
    GradedK0.exists_isEulerSeries
  exact ⟨sumForm fun ν => (h ν).choose, isEulerForm_sumForm c d Q lam fun ν => (h ν).choose_spec⟩

/-- Without red strands `K₀(T^λ)` has an Euler form: every block is `k` or the zero ring. -/
theorem exists_isEulerForm_of_no_red (lam : Fin 0 → I → ℕ) : ∃ B, IsEulerForm c d Q lam B :=
  exists_isEulerForm c d Q lam (finite_of_no_red Q lam)

/-- With one label and one red strand of weight at most one, `K₀(T^λ)` has an Euler form: the
block without black strands is `k`, the block with one black strand is `k` or zero, and the
other blocks are zero. For the weight one this is the algebra of the two-dimensional
representation of `sl₂`. -/
theorem exists_isEulerForm_of_le_one [Subsingleton I] (lam : Fin 1 → I → ℕ)
    (h1 : ∀ i, lam 0 i ≤ 1) : ∃ B, IsEulerForm c d Q lam B :=
  exists_isEulerForm c d Q lam (finite_of_le_one Q lam h1)

/-- The Euler form of `K₀(T^λ)` is linear in the second variable for the shift: shifting the
second variable up by `a` multiplies the form by `q ^ a`. -/
theorem IsEulerForm.T_smul_right
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (a : ℤ)
    (x y : ⨁ ν, GradedK0 (grading c d Q lam ν)) :
    B x ((T a : LaurentPolynomial ℤ) • y) = HahnSeries.single a (1 : ℤ) * B x y := by
  induction y using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, mul_add]
  | of ν' y =>
    rw [← DirectSum.of_smul]
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, mul_zero]
    | add x x' hx hx' =>
      rw [map_add, AddMonoidHom.add_apply, hx, hx', AddMonoidHom.add_apply, mul_add]
    | of ν x =>
      by_cases hν : ν = ν'
      · subst hν
        exact GradedK0.IsEulerSeries.T_smul_right (((isEulerForm_iff c d Q lam).1 h).2 ν) a x y
      · rw [h.1 ν ν' x _ hν, h.1 ν ν' x y hν, mul_zero]

/-- The Euler form of `K₀(T^λ)` is antilinear in the first variable for the shift: shifting
the first variable up by `a` multiplies the form by `q ^ (-a)`. -/
theorem IsEulerForm.T_smul_left
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (a : ℤ)
    (x y : ⨁ ν, GradedK0 (grading c d Q lam ν)) :
    B ((T a : LaurentPolynomial ℤ) • x) y = HahnSeries.single (-a) (1 : ℤ) * B x y := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, AddMonoidHom.zero_apply, mul_zero]
  | add x x' hx hx' =>
    rw [smul_add, map_add, AddMonoidHom.add_apply, hx, hx', map_add, AddMonoidHom.add_apply,
      mul_add]
  | of ν x =>
    rw [← DirectSum.of_smul]
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', map_add, mul_add]
    | of ν' y =>
      by_cases hν : ν = ν'
      · subst hν
        exact GradedK0.IsEulerSeries.T_smul_left (((isEulerForm_iff c d Q lam).1 h).2 ν) a x y
      · rw [h.1 ν ν' _ y hν, h.1 ν ν' x y hν, mul_zero]

/-- The Euler form on the classes of the projective modules of two Stendhal triples of one
block: `dim_q Hom(T^λ e(s), T^λ e(t)) = dim_q e(s) T^λ e(t)`. The component of degree `n` of
the corner `e(s) T^λ e(t)` is finite-dimensional, and its dimension is the coefficient of
`q ^ n`. -/
theorem IsEulerForm.coeff_projClass
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) {ν : Multiset I} (s t : StendhalTriple lam ν) (n : ℤ) :
    Module.Finite k (corner (grading c d Q lam ν) (idem Q lam s) (idem Q lam t) n) ∧
      (B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam s))
        (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν
          (projClass c d Q lam t))).coeff n =
        (Module.finrank k
          (corner (grading c d Q lam ν) (idem Q lam s) (idem Q lam t) n) : ℤ) := by
  have key := GradedK0.IsEulerSeries.coeff_ofIdem_single (((isEulerForm_iff c d Q lam).1 h).2 ν)
    (idem Q lam s) (idem_mul_idem Q lam s) (idem_mem_grading c d Q lam s) 0
    (idem Q lam t) (idem_mul_idem Q lam t) (idem_mem_grading c d Q lam t) 0 n
  rw [add_zero, sub_zero] at key
  exact key

/-- The Euler form on the classes of the projective modules of two Stendhal triples of one
block, when the corner `e(s) T^λ e(t)` has a basis of homogeneous elements `b j` of degrees
`deg j`: it is the graded dimension `∑ j, q ^ deg j` of the corner. -/
theorem IsEulerForm.projClass_of_basis
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) {ν : Multiset I} (s t : StendhalTriple lam ν) {J : Type}
    [Fintype J] (b : J → TensorProductAlgebra Q lam ν) (deg : J → ℤ)
    (hli : LinearIndependent k b)
    (hspan : ∀ x, idem Q lam s * x * idem Q lam t = x ↔ x ∈ Submodule.span k (Set.range b))
    (hb : ∀ j, b j ∈ grading c d Q lam ν (deg j)) :
    B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam s))
      (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam t)) =
      ∑ j, HahnSeries.single (deg j) (1 : ℤ) :=
  GradedK0.IsEulerSeries.ofIdem_single_of_basis (((isEulerForm_iff c d Q lam).1 h).2 ν)
    (idem Q lam s) (idem_mul_idem Q lam s) (idem_mem_grading c d Q lam s)
    (idem Q lam t) (idem_mul_idem Q lam t) (idem_mem_grading c d Q lam t) b deg hli hspan hb

omit [DecidableEq I] [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)] in
/-- The reflection of diagrams about a horizontal axis maps the component of degree `n` of the
corner `e(s) T^λ e(t)` onto that of `e(t) T^λ e(s)`, for a symmetric form `c`. -/
theorem map_flip_corner (hc : ∀ i j, c i j = c j i) {ν : Multiset I} (s t : StendhalTriple lam ν)
    (n : ℤ) :
    (corner (grading c d Q lam ν) (idem Q lam s) (idem Q lam t) n).map (flip Q lam) =
      corner (grading c d Q lam ν) (idem Q lam t) (idem Q lam s) n := by
  have key : ∀ (s t : StendhalTriple lam ν) (x : TensorProductAlgebra Q lam ν),
      x ∈ corner (grading c d Q lam ν) (idem Q lam s) (idem Q lam t) n →
      flip Q lam x ∈ corner (grading c d Q lam ν) (idem Q lam t) (idem Q lam s) n := by
    rintro s t x ⟨hx, hxn⟩
    refine ⟨?_, flip_mem_grading Q lam c d hc hxn⟩
    conv_rhs => rw [← hx]
    rw [flip_mul, flip_mul, flip_idem, flip_idem, mul_assoc]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact key s t x hx
  · intro y hy
    exact ⟨flip Q lam y, key t s y hy, flip_flip Q lam y⟩

omit [DecidableEq I] [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)] in
/-- The components of degree `n` of the corners `e(s) T^λ e(t)` and `e(t) T^λ e(s)` have the
same dimension, for a symmetric form `c`. -/
theorem finrank_corner_comm (hc : ∀ i j, c i j = c j i) {ν : Multiset I}
    (s t : StendhalTriple lam ν) (n : ℤ) :
    Module.finrank k (corner (grading c d Q lam ν) (idem Q lam s) (idem Q lam t) n) =
      Module.finrank k (corner (grading c d Q lam ν) (idem Q lam t) (idem Q lam s) n) := by
  rw [← map_flip_corner c d Q lam hc s t n]
  exact (Submodule.equivMapOfInjective (flip Q lam)
    (Function.LeftInverse.injective (flip_flip Q lam)) _).finrank_eq

/-- The Euler form is symmetric on the classes of the projective modules of the Stendhal
triples, for a symmetric form `c`: the reflection of diagrams about a horizontal axis
identifies `e(s) T^λ e(t)` with `e(t) T^λ e(s)`. -/
theorem IsEulerForm.projClass_comm
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (hc : ∀ i j, c i j = c j i) {ν : Multiset I}
    (s t : StendhalTriple lam ν) :
    B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam s))
      (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam t)) =
      B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam t))
        (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) ν (projClass c d Q lam s)) := by
  refine HahnSeries.ext (funext fun n => ?_)
  rw [(h.coeff_projClass c d Q lam s t n).2, (h.coeff_projClass c d Q lam t s n).2,
    finrank_corner_comm c d Q lam hc s t n]

/-- In the block without black strands, where `T^λ_0 = k`, the Euler form of the class of the
projective module of the only triple with itself is `1`. -/
theorem IsEulerForm.projClass_zero
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (s : StendhalTriple lam (0 : Multiset I)) :
    B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) 0 (projClass c d Q lam s))
      (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) 0 (projClass c d Q lam s)) = 1 := by
  have hs : projClass c d Q lam s = GradedK0.ofIdem (Datum.single
      (1 : TensorProductAlgebra Q lam (0 : Multiset I)) (one_mul 1)
      (one_mem_grading Q lam c d) 0) :=
    GradedK0.ofIdem_single_congr (idem_eq_one_zero Q lam s) (idem_mul_idem Q lam s)
      (idem_mem_grading c d Q lam s) _ _ 0
  rw [hs]
  refine HahnSeries.ext (funext fun n => ?_)
  refine (GradedK0.IsEulerSeries.coeff_ofIdem_single (((isEulerForm_iff c d Q lam).1 h).2 0) 1
    (one_mul 1) (one_mem_grading Q lam c d) 0 1 (one_mul 1) (one_mem_grading Q lam c d) 0
    n).2.trans ?_
  rw [add_zero, sub_zero, corner_one_one, finrank_grading_zero, HahnSeries.coeff_one]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, Nat.cast_one]
  · rw [if_neg hn, if_neg hn, Nat.cast_zero]

/-- For one red strand with weight `λ` and one black strand with label `i`, where
`T^λ = k[y]/(y ^ λ^i)` with `y` of degree `2 d_i`, the Euler form of the class of the projective
module `T^λ e(s)` of the triple `s` with the black strand on the right, which is `T^λ` itself,
is its graded dimension `1 + q ^ (2 d_i) + ⋯ + q ^ (2 d_i (λ^i - 1))`. -/
theorem IsEulerForm.projClass_oneRight {lam : Fin 1 → I → ℕ}
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (i : I) :
    B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) {i}
        (projClass c d Q lam (StendhalTriple.oneRight lam i)))
      (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) {i}
        (projClass c d Q lam (StendhalTriple.oneRight lam i))) =
      ∑ a : Fin (lam 0 i), HahnSeries.single (2 * d i * (a : ℕ)) (1 : ℤ) := by
  refine h.projClass_of_basis c d Q lam (StendhalTriple.oneRight lam i)
    (StendhalTriple.oneRight lam i) (dotBasis Q lam i) (fun a => 2 * d i * (a : ℕ))
    (dotBasis Q lam i).linearIndependent (fun x => ?_) fun a => ?_
  · rw [idem_oneRight, one_mul, mul_one, (dotBasis Q lam i).span_eq]
    exact iff_of_true rfl Submodule.mem_top
  · rw [dotBasis_apply]
    exact oneDot_pow_mem_grading Q lam i c d a

/-- For one black strand with label `i` and red strands with weights `λ_1, …, λ_ℓ`, the Euler
form on the classes of the projective modules of the triples with `q` and with `p` red strands
on the left of the black strand is the graded dimension of `e(q) T^λ e(p)`, which has the
basis `y^a π_{qp}`: the sum of `q ^ (2 d_i a + d_i |Λ_q - Λ_p|)` over `a < min(Λ_p, Λ_q)`,
where `Λ_p = λ_1^i + ⋯ + λ_p^i`. -/
theorem IsEulerForm.projClass_onePos
    {B : (⨁ ν, GradedK0 (grading c d Q lam ν)) →+
      (⨁ ν, GradedK0 (grading c d Q lam ν)) →+ LaurentSeries ℤ}
    (h : IsEulerForm c d Q lam B) (i : I) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    B (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) {i}
        (projClass c d Q lam (StendhalTriple.onePos lam i q)))
      (DirectSum.of (fun ν => GradedK0 (grading c d Q lam ν)) {i}
        (projClass c d Q lam (StendhalTriple.onePos lam i p))) =
      ∑ a ∈ Finset.range (min (lamSum lam i p) (lamSum lam i q)),
        HahnSeries.single (2 * d i * (a : ℕ) + d i * |(lamSum lam i q : ℤ) - lamSum lam i p|)
          (1 : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun a : ℕ =>
    HahnSeries.single (2 * d i * (a : ℕ) + d i * |(lamSum lam i q : ℤ) - lamSum lam i p|)
      (1 : ℤ))]
  exact h.projClass_of_basis c d Q lam (StendhalTriple.onePos lam i q)
    (StendhalTriple.onePos lam i p) (oneBasis Q lam i p q)
    (fun a => 2 * d i * ((a : ℕ) : ℤ) + d i * |(lamSum lam i q : ℤ) - lamSum lam i p|)
    (linearIndependent_oneBasis Q lam i hp hq) (idem_mul_mul_idem_eq_iff Q lam i hp hq)
    (oneBasis_mem_grading Q lam i c d hp hq)

end K0

end TensorProductAlgebra

end KLR
