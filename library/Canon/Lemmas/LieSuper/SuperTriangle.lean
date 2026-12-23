import Canon.Lemmas.LieSuper.TreeInsert
import Canon.Lemmas.LieSuper.TensorParity
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.Jacobi.Triangle

/-!
# The tensor of the triangle and the Killing form of a Lie superalgebra

For a metrized Lie superalgebra, the tensor of the triangle, three trivalent vertices joined in a
cycle and carrying one leg each, is computed from the crossings of its edges: its coefficient at
three vectors of a homogeneous basis is, up to a sign given by their degrees, the supertrace of
the product of the maps `ad` of the three dual vectors. The tensor of the tripod is the form on
the bracket of the dual vectors. Since `ad [x, y]` is the graded commutator of `ad x` and `ad y`,
twice the tensor of the triangle is the tensor of the tripod times the ratio of the Killing form,
the supertrace of `ad x ∘ ad y`, to the form.

## Main results

* `Jacobi.Diagram.superStateSum_triangle`, `Jacobi.Diagram.superStateSum_tripod`: the state sums
  of the triangle and of the tripod.
* `LieSuperalgebraB.bracket_bracket_eq_comp_sub`: `ad [x, y]` is the graded commutator of `ad x`
  and `ad y`.
* `LieSuperalgebraB.supertrace_eq_sum_repr`: the supertrace in a homogeneous basis.
* `LieSuperalgebraB.tensorCoeff_triangle`, `LieSuperalgebraB.tensorCoeff_tripod`: the tensors of
  the triangle and of the tripod.
* `LieSuperalgebraB.two_mul_tensorCoeff_triangle`: twice the tensor of the triangle is `c` times
  the tensor of the tripod when the Killing form is `c` times the form.
-/

namespace Jacobi

namespace Diagram

open Function

section Triangle

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)

set_option maxRecDepth 100000 in
/-- The first ends of the edges of the triangle. -/
theorem filter_lt_triangle :
    (Finset.univ.filter fun x : HalfEdge (Fin 3) (Fin 3) => rank x < rank (triangle.pair x)) =
    {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 0), Sum.inl (1, 1),
      Sum.inl (2, 0)} := by
  decide

set_option maxRecDepth 100000 in
/-- The crossing pairs of edges of the triangle. -/
theorem filter_crossing_triangle :
    ((Finset.univ ×ˢ Finset.univ).filter
      fun z : HalfEdge (Fin 3) (Fin 3) × HalfEdge (Fin 3) (Fin 3) =>
        Crossing rank triangle.pair z.1 z.2) =
    {(Sum.inl (0, 0), Sum.inl (1, 0)), (Sum.inl (0, 0), Sum.inl (2, 0)),
      (Sum.inl (0, 1), Sum.inl (0, 2)), (Sum.inl (0, 1), Sum.inl (1, 0)),
      (Sum.inl (0, 1), Sum.inl (1, 1)), (Sum.inl (0, 2), Sum.inl (1, 0)),
      (Sum.inl (0, 2), Sum.inl (1, 1)), (Sum.inl (0, 2), Sum.inl (2, 0)),
      (Sum.inl (1, 0), Sum.inl (2, 0)), (Sum.inl (1, 1), Sum.inl (2, 0))} := by
  decide

/-- The state sum of the triangle, with the signs of the crossings of its edges. -/
theorem superStateSum_triangle_crossings (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (a : Fin 3 → ι) :
    superStateSum p Ω F triangle a =
      ∑ s : Fin 3 × Fin 3 → ι,
        (ksgn R (p (s (0, 0))) (p (s (1, 0))) * ksgn R (p (s (0, 0))) (p (s (2, 0))) *
          ksgn R (p (s (0, 1))) (p (s (0, 2))) * ksgn R (p (s (0, 1))) (p (s (1, 0))) *
          ksgn R (p (s (0, 1))) (p (s (1, 1))) * ksgn R (p (s (0, 2))) (p (s (1, 0))) *
          ksgn R (p (s (0, 2))) (p (s (1, 1))) * ksgn R (p (s (0, 2))) (p (s (2, 0))) *
          ksgn R (p (s (1, 0))) (p (s (2, 0))) * ksgn R (p (s (1, 1))) (p (s (2, 0)))) *
          (Ω (s (0, 0)) (a 0) * Ω (s (0, 1)) (s (1, 2)) * Ω (s (0, 2)) (s (2, 1)) *
            Ω (s (1, 0)) (a 1) * Ω (s (1, 1)) (s (2, 2)) * Ω (s (2, 0)) (a 2)) *
          (F (s (0, 0)) (s (0, 1)) (s (0, 2)) * F (s (1, 0)) (s (1, 1)) (s (1, 2)) *
            F (s (2, 0)) (s (2, 1)) (s (2, 2))) := by
  unfold superStateSum
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [edgeWeight_eq_prod_filter (rank_injective 3 3) _ triangle.pair_pair triangle.pair_ne p Ω
    hΩ0, filter_lt_triangle, filter_crossing_triangle, Fin.prod_univ_three]
  have h0 : triangle.pair (Sum.inl (0, 0)) = Sum.inr 0 := by decide
  have h1 : triangle.pair (Sum.inl (0, 1)) = Sum.inl (1, 2) := by decide
  have h2 : triangle.pair (Sum.inl (0, 2)) = Sum.inl (2, 1) := by decide
  have h3 : triangle.pair (Sum.inl (1, 0)) = Sum.inr 1 := by decide
  have h4 : triangle.pair (Sum.inl (1, 1)) = Sum.inl (2, 2) := by decide
  have h5 : triangle.pair (Sum.inl (2, 0)) = Sum.inr 2 := by decide
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    h0, h1, h2, h3, h4, h5]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- The sign of the crossings of the triangle, for the degrees that the edges allow. -/
theorem ksgn_triangle (x y e : ZMod 2) :
    ksgn R (x + y) x * ksgn R (x + y) y * ksgn R (x + e) (y + e) * ksgn R (x + e) x *
      ksgn R (x + e) e * ksgn R (y + e) x * ksgn R (y + e) e * ksgn R (y + e) y *
      ksgn R x y * ksgn R e y = ksgn R x y * ksgn R e e := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h e with rfl | rfl <;>
    simp [ksgn, h11]

/-- The state sum of the triangle, for coefficients that respect the degrees: the sign of a
labelling is given by the degrees of two legs and of one edge. -/
theorem superStateSum_triangle (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)
    (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0) (a : Fin 3 → ι) :
    superStateSum p Ω F triangle a =
      ksgn R (p (a 1)) (p (a 2)) * ∑ s : Fin 3 × Fin 3 → ι,
        ksgn R (p (s (1, 1))) (p (s (1, 1))) *
          (Ω (s (0, 0)) (a 0) * Ω (s (0, 1)) (s (1, 2)) * Ω (s (0, 2)) (s (2, 1)) *
            Ω (s (1, 0)) (a 1) * Ω (s (1, 1)) (s (2, 2)) * Ω (s (2, 0)) (a 2)) *
          (F (s (0, 0)) (s (0, 1)) (s (0, 2)) * F (s (1, 0)) (s (1, 1)) (s (1, 2)) *
            F (s (2, 0)) (s (2, 1)) (s (2, 2))) := by
  rw [superStateSum_triangle_crossings p Ω F hΩ0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : p (s (0, 0)) = p (a 0)
  swap
  · rw [hΩ0 _ _ h1]
    ring
  by_cases h2 : p (s (0, 1)) = p (s (1, 2))
  swap
  · rw [hΩ0 _ _ h2]
    ring
  by_cases h3 : p (s (0, 2)) = p (s (2, 1))
  swap
  · rw [hΩ0 _ _ h3]
    ring
  by_cases h4 : p (s (1, 0)) = p (a 1)
  swap
  · rw [hΩ0 _ _ h4]
    ring
  by_cases h5 : p (s (1, 1)) = p (s (2, 2))
  swap
  · rw [hΩ0 _ _ h5]
    ring
  by_cases h6 : p (s (2, 0)) = p (a 2)
  swap
  · rw [hΩ0 _ _ h6]
    ring
  by_cases v0 : p (s (0, 0)) + p (s (0, 1)) + p (s (0, 2)) = 0
  swap
  · rw [hF0 _ _ _ v0]
    ring
  by_cases v1 : p (s (1, 0)) + p (s (1, 1)) + p (s (1, 2)) = 0
  swap
  · rw [hF0 _ _ _ v1]
    ring
  by_cases v2 : p (s (2, 0)) + p (s (2, 1)) + p (s (2, 2)) = 0
  swap
  · rw [hF0 _ _ _ v2]
    ring
  have key : ∀ x y z : ZMod 2, x + y + z = 0 → z = x + y := by decide
  have key' : ∀ x y z : ZMod 2, x + y + z = 0 → y = x + z := by decide
  have e12 : p (s (1, 2)) = p (a 1) + p (s (1, 1)) := by
    rw [← h4]
    exact key _ _ _ v1
  have e01 : p (s (0, 1)) = p (a 1) + p (s (1, 1)) := h2.trans e12
  have e21 : p (s (2, 1)) = p (a 2) + p (s (1, 1)) := by
    rw [← h6, h5]
    exact key' _ _ _ v2
  have e02 : p (s (0, 2)) = p (a 2) + p (s (1, 1)) := h3.trans e21
  have e00 : p (s (0, 0)) = p (a 1) + p (a 2) := by
    have h7 : ∀ x y e z : ZMod 2, z + (x + e) + (y + e) = 0 → z = x + y := by decide
    refine h7 _ _ (p (s (1, 1))) _ ?_
    rw [← e01, ← e02]
    exact v0
  rw [e00, e01, e02, h4, h6, ksgn_triangle]
  ring

set_option maxRecDepth 100000 in
/-- The first ends of the edges of the tripod. -/
theorem filter_lt_tripod :
    (Finset.univ.filter fun x : HalfEdge (Fin 1) (Fin 3) => rank x < rank (tripod.pair x)) =
    {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2)} := by
  decide

set_option maxRecDepth 100000 in
/-- The crossing pairs of edges of the tripod. -/
theorem filter_crossing_tripod :
    ((Finset.univ ×ˢ Finset.univ).filter
      fun z : HalfEdge (Fin 1) (Fin 3) × HalfEdge (Fin 1) (Fin 3) =>
        Crossing rank tripod.pair z.1 z.2) =
    {(Sum.inl (0, 0), Sum.inl (0, 1)), (Sum.inl (0, 0), Sum.inl (0, 2)),
      (Sum.inl (0, 1), Sum.inl (0, 2))} := by
  decide

/-- The state sum of the tripod, for coefficients that respect the degrees: the three indices of
the tensor are raised, and the sign is that of reversing the order of the three legs. -/
theorem superStateSum_tripod (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (a : Fin 3 → ι) :
    superStateSum p Ω F tripod a =
      ksgn R (p (a 0)) (p (a 1)) * ksgn R (p (a 0)) (p (a 2)) * ksgn R (p (a 1)) (p (a 2)) *
        ∑ i, ∑ j, ∑ k, Ω i (a 0) * Ω j (a 1) * Ω k (a 2) * F i j k := by
  rw [← LieSuperalgebraB.sum_fin_three fun i j k => Ω i (a 0) * Ω j (a 1) * Ω k (a 2) * F i j k,
    Finset.mul_sum, superStateSum, ← Equiv.sum_comp (Equiv.arrowCongr
      (Equiv.uniqueProd (Fin 3) (Fin 1)).symm (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [edgeWeight_eq_prod_filter (rank_injective 1 3) _ tripod.pair_pair tripod.pair_ne p Ω hΩ0,
    filter_lt_tripod, filter_crossing_tripod, Fin.prod_univ_one]
  have h0 : tripod.pair (Sum.inl (0, 0)) = Sum.inr 0 := by decide
  have h1 : tripod.pair (Sum.inl (0, 1)) = Sum.inr 1 := by decide
  have h2 : tripod.pair (Sum.inl (0, 2)) = Sum.inr 2 := by decide
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    h0, h1, h2]
  have hs : ∀ (u : Fin 1) (k : Fin 3),
      (Equiv.arrowCongr (Equiv.uniqueProd (Fin 3) (Fin 1)).symm (Equiv.refl ι)) s (u, k) = s k :=
    fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, hs]
  by_cases h3 : p (s 0) = p (a 0)
  swap
  · rw [hΩ0 _ _ h3]
    ring
  by_cases h4 : p (s 1) = p (a 1)
  swap
  · rw [hΩ0 _ _ h4]
    ring
  by_cases h5 : p (s 2) = p (a 2)
  swap
  · rw [hΩ0 _ _ h5]
    ring
  rw [h3, h4, h5]
  ring

end Triangle

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

section Contract

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}

omit [Fintype ι] [DecidableEq ι] in
/-- The Koszul sign of a degree with itself is the sign of the parity operator. -/
theorem neg_one_pow_val (e : ZMod 2) : (-1 : R) ^ e.val = ksgn R e e := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases h e with rfl | rfl <;> simp [ksgn, v0, v1]

omit [Fintype ι] [DecidableEq ι] in
/-- The Koszul sign of a sum of two degrees with itself. -/
theorem ksgn_add_self (x e : ZMod 2) : ksgn R (x + e) (x + e) = ksgn R x x * ksgn R e e := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h e with rfl | rfl <;> simp [ksgn, h11]

/-- The supertrace of an endomorphism of a Lie superalgebra, in a homogeneous basis: the sum of
its diagonal coefficients, with the sign `-1` at the odd basis vectors. -/
theorem supertrace_eq_sum_repr (b : g.HomogeneousBasis ι) (A : Module.End R L) :
    g.supertrace A =
      ∑ c, ksgn R (b.degree c) (b.degree c) * b.basis.repr (A (b.basis c)) c := by
  rw [supertrace, LieSuper.supertrace_eq_matrix_supertrace g.part g.isCompl b.basis b.degree
    b.mem_part, Matrix.supertrace_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.toMatrix_apply, neg_one_pow_val]

omit [Fintype ι] [DecidableEq ι] in
/-- In a Lie superalgebra, `ad [x, y]` is the graded commutator of `ad x` and `ad y` for
homogeneous `x` and `y` of degrees `i` and `j`: `ad x ∘ ad y - (-1)^(i j) ad y ∘ ad x`. -/
theorem bracket_bracket_eq_comp_sub {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    g.bracket (g.bracket x y) =
      g.bracket x ∘ₗ g.bracket y - ksgn R i j • (g.bracket y ∘ₗ g.bracket x) := by
  refine LieSuper.linearMap_ext_of_parts g.part g.isCompl fun k z hz => ?_
  have hj := g.jacobi i j k x y z hx hy hz
  have hs1 := g.bracket_skew k (i + j) z (g.bracket x y) hz (g.bracket_mem i j x y hx hy)
  have hs2 := g.bracket_skew k i z x hz hx
  rw [neg_one_pow_val_mul] at hs1 hs2
  rw [neg_one_pow_val_mul, neg_one_pow_val_mul, neg_one_pow_val_mul, hs1, hs2] at hj
  simp only [map_neg, map_smul, smul_neg, smul_smul] at hj
  have h24 : ksgn R j k * ksgn R k (i + j) = ksgn R k i := by
    rw [ksgn_add_right, ksgn_comm j k]
    linear_combination ksgn R k i * ksgn_mul_self (R := R) k j
  rw [h24] at hj
  have h11 := ksgn_mul_self (R := R) k i
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  calc g.bracket (g.bracket x y) z = (ksgn R k i * ksgn R k i) • g.bracket (g.bracket x y) z := by
        rw [h11, one_smul]
    _ = (ksgn R k i * ksgn R k i) • g.bracket x (g.bracket y z) -
          (ksgn R i j * (ksgn R k i * ksgn R k i)) • g.bracket y (g.bracket x z) := by
        linear_combination (norm := module) (-ksgn R k i) • hj
    _ = g.bracket x (g.bracket y z) - ksgn R i j • g.bracket y (g.bracket x z) := by
        rw [h11, one_smul, mul_one]

omit [DecidableEq ι] in
/-- The form with a vector of a homogeneous basis on the right, in the other order. -/
theorem form_basis_right (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (X : L)
    (a : ι) :
    B X (b.basis a) = ksgn R (b.degree a) (b.degree a) * B (b.basis a) X := by
  conv_lhs => rw [← b.basis.sum_repr X]
  conv_rhs => rw [← b.basis.sum_repr X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : b.degree i = b.degree a
  · rw [form_basis_symm h b.mem_part a i, hi]
    ring
  · rw [form_basis_eq_zero h b.mem_part hi, form_basis_eq_zero h b.mem_part (Ne.symm hi)]
    ring

/-- Raising the first index of the structure constants. -/
theorem sum_casimirMatrix_mul_structure (w : Module.Basis ι R L) (a : ι)
    (Y Z : L) :
    ∑ x, casimirMatrix B w x a * -B (g.bracket (w x) Y) Z =
      -B (g.bracket (dualVec B w a) Y) Z := by
  simp only [dualVec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_neg, Finset.sum_neg_distrib]

/-- Contraction along an edge whose second end carries a homogeneous vector on the left of the
form: the vector goes to the first end, with the sign of its degree. -/
theorem sum_casimirMatrix_mul_form_of_mem (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {d : ZMod 2} {u : L}
    (hu : u ∈ g.part d) (φ : L →ₗ[R] R) :
    ∑ y, ∑ z, casimirMatrix B b.basis y z * φ (b.basis y) * B u (b.basis z) =
      ksgn R d d * φ u := by
  have h1 : ∀ z, B u (b.basis z) = ksgn R d d * B (b.basis z) u := by
    intro z
    by_cases hz : b.degree z = d
    · rw [h.supersymmetric _ _ _ _ hu (b.mem_part z), neg_one_pow_val_mul, hz]
    · rw [h.even.apply_eq_zero (Ne.symm hz) hu (b.mem_part z),
        h.even.apply_eq_zero hz (b.mem_part z) hu, mul_zero]
  have h2 : ∀ z, φ (dualVec B b.basis z) =
      ∑ y, casimirMatrix B b.basis y z * φ (b.basis y) := by
    intro z
    simp only [dualVec, map_sum, map_smul, smul_eq_mul]
  calc ∑ y, ∑ z, casimirMatrix B b.basis y z * φ (b.basis y) * B u (b.basis z)
      = ∑ z, φ (dualVec B b.basis z) * B u (b.basis z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h2, Finset.sum_mul]
    _ = ksgn R d d * φ (∑ z, B (b.basis z) u • dualVec B b.basis z) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h1, map_smul, smul_eq_mul]
        ring
    _ = ksgn R d d * φ u := by rw [sum_form_smul_dualVec hG]

/-- Contraction along an edge whose first end carries a vector on the left of the form: the
vector goes to the second end. -/
theorem sum_casimirMatrix_form_mul (w : Module.Basis ι R L)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (Y : L) (ψ : L →ₗ[R] R) :
    ∑ y, ∑ z, casimirMatrix B w y z * B Y (w y) * ψ (w z) = ψ Y := by
  have h2 : ∀ z, B Y (dualVec B w z) = ∑ y, casimirMatrix B w y z * B Y (w y) := by
    intro z
    simp only [dualVec, map_sum, map_smul, smul_eq_mul]
  calc ∑ y, ∑ z, casimirMatrix B w y z * B Y (w y) * ψ (w z)
      = ∑ z, B Y (dualVec B w z) * ψ (w z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h2, Finset.sum_mul]
    _ = ψ (∑ z, B Y (dualVec B w z) • w z) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
    _ = ψ Y := by rw [sum_form_dualVec_smul hG]

/-- Contraction of a vector on the left of the form with the Casimir coefficients: its
coordinate, with the sign of the degree of the index. -/
theorem sum_casimirMatrix_mul_form_right (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) (Z : L) (c : ι) :
    ∑ z, casimirMatrix B b.basis c z * B Z (b.basis z) =
      ksgn R (b.degree c) (b.degree c) * b.basis.repr Z c := by
  rw [← sum_casimirMatrix_mul_form hG Z c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [form_basis_right h b Z z]
  by_cases hz : b.degree c = b.degree z
  · rw [hz]
    ring
  · rw [casimirMatrix_eq_zero h b.mem_part hG hz]
    ring

omit [DecidableEq ι] in
/-- A sum over the labellings of the nine half-edges at three vertices is a sum over nine
indices, taken in the order in which the edges of the triangle are contracted. -/
theorem sum_fin_three_prod {M : Type*} [AddCommMonoid M] (f : (Fin 3 × Fin 3 → ι) → M) :
    ∑ s, f s = ∑ y₁, ∑ z₂, ∑ z₀, ∑ y₂, ∑ y₀, ∑ z₁, ∑ x₀, ∑ x₁, ∑ x₂,
      f (fun v => ![![x₀, y₀, z₀], ![x₁, y₁, z₁], ![x₂, y₂, z₂]] v.1 v.2) := by
  let e : (Fin 3 × Fin 3 → ι) ≃ ι × ι × ι × ι × ι × ι × ι × ι × ι :=
    { toFun := fun s => (s (1, 1), s (2, 2), s (0, 2), s (2, 1), s (0, 1), s (1, 2), s (0, 0),
        s (1, 0), s (2, 0))
      invFun := fun t v => ![![t.2.2.2.2.2.2.1, t.2.2.2.2.1, t.2.2.1],
        ![t.2.2.2.2.2.2.2.1, t.1, t.2.2.2.2.2.1], ![t.2.2.2.2.2.2.2.2, t.2.2.2.1, t.2.1]] v.1 v.2
      left_inv := fun s => by
        funext v
        obtain ⟨v, i⟩ := v
        fin_cases v <;> fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

omit [DecidableEq ι] in
/-- A product of three sums is a sum over three indices. -/
theorem mul_sum_mul_sum_mul_sum (c : R) (u₀ u₁ u₂ : ι → R) :
    c * (∑ x, u₀ x) * (∑ x, u₁ x) * (∑ x, u₂ x) =
      ∑ x₀, ∑ x₁, ∑ x₂, c * u₀ x₀ * u₁ x₁ * u₂ x₂ := by
  rw [Finset.mul_sum _ u₀ c, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.mul_sum _ u₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]

/-- **The tensor of the triangle.** For a metrized Lie superalgebra, the coefficient of the
tensor of the triangle at three vectors of a homogeneous basis is, up to a sign given by their
degrees, the supertrace of the product of the maps `ad` of the three dual vectors. -/
theorem tensorCoeff_triangle (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) (a : Fin 3 → ι) :
    g.tensorCoeff B b triangle a =
      -(ksgn R (b.degree (a 1)) (b.degree (a 2)) * ksgn R (b.degree (a 1)) (b.degree (a 1))) *
        g.supertrace (g.bracket (dualVec B b.basis (a 2)) ∘ₗ
          g.bracket (dualVec B b.basis (a 0)) ∘ₗ g.bracket (dualVec B b.basis (a 1))) := by
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → casimirMatrix B b.basis i j = 0 :=
    fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij
  have hF0 : ∀ i j k, b.degree i + b.degree j + b.degree k ≠ 0 →
      -B (g.bracket (b.basis i) (b.basis j)) (b.basis k) = 0 :=
    fun _ _ _ hijk => structure_eq_zero h b.mem_part hijk
  rw [tensorCoeff, superStateSum_triangle _ _ _ hΩ0 hF0 a, supertrace_eq_sum_repr b,
    sum_fin_three_prod]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hterm : ∀ y₁ : ι, ∑ z₂, ∑ z₀, ∑ y₂, ∑ y₀, ∑ z₁, ∑ x₀, ∑ x₁, ∑ x₂,
      ksgn R (b.degree y₁) (b.degree y₁) *
        (casimirMatrix B b.basis x₀ (a 0) * casimirMatrix B b.basis y₀ z₁ *
          casimirMatrix B b.basis z₀ y₂ * casimirMatrix B b.basis x₁ (a 1) *
          casimirMatrix B b.basis y₁ z₂ * casimirMatrix B b.basis x₂ (a 2)) *
        (-B (g.bracket (b.basis x₀) (b.basis y₀)) (b.basis z₀) *
          -B (g.bracket (b.basis x₁) (b.basis y₁)) (b.basis z₁) *
          -B (g.bracket (b.basis x₂) (b.basis y₂)) (b.basis z₂)) =
      -ksgn R (b.degree (a 1)) (b.degree (a 1)) * (ksgn R (b.degree y₁) (b.degree y₁) *
        b.basis.repr ((g.bracket (dualVec B b.basis (a 2)) ∘ₗ
          g.bracket (dualVec B b.basis (a 0)) ∘ₗ g.bracket (dualVec B b.basis (a 1)))
            (b.basis y₁)) y₁) := by
    intro y₁
    have hu : g.bracket (dualVec B b.basis (a 1)) (b.basis y₁) ∈
        g.part (b.degree (a 1) + b.degree y₁) :=
      g.bracket_mem _ _ _ _ (dualVec_mem_part h b hG (a 1)) (b.mem_part y₁)
    have hX : ∀ z₂ z₀ y₂ y₀ z₁ : ι, ∑ x₀, ∑ x₁, ∑ x₂,
        ksgn R (b.degree y₁) (b.degree y₁) *
          (casimirMatrix B b.basis x₀ (a 0) * casimirMatrix B b.basis y₀ z₁ *
            casimirMatrix B b.basis z₀ y₂ * casimirMatrix B b.basis x₁ (a 1) *
            casimirMatrix B b.basis y₁ z₂ * casimirMatrix B b.basis x₂ (a 2)) *
          (-B (g.bracket (b.basis x₀) (b.basis y₀)) (b.basis z₀) *
            -B (g.bracket (b.basis x₁) (b.basis y₁)) (b.basis z₁) *
            -B (g.bracket (b.basis x₂) (b.basis y₂)) (b.basis z₂)) =
        ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₀ z₁ *
          casimirMatrix B b.basis z₀ y₂ * casimirMatrix B b.basis y₁ z₂ *
          -B (g.bracket (dualVec B b.basis (a 0)) (b.basis y₀)) (b.basis z₀) *
          -B (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)) (b.basis z₁) *
          -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂) := by
      intro z₂ z₀ y₂ y₀ z₁
      rw [← sum_casimirMatrix_mul_structure b.basis (a 0) (b.basis y₀) (b.basis z₀),
        ← sum_casimirMatrix_mul_structure b.basis (a 1) (b.basis y₁) (b.basis z₁),
        ← sum_casimirMatrix_mul_structure b.basis (a 2) (b.basis y₂) (b.basis z₂),
        mul_sum_mul_sum_mul_sum]
      exact Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ =>
        Finset.sum_congr rfl fun x₂ _ => by ring
    have hAB : ∀ z₂ z₀ y₂ : ι, ∑ y₀, ∑ z₁,
        ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₀ z₁ *
          casimirMatrix B b.basis z₀ y₂ * casimirMatrix B b.basis y₁ z₂ *
          -B (g.bracket (dualVec B b.basis (a 0)) (b.basis y₀)) (b.basis z₀) *
          -B (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)) (b.basis z₁) *
          -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂) =
        ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₁ z₂ *
          ksgn R (b.degree (a 1) + b.degree y₁) (b.degree (a 1) + b.degree y₁) *
          (casimirMatrix B b.basis z₀ y₂ *
            B (g.bracket (dualVec B b.basis (a 0))
              (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁))) (b.basis z₀) *
            -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂)) := by
      intro z₂ z₀ y₂
      have h1 := sum_casimirMatrix_mul_form_of_mem h b hG hu
        ((LinearMap.flip B (b.basis z₀)) ∘ₗ g.bracket (dualVec B b.basis (a 0)))
      simp only [LinearMap.comp_apply, LinearMap.flip_apply] at h1
      have h2 : ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₁ z₂ *
          ksgn R (b.degree (a 1) + b.degree y₁) (b.degree (a 1) + b.degree y₁) *
          (casimirMatrix B b.basis z₀ y₂ *
            B (g.bracket (dualVec B b.basis (a 0))
              (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁))) (b.basis z₀) *
            -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂)) =
          (ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₁ z₂ *
            casimirMatrix B b.basis z₀ y₂ *
            -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂)) *
          (ksgn R (b.degree (a 1) + b.degree y₁) (b.degree (a 1) + b.degree y₁) *
            B (g.bracket (dualVec B b.basis (a 0))
              (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁))) (b.basis z₀)) := by
        ring
      rw [h2, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z₁ _ => by ring
    have hAC : ∀ z₂ : ι, ∑ z₀, ∑ y₂,
        ksgn R (b.degree y₁) (b.degree y₁) * casimirMatrix B b.basis y₁ z₂ *
          ksgn R (b.degree (a 1) + b.degree y₁) (b.degree (a 1) + b.degree y₁) *
          (casimirMatrix B b.basis z₀ y₂ *
            B (g.bracket (dualVec B b.basis (a 0))
              (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁))) (b.basis z₀) *
            -B (g.bracket (dualVec B b.basis (a 2)) (b.basis y₂)) (b.basis z₂)) =
        -(ksgn R (b.degree y₁) (b.degree y₁) *
          ksgn R (b.degree (a 1) + b.degree y₁) (b.degree (a 1) + b.degree y₁)) *
          (casimirMatrix B b.basis y₁ z₂ *
            B (g.bracket (dualVec B b.basis (a 2)) (g.bracket (dualVec B b.basis (a 0))
              (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)))) (b.basis z₂)) := by
      intro z₂
      have h1 := sum_casimirMatrix_form_mul b.basis hG
        (g.bracket (dualVec B b.basis (a 0)) (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)))
        (-((LinearMap.flip B (b.basis z₂)) ∘ₗ g.bracket (dualVec B b.basis (a 2))))
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.flip_apply] at h1
      simp only [← Finset.mul_sum]
      rw [h1]
      ring
    have hD := sum_casimirMatrix_mul_form_right h b hG
      (g.bracket (dualVec B b.basis (a 2)) (g.bracket (dualVec B b.basis (a 0))
        (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)))) y₁
    simp only [hX, hAB, hAC]
    rw [← Finset.mul_sum, hD, ksgn_add_self, LinearMap.comp_apply, LinearMap.comp_apply]
    linear_combination (-ksgn R (b.degree (a 1)) (b.degree (a 1)) *
      ksgn R (b.degree y₁) (b.degree y₁) * b.basis.repr (g.bracket (dualVec B b.basis (a 2))
        (g.bracket (dualVec B b.basis (a 0))
          (g.bracket (dualVec B b.basis (a 1)) (b.basis y₁)))) y₁) *
      ksgn_mul_self (R := R) (b.degree y₁) (b.degree y₁)
  rw [Finset.sum_congr rfl fun y₁ _ => hterm y₁, ← Finset.mul_sum]
  ring

/-- **The tensor of the tripod.** For a metrized Lie superalgebra, the coefficient of the tensor
of the tripod at three vectors of a homogeneous basis is minus the form on the bracket of the
first two dual vectors and the third, with the sign of reversing the order of the three
vectors. -/
theorem tensorCoeff_tripod (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) (a : Fin 3 → ι) :
    g.tensorCoeff B b tripod a =
      ksgn R (b.degree (a 0)) (b.degree (a 1)) * ksgn R (b.degree (a 0)) (b.degree (a 2)) *
        ksgn R (b.degree (a 1)) (b.degree (a 2)) *
        -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1)))
          (dualVec B b.basis (a 2)) := by
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → casimirMatrix B b.basis i j = 0 :=
    fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij
  have h3 : ∀ X : L, B X (dualVec B b.basis (a 2)) =
      ∑ k, casimirMatrix B b.basis k (a 2) * B X (b.basis k) := by
    intro X
    simp only [dualVec, map_sum, map_smul, smul_eq_mul]
  rw [tensorCoeff, superStateSum_tripod _ _ _ hΩ0 a, form_bracket_dualVec_left,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype ι] [DecidableEq ι] in
/-- The signs of the tensors of the triangle and of the tripod at three degrees that add up to
zero. -/
theorem ksgn_triangle_tripod (x y : ZMod 2) :
    ksgn R (x + y) y * ksgn R (x + y) (x + y) * (ksgn R x y * ksgn R x x) = 1 ∧
      ksgn R x y * ksgn R x x * ksgn R y y =
        ksgn R (x + y) x * ksgn R (x + y) y * ksgn R x y ∧
      ksgn R y (x + y + x) = ksgn R y y := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [ksgn, h11]

/-- **The triangle and the Killing form.** For a metrized Lie superalgebra whose Killing form,
the supertrace of `ad x ∘ ad y`, is `c` times the form, twice the tensor of the triangle is `c`
times the tensor of the tripod, if the tensor of the triangle is antisymmetric in the graded
sense in its first two indices. -/
theorem two_mul_tensorCoeff_triangle (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix b.basis B).det) {c : R}
    (hc : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (hanti : ∀ a : Fin 3 → ι, g.tensorCoeff B b triangle (a ∘ Equiv.swap 0 1) =
      -(ksgn R (b.degree (a 0)) (b.degree (a 1)) * g.tensorCoeff B b triangle a))
    (a : Fin 3 → ι) :
    2 * g.tensorCoeff B b triangle a = c * g.tensorCoeff B b tripod a := by
  by_cases ha : ∑ l, b.degree (a l) = 0
  swap
  · rw [tensorCoeff_eq_zero_of_odd h b hG triangle a ha,
      tensorCoeff_eq_zero_of_odd h b hG tripod a ha, mul_zero, mul_zero]
  have ha' : b.degree (a 0) = b.degree (a 1) + b.degree (a 2) := by
    rw [Fin.sum_univ_three] at ha
    have key : ∀ x y z : ZMod 2, x + y + z = 0 → x = y + z := by decide
    exact key _ _ _ ha
  have hβ := fun i => dualVec_mem_part h b hG (a i)
  have e1 := tensorCoeff_triangle h b hG a
  have e2 := tensorCoeff_triangle h b hG (a ∘ Equiv.swap 0 1)
  have s0 : (a ∘ Equiv.swap (0 : Fin 3) 1) 0 = a 1 := by simp
  have s1 : (a ∘ Equiv.swap (0 : Fin 3) 1) 1 = a 0 := by simp
  have s2 : (a ∘ Equiv.swap (0 : Fin 3) 1) 2 = a 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  rw [s0, s1, s2] at e2
  have e3 := hanti a
  rw [e2] at e3
  have hJ := bracket_bracket_eq_comp_sub (R := R) (hβ 0) (hβ 1)
  have hK := hc (dualVec B b.basis (a 2))
    (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1)))
  rw [hJ, LinearMap.comp_sub, LinearMap.comp_smul, map_sub, map_smul, smul_eq_mul,
    h.supersymmetric _ _ _ _ (hβ 2) (g.bracket_mem _ _ _ _ (hβ 0) (hβ 1)),
    neg_one_pow_val_mul] at hK
  have e4 := tensorCoeff_tripod h b hG a
  rw [ha'] at e3 e4 hK
  obtain ⟨hqr, hS3, hk22⟩ := ksgn_triangle_tripod (R := R) (b.degree (a 1)) (b.degree (a 2))
  rw [hk22] at hK
  have hqq := ksgn_mul_self (R := R) (b.degree (a 1) + b.degree (a 2)) (b.degree (a 2))
  have hqq' := ksgn_mul_self (R := R) (b.degree (a 1) + b.degree (a 2))
    (b.degree (a 1) + b.degree (a 2))
  have hpp := ksgn_mul_self (R := R) (b.degree (a 1) + b.degree (a 2)) (b.degree (a 1))
  set T := g.tensorCoeff B b triangle a
  set Tp := g.tensorCoeff B b tripod a
  set st := g.supertrace (g.bracket (dualVec B b.basis (a 2)) ∘ₗ
    g.bracket (dualVec B b.basis (a 0)) ∘ₗ g.bracket (dualVec B b.basis (a 1)))
  set st' := g.supertrace (g.bracket (dualVec B b.basis (a 2)) ∘ₗ
    g.bracket (dualVec B b.basis (a 1)) ∘ₗ g.bracket (dualVec B b.basis (a 0)))
  set Bv := B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1)))
    (dualVec B b.basis (a 2))
  set p := ksgn R (b.degree (a 1) + b.degree (a 2)) (b.degree (a 1))
  set q₁ := ksgn R (b.degree (a 1) + b.degree (a 2)) (b.degree (a 2))
  set q₂ := ksgn R (b.degree (a 1) + b.degree (a 2)) (b.degree (a 1) + b.degree (a 2))
  set r₁ := ksgn R (b.degree (a 1)) (b.degree (a 2))
  set r₂ := ksgn R (b.degree (a 1)) (b.degree (a 1))
  set k₂ := ksgn R (b.degree (a 2)) (b.degree (a 2))
  have h1 : st' = -(p * st) := by
    linear_combination (-(q₁ * q₂)) * e3 + (q₁ * q₂ * p) * e1 - (st' * q₂ * q₂) * hqq -
      st' * hqq' - (p * st) * hqr
  have h2 : 2 * st = c * (k₂ * Bv) := by
    linear_combination hK + p * h1 - st * hpp
  linear_combination 2 * e1 - c * e4 - (r₁ * r₂) * h2 - (c * Bv) * hS3

end Contract

end LieSuperalgebraB
