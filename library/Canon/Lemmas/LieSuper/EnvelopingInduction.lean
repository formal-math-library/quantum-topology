/-
Induction principles for the universal enveloping superalgebra, and the grading by the number of
factors when the bracket is zero.
-/
import Canon.Lemmas.LieSuper.Enveloping
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Prod

/-!
# Induction on the universal enveloping superalgebra

Every element of the universal enveloping superalgebra `U(g)` is a linear combination of products
of images of elements of `g`.

* `LieSuper.UniversalEnveloping.mkAlgHom_surjective`: the tensor algebra maps onto `U(g)`.
* `LieSuper.UniversalEnveloping.induction_left`: a property that holds for `1`, is preserved by
  sums and scalar multiples, and passes from `u` to `x * u` for every `x ∈ g`, holds on `U(g)`.
* `LieSuper.UniversalEnveloping.part_induction_left`: the same induction on the homogeneous
  elements, with left multiplication by homogeneous elements of `g`.

## Zero bracket

When the bracket of `g` is zero, `U(g)` is graded by the number of factors of a product of
elements of `g`.

* `LieSuper.UniversalEnveloping.linearPart g hg`: the projection of `U(g)` onto `g`, the
  component of degree one.  It is read off from the algebra map `shiftHom g hg` of `U(g)` to the
  operators on `R × L` that sends `x ∈ g` to the operator `shift x : (r, v) ↦ (0, r • x)`.
* `LieSuper.UniversalEnveloping.degreeSeries g hg`: the algebra map `U(g) → U(g)[X]` that sends
  `x ∈ g` to `x X`, so that it multiplies the component of degree `n` by `X ^ n`.
* `LieSuper.UniversalEnveloping.byDegree g hg f`: the linear map that applies `f n` to the
  component of degree `n`.
* `linearPart_ι`, `degreeSeries_ι`, `byDegree_ι` and their companions: the values on `1`, on `g`,
  on products of two elements and on powers.
-/

namespace LieSuper

namespace UniversalEnveloping

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

variable (g) in
/-- The quotient map from the tensor algebra onto the universal enveloping superalgebra is
surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom g) :=
  RingQuot.mkAlgHom_surjective R (UniversalEnveloping.Rel g)

/-- Induction on the universal enveloping superalgebra: a property that holds for the unit, is
preserved by sums and by scalar multiples, and passes from `u` to `x * u` for every `x ∈ g`,
holds for every element. -/
theorem induction_left {P : UniversalEnveloping g → Prop} (one : P 1)
    (add : ∀ u v, P u → P v → P (u + v)) (smul : ∀ (r : R) u, P u → P (r • u))
    (ι_mul : ∀ (x : L) u, P u → P (ι g x * u)) (u : UniversalEnveloping g) : P u := by
  have key : ∀ t : TensorAlgebra R L, ∀ v, P v → P (mkAlgHom g t * v) := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      intro v hv
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact smul r v hv
    | ι x =>
      intro v hv
      exact ι_mul x v hv
    | mul a b ha hb =>
      intro v hv
      rw [map_mul, mul_assoc]
      exact ha _ (hb v hv)
    | add a b ha hb =>
      intro v hv
      rw [map_add, add_mul]
      exact add _ _ (ha v hv) (hb v hv)
  obtain ⟨t, rfl⟩ := mkAlgHom_surjective g u
  have h := key t 1 one
  rwa [mul_one] at h

/-- Induction on the universal enveloping superalgebra along homogeneous elements: a property
that holds for the unit, is preserved by sums and by scalar multiples, and passes from `u` to
`x * u` for every homogeneous `x ∈ g`, holds for every element. -/
theorem induction_left_of_mem_part {P : UniversalEnveloping g → Prop} (one : P 1)
    (add : ∀ u v, P u → P v → P (u + v)) (smul : ∀ (r : R) u, P u → P (r • u))
    (ι_mul : ∀ (j : ZMod 2) (x : L), x ∈ g.part j → ∀ u, P u → P (ι g x * u))
    (u : UniversalEnveloping g) : P u := by
  refine induction_left one add smul (fun x u hu => ?_) u
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
  rw [map_add, add_mul]
  exact add _ _ (ι_mul 0 a ha u hu) (ι_mul 1 b hb u hu)

/-- Induction on the homogeneous elements of `U(g)`: a property of an element together with a
degree that holds for the unit in degree `0`, is preserved by sums and scalar multiples in each
degree and by left multiplication by homogeneous elements of `g`, holds for every element of
`part g i` in degree `i`. -/
theorem part_induction_left {P : ZMod 2 → UniversalEnveloping g → Prop} (one : P 0 1)
    (zero : ∀ i, P i 0) (add : ∀ i a b, P i a → P i b → P i (a + b))
    (smul : ∀ i (r : R) a, P i a → P i (r • a))
    (ι_mul : ∀ (i j : ZMod 2) (x : L) (u : UniversalEnveloping g), x ∈ g.part j → u ∈ part g i →
      P i u → P (j + i) (ι g x * u))
    {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i) : P i u := by
  have key : ∀ (l : List (ZMod 2 × L)), (∀ p ∈ l, p.2 ∈ g.part p.1) →
      (l.map fun p => ι g p.2).prod ∈ part g (l.map fun p => p.1).sum ∧
        P (l.map fun p => p.1).sum (l.map fun p => ι g p.2).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨Submodule.subset_span one_mem_partGen, one⟩
    | cons p l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hp : p.2 ∈ g.part p.1 := hl p List.mem_cons_self
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
      exact ⟨part_mul_le _ _ (Submodule.mul_mem_mul (ι_mem_part hp) h1),
        ι_mul _ _ _ _ hp h1 h2⟩
  refine Submodule.span_induction (p := fun u _ => P i u) ?_ (zero i) (fun a b _ _ => add i a b)
    (fun r a _ => smul i r a) hu
  rintro _ ⟨l, hl, rfl, rfl⟩
  exact (key l hl).2

section ZeroBracket

/-- The operator `(r, v) ↦ (0, r • x)` on `R × L`, as a linear function of `x`.  Any two of these
operators compose to zero. -/
def shift : L →ₗ[R] Module.End R (R × L) where
  toFun x := LinearMap.inr R R L ∘ₗ LinearMap.toSpanSingleton R L x ∘ₗ LinearMap.fst R R L
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- The operator `shift x` sends `(r, v)` to `(0, r • x)`. -/
theorem shift_apply (x : L) (p : R × L) : shift x p = ((0 : R), p.1 • x) := by
  simp [shift]

/-- The operators `shift x` compose to zero. -/
theorem shift_mul_shift (x y : L) : shift (R := R) x * shift y = 0 := by
  ext <;> simp [shift]

variable (g) (hg : g.bracket = 0)

/-- For a Lie superalgebra `g` with zero bracket, the algebra map from `U(g)` to the operators on
`R × L` that sends `x ∈ g` to the operator `(r, v) ↦ (0, r • x)`. -/
noncomputable def shiftHom : UniversalEnveloping g →ₐ[R] Module.End R (R × L) :=
  lift (g := g) shift fun _ _ x y _ _ => by
    rw [shift_mul_shift, shift_mul_shift, smul_zero, zero_add, hg, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- For a Lie superalgebra `g` with zero bracket, the projection of `U(g)` onto `g`: the
component of degree one of an element.  The operator on `R × L` attached to `u ∈ U(g)` sends
`(1, 0)` to `(u₀, u₁)`, the components of `u` of degrees zero and one. -/
noncomputable def linearPart : UniversalEnveloping g →ₗ[R] L :=
  LinearMap.snd R R L ∘ₗ LinearMap.applyₗ ((1 : R), (0 : L)) ∘ₗ (shiftHom g hg).toLinearMap

/-- For a Lie superalgebra `g` with zero bracket, the algebra map `U(g) → U(g)[X]` that sends
`x ∈ g` to `x X`.  It multiplies the component of degree `n` of an element by `X ^ n`, so its
coefficients are the homogeneous components. -/
noncomputable def degreeSeries : UniversalEnveloping g →ₐ[R] Polynomial (UniversalEnveloping g) :=
  lift (g := g) ((Polynomial.monomial 1).restrictScalars R ∘ₗ ι g) fun i j x y hx hy => by
    have h := ι_mul_ι hx hy
    rw [hg, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero] at h
    rw [hg, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
    change Polynomial.monomial 1 _ * Polynomial.monomial 1 _ =
      _ • (Polynomial.monomial 1 _ * Polynomial.monomial 1 _)
    rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, h,
      Polynomial.smul_monomial]

/-- For a Lie superalgebra `g` with zero bracket, the linear map on `U(g)` that applies `f n` to
the component of degree `n`: `u ↦ ∑ₙ f n (uₙ)` for `u = ∑ₙ uₙ` with `uₙ` homogeneous of degree
`n`. -/
noncomputable def byDegree {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) : UniversalEnveloping g →ₗ[R] M :=
  Polynomial.lsum f ∘ₗ (degreeSeries g hg).toLinearMap

variable {g}

include hg in
/-- When the bracket is zero, homogeneous elements of `g` commute in `U(g)` up to the Koszul
sign. -/
theorem ι_mul_ι_of_bracket_eq_zero {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) : ι g x * ι g y = (-1 : R) ^ (i.val * j.val) • (ι g y * ι g x) := by
  have h := ι_mul_ι hx hy
  rwa [hg, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero] at h

/-- The operator attached to `x ∈ g`. -/
theorem shiftHom_ι (x : L) : shiftHom g hg (ι g x) = shift x := by
  rw [shiftHom, lift_ι]

/-- The image of `(1, 0)` under the operator attached to `x * u`, for `x ∈ g`. -/
theorem shiftHom_ι_mul_apply (x : L) (u : UniversalEnveloping g) :
    shiftHom g hg (ι g x * u) ((1 : R), (0 : L)) =
      ((0 : R), (shiftHom g hg u ((1 : R), (0 : L))).1 • x) := by
  rw [map_mul, shiftHom_ι]
  exact shift_apply x _

/-- The projection onto `g` vanishes at the unit. -/
theorem linearPart_one : linearPart g hg 1 = 0 := by
  simp [linearPart]

/-- The projection onto `g` of `x * u`, for `x ∈ g`, is `x` times the component of degree zero
of `u`. -/
theorem linearPart_ι_mul (x : L) (u : UniversalEnveloping g) :
    linearPart g hg (ι g x * u) = (shiftHom g hg u ((1 : R), (0 : L))).1 • x := by
  simp only [linearPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply]
  rw [shiftHom_ι_mul_apply]
  rfl

/-- The projection onto `g` is the identity on `g`. -/
theorem linearPart_ι (x : L) : linearPart g hg (ι g x) = x := by
  have h := linearPart_ι_mul hg x 1
  rwa [mul_one, map_one, Module.End.one_apply, one_smul] at h

/-- The projection onto `g` vanishes on products of at least two elements of `g`. -/
theorem linearPart_ι_mul_ι_mul (x y : L) (u : UniversalEnveloping g) :
    linearPart g hg (ι g x * (ι g y * u)) = 0 := by
  rw [linearPart_ι_mul, shiftHom_ι_mul_apply, zero_smul]

/-- The projection onto `g` vanishes on products of two elements of `g`. -/
theorem linearPart_ι_mul_ι (x y : L) : linearPart g hg (ι g x * ι g y) = 0 := by
  have h := linearPart_ι_mul_ι_mul hg x y 1
  rwa [mul_one] at h

/-- The projection onto `g` vanishes on the powers `xⁿ` of an element of `g` with `n ≥ 2`. -/
theorem linearPart_ι_pow (x : L) (n : ℕ) : linearPart g hg (ι g x ^ (n + 2)) = 0 := by
  rw [pow_succ', pow_succ', linearPart_ι_mul_ι_mul]

include hg in
/-- When the bracket is zero, the canonical map from `g` to `U(g)` is injective. -/
theorem ι_injective_of_bracket_eq_zero : Function.Injective (ι g) :=
  Function.LeftInverse.injective (g := linearPart g hg) (linearPart_ι hg)

/-- The degree series of `x ∈ g` is `x X`. -/
theorem degreeSeries_ι (x : L) : degreeSeries g hg (ι g x) = Polynomial.monomial 1 (ι g x) := by
  rw [degreeSeries, lift_ι]
  rfl

/-- The degree series of a product of two elements of `g` is that product times `X ^ 2`. -/
theorem degreeSeries_ι_mul_ι (x y : L) :
    degreeSeries g hg (ι g x * ι g y) = Polynomial.monomial 2 (ι g x * ι g y) := by
  rw [map_mul, degreeSeries_ι, degreeSeries_ι, Polynomial.monomial_mul_monomial]

/-- The degree series of the `n`-th power of an element of `g` is that power times `X ^ n`. -/
theorem degreeSeries_ι_pow (x : L) (n : ℕ) :
    degreeSeries g hg (ι g x ^ n) = Polynomial.monomial n (ι g x ^ n) := by
  rw [map_pow, degreeSeries_ι, Polynomial.monomial_pow, one_mul]

section ByDegree

variable {M : Type*} [AddCommGroup M] [Module R M] (f : ℕ → UniversalEnveloping g →ₗ[R] M)

/-- If the degree series of `u` is `u X ^ n`, then `byDegree g hg f u = f n u`. -/
theorem byDegree_of_degreeSeries {u : UniversalEnveloping g} {n : ℕ}
    (h : degreeSeries g hg u = Polynomial.monomial n u) : byDegree g hg f u = f n u := by
  rw [byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, Polynomial.lsum_apply,
    Polynomial.sum_monomial_index]
  exact map_zero _

/-- On the unit, `byDegree g hg f` is `f 0`. -/
theorem byDegree_one : byDegree g hg f 1 = f 0 1 := by
  apply byDegree_of_degreeSeries
  rw [map_one]
  rfl

/-- On `x ∈ g`, `byDegree g hg f` is `f 1`. -/
theorem byDegree_ι (x : L) : byDegree g hg f (ι g x) = f 1 (ι g x) :=
  byDegree_of_degreeSeries hg f (degreeSeries_ι hg x)

/-- On a product of two elements of `g`, `byDegree g hg f` is `f 2`. -/
theorem byDegree_ι_mul_ι (x y : L) : byDegree g hg f (ι g x * ι g y) = f 2 (ι g x * ι g y) :=
  byDegree_of_degreeSeries hg f (degreeSeries_ι_mul_ι hg x y)

/-- On the `n`-th power of an element of `g`, `byDegree g hg f` is `f n`. -/
theorem byDegree_ι_pow (x : L) (n : ℕ) : byDegree g hg f (ι g x ^ n) = f n (ι g x ^ n) :=
  byDegree_of_degreeSeries hg f (degreeSeries_ι_pow hg x n)

end ByDegree

end ZeroBracket

end UniversalEnveloping

end LieSuper
