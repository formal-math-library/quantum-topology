/-
Values of the coproduct, the counit and the convolution of the universal enveloping superalgebra.
-/
import Canon.LieSuper.Coproduct
import Canon.Lemmas.LieSuper.EnvelopingInduction
import Canon.Lemmas.LieSuper.ParityOperator
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Nat.Choose.Sum

/-!
# Lemmas on the coproduct of the universal enveloping superalgebra

Values of `LieSuper.UniversalEnveloping.comul`, `counit`, `convolve` and `convPow` on the unit,
on the image of `g`, on products of two homogeneous elements of `g` and on powers of an even
element.

* `comul_one`, `comul_ι`, `comul_ι_mul_ι`, `comul_ι_pow`: the coproduct.
* `comul_mul`: the coproduct is multiplicative for the product of the graded tensor square.
* `comul_ι_mul_of_even`, `comul_mul_of_even`: for a Lie algebra the coproduct is multiplicative
  for the ordinary product of the tensor square.
* `parityHom`, `comul_ι_mul`, `map_parityHom_comul`, `comul_coassoc`: the parity automorphism of
  `U(g)`, the coproduct of `x * u` for homogeneous `x ∈ g`, the coproduct is even and
  coassociative.
* `counit_ι`: the counit vanishes on `g`.
* `convolve_one`, `convolve_ι`, `convolve_ι_mul_ι`, `convolve_ι_pow`: the convolution.
* `convPow_one_ι`, `convPow_two_ι_mul_ι`, `convPow_ι_pow_self`: convolution powers of a map that
  vanishes at the unit, on products of as many elements of `g` as the order of the power.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The coproduct, as an algebra map into the graded tensor square, sends `x ∈ g` to the sum of
its images in the two factors. -/
theorem comulAlgHom_ι (x : L) :
    comulAlgHom g (ι g x) =
      GradedTensorProduct.includeLeft (part g) (part g) (ι g x) +
        GradedTensorProduct.includeRight (part g) (part g) (ι g x) := by
  rw [comulAlgHom, lift_ι]
  rfl

/-- The coproduct is the algebra map into the graded tensor square, read in the tensor square of
the underlying module. -/
theorem comul_apply (u : UniversalEnveloping g) :
    comul g u = (GradedTensorProduct.of R (part g) (part g)).symm (comulAlgHom g u) :=
  rfl

/-- The coproduct of the unit is `1 ⊗ 1`. -/
theorem comul_one : comul g 1 = (1 : UniversalEnveloping g) ⊗ₜ[R] (1 : UniversalEnveloping g) := by
  rw [comul_apply, map_one]
  rfl

/-- The coproduct of `x ∈ g` is `x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_ι (x : L) :
    comul g (ι g x) = ι g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι g x := by
  rw [comul_apply, comulAlgHom_ι, map_add]
  rfl

/-- The coproduct is multiplicative for the product of the graded tensor square. -/
theorem comul_mul (u v : UniversalEnveloping g) :
    GradedTensorProduct.of R (part g) (part g) (comul g (u * v)) =
      GradedTensorProduct.of R (part g) (part g) (comul g u) *
        GradedTensorProduct.of R (part g) (part g) (comul g v) := by
  simp only [comul_apply, LinearEquiv.apply_symm_apply, map_mul]

/-- The coproduct of a product of two homogeneous elements `x`, `y` of `g`:
`xy ⊗ 1 + x ⊗ y + (-1)^(|x| |y|) y ⊗ x + 1 ⊗ xy`. -/
theorem comul_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    comul g (ι g x * ι g y) =
      (ι g x * ι g y) ⊗ₜ[R] 1 + ι g x ⊗ₜ[R] ι g y +
        (-1 : R) ^ (i.val * j.val) • (ι g y ⊗ₜ[R] ι g x) + 1 ⊗ₜ[R] (ι g x * ι g y) := by
  rw [comul_apply, map_mul, comulAlgHom_ι, comulAlgHom_ι, add_mul, mul_add, mul_add,
    ← map_mul (GradedTensorProduct.includeLeft (part g) (part g)),
    ← map_mul (GradedTensorProduct.includeRight (part g) (part g)),
    includeLeft_mul_includeRight,
    includeRight_mul_includeLeft (part g) (part g) (ι_mem_part hy) (ι_mem_part hx)]
  simp only [map_add, map_smul]
  rw [add_assoc, add_assoc, add_assoc]
  rfl

/-- The images of an even element of `g` in the two factors of the graded tensor square
commute. -/
theorem commute_includeLeft_includeRight {x : L} (hx : x ∈ g.part 0) :
    Commute (GradedTensorProduct.includeLeft (part g) (part g) (ι g x))
      (GradedTensorProduct.includeRight (part g) (part g) (ι g x)) := by
  have h := includeRight_mul_includeLeft (part g) (part g) (ι_mem_part hx) (ι_mem_part hx)
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  rw [Commute, SemiconjBy, includeLeft_mul_includeRight, h]

/-- The coproduct of a power of an even element `x` of `g` is given by the binomial formula,
`Δ (xⁿ) = ∑ (n choose k) xᵏ ⊗ xⁿ⁻ᵏ`. -/
theorem comul_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    comul g (ι g x ^ n) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((ι g x ^ k) ⊗ₜ[R] (ι g x ^ (n - k))) := by
  rw [comul_apply, map_pow, comulAlgHom_ι, (commute_includeLeft_includeRight hx).add_pow,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow (GradedTensorProduct.includeLeft (part g) (part g)),
    ← map_pow (GradedTensorProduct.includeRight (part g) (part g)),
    includeLeft_mul_includeRight, ← nsmul_eq_mul', map_nsmul]
  rfl

/-- For an even element `x` of `g`, the coproduct of `x * u` is `x ⊗ 1 + 1 ⊗ x` times the
coproduct of `u`, for the ordinary product of the tensor square of the algebra `U(g)`. -/
theorem comul_ι_mul_of_even {x : L} (hx : x ∈ g.part 0) (u : UniversalEnveloping g) :
    comul g (ι g x * u) = (ι g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι g x) * comul g u := by
  have key : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
      (GradedTensorProduct.of R (part g) (part g)).symm
        (comulAlgHom g (ι g x) * GradedTensorProduct.of R (part g) (part g) t) =
          (ι g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι g x) * t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a b =>
      have h1 : GradedTensorProduct.includeLeft (part g) (part g) (ι g x) *
          GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b) = (ι g x * a) ᵍ⊗ₜ[R] (1 * b) :=
        tmul_even_mul_tmul (part g) (part g) (ι g x) (SetLike.one_mem_graded (part g)) a b
      have h2 : GradedTensorProduct.includeRight (part g) (part g) (ι g x) *
          GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b) = (1 * a) ᵍ⊗ₜ[R] (ι g x * b) :=
        tmul_even_mul_tmul (part g) (part g) 1 (ι_mem_part hx) a b
      rw [comulAlgHom_ι, add_mul, h1, h2, one_mul, one_mul, map_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        one_mul]
      rfl
    | add t t' ht ht' => rw [map_add, mul_add, map_add, ht, ht', mul_add]
  rw [← key (comul g u), comul_apply (ι g x * u), comul_apply u, LinearEquiv.apply_symm_apply,
    map_mul]

/-- For homogeneous `y ∈ g` of degree `j` and `a ∈ U(g)` of degree `i`, the product of
`Δ y = y ⊗ 1 + 1 ⊗ y` and `a ⊗ b` in the graded tensor square is
`y a ⊗ b + (-1)^(j i) a ⊗ y b`. -/
theorem comulAlgHom_ι_mul_tmul {i j : ZMod 2} {y : L} (hy : y ∈ g.part j)
    {a : UniversalEnveloping g} (ha : a ∈ part g i) (b : UniversalEnveloping g) :
    (GradedTensorProduct.of R (part g) (part g)).symm
        (comulAlgHom g (ι g y) * GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b)) =
      (ι g y * a) ⊗ₜ[R] b + (-1 : R) ^ (j.val * i.val) • (a ⊗ₜ[R] (ι g y * b)) := by
  have h1 : GradedTensorProduct.includeLeft (part g) (part g) (ι g y) *
      GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b) = (ι g y * a) ᵍ⊗ₜ[R] (1 * b) :=
    tmul_even_mul_tmul (part g) (part g) (ι g y) (SetLike.one_mem_graded (part g)) a b
  have h2 : GradedTensorProduct.includeRight (part g) (part g) (ι g y) *
      GradedTensorProduct.of R (part g) (part g) (a ⊗ₜ[R] b) =
        (-1 : R) ^ (j.val * i.val) • ((1 * a) ᵍ⊗ₜ[R] (ι g y * b) : part g ᵍ⊗[R] part g) :=
    tmul_mul_tmul_of_mem (part g) (part g) 1 (ι_mem_part hy) ha b
  rw [comulAlgHom_ι, add_mul, h1, h2, one_mul, one_mul, map_add, map_smul]
  rfl

/-- For a purely even Lie superalgebra, that is, for a Lie algebra, the coproduct is
multiplicative for the ordinary product of the tensor square of the algebra `U(g)`. -/
theorem comul_mul_of_even (h0 : g.part 0 = ⊤) (u v : UniversalEnveloping g) :
    comul g (u * v) = comul g u * comul g v := by
  induction u using induction_left with
  | one => rw [one_mul, comul_one, ← Algebra.TensorProduct.one_def, one_mul]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | smul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  | ι_mul x a ha =>
    have hx : x ∈ g.part 0 := h0 ▸ Submodule.mem_top
    rw [mul_assoc, comul_ι_mul_of_even hx, ha, comul_ι_mul_of_even hx, mul_assoc]

variable (g) in
/-- The parity automorphism of `U(g)`: the algebra map that is the identity on the even elements
of `g` and minus the identity on the odd ones. -/
noncomputable def parityHom : UniversalEnveloping g →ₐ[R] UniversalEnveloping g :=
  lift (g := g) (ι g ∘ₗ g.parityOperator) (by
    intro i j x y hx hy
    have hxy := ι_mul_ι hx hy
    simp only [LinearMap.comp_apply]
    rw [parityOperator_apply_of_mem g.part g.isCompl hx,
      parityOperator_apply_of_mem g.part g.isCompl hy,
      parityOperator_apply_of_mem g.part g.isCompl (g.bracket_mem i j x y hx hy), map_smul,
      map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, hxy, neg_one_pow_val_add,
      smul_add, smul_smul, smul_smul]
    congr 2
    ring)

/-- The parity automorphism multiplies the image of a homogeneous element of `g` of degree `i`
by `(-1) ^ i`. -/
theorem parityHom_ι {i : ZMod 2} {x : L} (hx : x ∈ g.part i) :
    parityHom g (ι g x) = (-1 : R) ^ i.val • ι g x := by
  rw [parityHom, lift_ι, LinearMap.comp_apply, parityOperator_apply_of_mem g.part g.isCompl hx,
    map_smul]

/-- The parity automorphism multiplies an element of `U(g)` of degree `i` by `(-1) ^ i`. -/
theorem parityHom_of_mem {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i) :
    parityHom g u = (-1 : R) ^ i.val • u := by
  refine part_induction_left (P := fun i u => parityHom g u = (-1 : R) ^ i.val • u) ?_ ?_ ?_ ?_
    ?_ hu
  · simp
  · intro i
    simp
  · intro i a b ha hb
    rw [map_add, ha, hb, smul_add]
  · intro i r a ha
    rw [map_smul, ha, smul_comm]
  · intro i j x u hx _ h
    rw [map_mul, parityHom_ι hx, h, smul_mul_smul_comm, neg_one_pow_val_add]

/-- The `n`-th power of the parity automorphism multiplies an element of degree `i` by
`(-1) ^ (n i)`. -/
theorem parityHom_pow_of_mem {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i)
    (n : ℕ) : ((parityHom g).toLinearMap ^ n) u = (-1 : R) ^ (n * i.val) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, AlgHom.toLinearMap_apply,
      parityHom_of_mem hu, smul_smul, ← pow_add]
    congr 2
    ring

/-- The coproduct of `y * u` for a homogeneous `y ∈ g` of degree `j`: in Sweedler notation,
`∑ y u' ⊗ u'' + (-1)^(j |u'|) u' ⊗ y u''`. -/
theorem comul_ι_mul {j : ZMod 2} {y : L} (hy : y ∈ g.part j) (u : UniversalEnveloping g) :
    comul g (ι g y * u) =
      TensorProduct.map (LinearMap.mulLeft R (ι g y)) LinearMap.id (comul g u) +
        TensorProduct.map ((parityHom g).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι g y))
          (comul g u) := by
  have key : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
      (GradedTensorProduct.of R (part g) (part g)).symm
        (comulAlgHom g (ι g y) * GradedTensorProduct.of R (part g) (part g) t) =
          TensorProduct.map (LinearMap.mulLeft R (ι g y)) LinearMap.id t +
            TensorProduct.map ((parityHom g).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι g y))
              t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, add_zero]
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn (part g) with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero, add_zero]
      | homogeneous c =>
        rw [comulAlgHom_ι_mul_tmul hy c.2 b, TensorProduct.map_tmul, TensorProduct.map_tmul,
          parityHom_pow_of_mem c.2, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          LinearMap.id_apply, TensorProduct.smul_tmul']
      | add c d hc hd =>
        rw [TensorProduct.add_tmul, map_add, mul_add, map_add, hc, hd, map_add, map_add]
        abel
    | add t t' ht ht' =>
      rw [map_add, mul_add, map_add, ht, ht', map_add, map_add]
      abel
  rw [← key (comul g u), comul_apply (ι g y * u), comul_apply u, LinearEquiv.apply_symm_apply,
    map_mul]

/-- The parity automorphism commutes with the coproduct: the coproduct is even. -/
theorem map_parityHom_comul (u : UniversalEnveloping g) :
    TensorProduct.map (parityHom g).toLinearMap (parityHom g).toLinearMap (comul g u) =
      comul g (parityHom g u) := by
  induction u using induction_left_of_mem_part with
  | one => rw [comul_one, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, comul_one]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | smul r u hu => rw [map_smul, map_smul, hu, map_smul, map_smul]
  | ι_mul j x hx u hu =>
    have key : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
        TensorProduct.map (parityHom g).toLinearMap (parityHom g).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft R (ι g x)) LinearMap.id t +
            TensorProduct.map ((parityHom g).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι g x))
              t) =
          (-1 : R) ^ j.val •
            (TensorProduct.map (LinearMap.mulLeft R (ι g x)) LinearMap.id
                (TensorProduct.map (parityHom g).toLinearMap (parityHom g).toLinearMap t) +
              TensorProduct.map ((parityHom g).toLinearMap ^ j.val)
                (LinearMap.mulLeft R (ι g x))
                (TensorProduct.map (parityHom g).toLinearMap (parityHom g).toLinearMap t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero, smul_zero]
      | tmul a b =>
        have hc : parityHom g (((parityHom g).toLinearMap ^ j.val) a) =
            ((parityHom g).toLinearMap ^ j.val) ((parityHom g).toLinearMap a) := by
          change (parityHom g).toLinearMap (((parityHom g).toLinearMap ^ j.val) a) = _
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
        simp only [TensorProduct.map_tmul, map_add, LinearMap.mulLeft_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, map_mul, parityHom_ι hx, smul_mul_assoc,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
        rw [hc]
        rfl
      | add t t' ht ht' =>
        simp only [map_add, smul_add] at ht ht' ⊢
        rw [add_add_add_comm, ht, ht']
        abel
    rw [comul_ι_mul hx, key, hu, map_mul, parityHom_ι hx, smul_mul_assoc, map_smul,
      comul_ι_mul hx]

/-- The powers of the parity automorphism commute with the coproduct. -/
theorem map_parityHom_pow_comul (n : ℕ) (u : UniversalEnveloping g) :
    TensorProduct.map ((parityHom g).toLinearMap ^ n) ((parityHom g).toLinearMap ^ n)
        (comul g u) =
      comul g (((parityHom g).toLinearMap ^ n) u) := by
  induction n generalizing u with
  | zero => simp only [pow_zero, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
  | succ n ih =>
    rw [pow_succ, TensorProduct.map_mul, Module.End.mul_apply, map_parityHom_comul, ih,
      Module.End.mul_apply, AlgHom.toLinearMap_apply]

/-- The coproduct of the universal enveloping superalgebra is coassociative:
`(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ` up to the associativity of the tensor product. -/
theorem comul_coassoc (u : UniversalEnveloping g) :
    TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g) (UniversalEnveloping g)
        (TensorProduct.map (comul g) LinearMap.id (comul g u)) =
      TensorProduct.map LinearMap.id (comul g) (comul g u) := by
  induction u using induction_left_of_mem_part with
  | one =>
    rw [comul_one, TensorProduct.map_tmul, TensorProduct.map_tmul, comul_one,
      TensorProduct.assoc_tmul]
    rfl
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add]
  | smul r u hu => rw [map_smul, map_smul, map_smul, hu, map_smul]
  | ι_mul j x hx u hu =>
    set E := (parityHom g).toLinearMap ^ j.val with hE
    set M := LinearMap.mulLeft R (ι g x) with hM
    -- the operator `x ⊗ 1 ⊗ 1 + ε ⊗ x ⊗ 1 + ε ⊗ ε ⊗ x` on the triple tensor product
    set T : Module.End R (UniversalEnveloping g ⊗[R]
        (UniversalEnveloping g ⊗[R] UniversalEnveloping g)) :=
      TensorProduct.map M LinearMap.id +
        TensorProduct.map E (TensorProduct.map M LinearMap.id) +
        TensorProduct.map E (TensorProduct.map E M) with hT
    have left : ∀ s : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
        ∀ b : UniversalEnveloping g,
        TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g)
            (UniversalEnveloping g)
          ((TensorProduct.map M LinearMap.id s + TensorProduct.map E M s) ⊗ₜ[R] b +
            TensorProduct.map E E s ⊗ₜ[R] M b) =
          T (TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g)
            (UniversalEnveloping g) (s ⊗ₜ[R] b)) := by
      intro s b
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero, TensorProduct.zero_tmul]
      | tmul c d =>
        simp only [hT, TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.add_apply,
          LinearMap.id_apply, TensorProduct.add_tmul, map_add]
      | add s s' hs hs' =>
        simp only [map_add, TensorProduct.add_tmul] at hs hs' ⊢
        rw [← hs, ← hs']
        abel
    have hl : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
        TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g)
            (UniversalEnveloping g)
          (TensorProduct.map (comul g) LinearMap.id
            (TensorProduct.map M LinearMap.id t + TensorProduct.map E M t)) =
          T (TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g)
            (UniversalEnveloping g) (TensorProduct.map (comul g) LinearMap.id t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | tmul a b =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, map_add, TensorProduct.map_tmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply,
          hM, LinearMap.mulLeft_apply, comul_ι_mul hx, ← hM, hE, ← map_parityHom_pow_comul,
          ← hE, ← left]
        rfl
      | add t t' ht ht' =>
        simp only [map_add] at ht ht' ⊢
        rw [← ht, ← ht']
        abel
    have hr : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
        TensorProduct.map LinearMap.id (comul g)
            (TensorProduct.map M LinearMap.id t + TensorProduct.map E M t) =
          T (TensorProduct.map LinearMap.id (comul g) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | tmul a b =>
        simp only [hT, TensorProduct.map_tmul, map_add, LinearMap.id_apply, LinearMap.add_apply,
          hM, LinearMap.mulLeft_apply, comul_ι_mul hx, TensorProduct.tmul_add]
        abel
      | add t t' ht ht' =>
        simp only [map_add] at ht ht' ⊢
        rw [← ht, ← ht']
        abel
    rw [comul_ι_mul hx, hl, hr, hu]

variable (g) in
/-- The counit vanishes on `g`. -/
theorem counit_ι (x : L) : counit g (ι g x) = 0 := by
  rw [counit, lift_ι]
  rfl

/-- The counit vanishes on the odd part of `U(g)`. -/
theorem counit_of_mem_part_one {u : UniversalEnveloping g} (hu : u ∈ part g 1) :
    counit g u = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, -, hsum, rfl⟩ := hv
    rcases l with _ | ⟨p, l⟩
    · simp at hsum
    · rw [List.map_cons, List.prod_cons, map_mul, counit_ι, zero_mul]
  | zero => exact map_zero _
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul r v _ hv => rw [map_smul, hv, smul_zero]

/-- The coproduct is cocommutative in the graded sense: the symmetric braiding of the graded
tensor square, `a ⊗ b ↦ (-1)^(|a| |b|) b ⊗ a`, fixes the coproduct of every element. -/
theorem comm_comulAlgHom (u : UniversalEnveloping g) :
    GradedTensorProduct.comm (part g) (part g) (comulAlgHom g u) = comulAlgHom g u := by
  have key : ∀ (i : ZMod 2) (x : L), x ∈ g.part i →
      GradedTensorProduct.comm (part g) (part g) (comulAlgHom g (ι g x)) =
        comulAlgHom g (ι g x) := by
    intro i x hx
    have h1 := GradedTensorProduct.comm_coe_tmul_coe (R := R) (part g) (part g)
      (⟨ι g x, ι_mem_part hx⟩ : part g i) (⟨1, SetLike.one_mem_graded (part g)⟩ : part g 0)
    have h2 := GradedTensorProduct.comm_coe_tmul_coe (R := R) (part g) (part g)
      (⟨1, SetLike.one_mem_graded (part g)⟩ : part g 0) (⟨ι g x, ι_mem_part hx⟩ : part g i)
    simp only [zero_mul, mul_zero, uzpow_zero, one_smul] at h1 h2
    rw [comulAlgHom_ι, map_add, add_comm]
    exact congrArg₂ (· + ·) h2 h1
  have h : (GradedTensorProduct.comm (part g) (part g)).toAlgHom.comp (comulAlgHom g) =
      comulAlgHom g := by
    apply hom_ext
    ext x
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_add]
    exact congrArg₂ (· + ·) (key 0 a ha) (key 1 b hb)
  exact AlgHom.congr_fun h u

section CounitLaw

/-- The algebra map `a ⊗ b ↦ ε(a) b` from the graded tensor square of `U(g)` to `U(g)`. -/
noncomputable def counitLeft (g : LieSuperalgebraB R L) :
    part g ᵍ⊗[R] part g →ₐ[R] UniversalEnveloping g :=
  GradedTensorProduct.lift (part g) (part g)
    ((Algebra.ofId R (UniversalEnveloping g)).comp (counit g)) (AlgHom.id R _) (by
      have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
      intro i j a b
      rcases hcases i with rfl | rfl
      · rw [mul_zero, uzpow_zero, one_smul]
        exact Algebra.commutes (counit g (a : UniversalEnveloping g)) (b : UniversalEnveloping g)
      · have h0 : counit g (a : UniversalEnveloping g) = 0 := counit_of_mem_part_one a.2
        simp only [AlgHom.comp_apply, h0, map_zero, zero_mul, mul_zero, smul_zero])

/-- The algebra map `a ⊗ b ↦ a ε(b)` from the graded tensor square of `U(g)` to `U(g)`. -/
noncomputable def counitRight (g : LieSuperalgebraB R L) :
    part g ᵍ⊗[R] part g →ₐ[R] UniversalEnveloping g :=
  GradedTensorProduct.lift (part g) (part g) (AlgHom.id R _)
    ((Algebra.ofId R (UniversalEnveloping g)).comp (counit g)) (by
      have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
      intro i j a b
      rcases hcases j with rfl | rfl
      · rw [zero_mul, uzpow_zero, one_smul]
        exact (Algebra.commutes (counit g (b : UniversalEnveloping g))
          (a : UniversalEnveloping g)).symm
      · have h0 : counit g (b : UniversalEnveloping g) = 0 := counit_of_mem_part_one b.2
        simp only [AlgHom.comp_apply, h0, map_zero, zero_mul, mul_zero, smul_zero])

/-- The counit is a left unit for the coproduct: `∑ ε(u') u'' = u` for `Δ u = ∑ u' ⊗ u''`. -/
theorem counit_convolve_id (u : UniversalEnveloping g) :
    convolve g (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ (counit g).toLinearMap)
      LinearMap.id u = u := by
  have h : (counitLeft g).comp (comulAlgHom g) = AlgHom.id R _ := by
    apply hom_ext
    ext x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgHom.id_apply, comulAlgHom_ι, map_add, counitLeft,
      GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      GradedTensorProduct.lift_tmul, counit_ι, map_zero, map_one, zero_mul, one_mul, zero_add]
  exact AlgHom.congr_fun h u

/-- The counit is a right unit for the coproduct: `∑ u' ε(u'') = u` for `Δ u = ∑ u' ⊗ u''`. -/
theorem id_convolve_counit (u : UniversalEnveloping g) :
    convolve g LinearMap.id
      (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ (counit g).toLinearMap) u = u := by
  have h : (counitRight g).comp (comulAlgHom g) = AlgHom.id R _ := by
    apply hom_ext
    ext x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgHom.id_apply, comulAlgHom_ι, map_add, counitRight,
      GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      GradedTensorProduct.lift_tmul, counit_ι, map_zero, map_one, mul_zero, mul_one, add_zero]
  exact AlgHom.congr_fun h u

end CounitLaw

section Convolution

variable {A : Type*} [Ring A] [Algebra R A] (f h : UniversalEnveloping g →ₗ[R] A)

/-- The convolution of `f` and `h` at `u` is the product applied to `(f ⊗ h) (Δ u)`. -/
theorem convolve_apply (u : UniversalEnveloping g) :
    convolve g f h u = LinearMap.mul' R A (TensorProduct.map f h (comul g u)) :=
  rfl

/-- The convolution at the unit. -/
theorem convolve_one : convolve g f h 1 = f 1 * h 1 := by
  rw [convolve_apply, comul_one, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The convolution at `x ∈ g`. -/
theorem convolve_ι (x : L) :
    convolve g f h (ι g x) = f (ι g x) * h 1 + f 1 * h (ι g x) := by
  rw [convolve_apply, comul_ι, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.mul'_apply]

/-- The convolution at a product of two homogeneous elements of `g`. -/
theorem convolve_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    convolve g f h (ι g x * ι g y) =
      f (ι g x * ι g y) * h 1 + f (ι g x) * h (ι g y) +
        (-1 : R) ^ (i.val * j.val) • (f (ι g y) * h (ι g x)) + f 1 * h (ι g x * ι g y) := by
  rw [convolve_apply, comul_ι_mul_ι hx hy]
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The convolution at a power of an even element of `g`. -/
theorem convolve_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    convolve g f h (ι g x ^ n) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • (f (ι g x ^ k) * h (ι g x ^ (n - k))) := by
  rw [convolve_apply, comul_ι_pow hx]
  simp only [map_sum, map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The zeroth convolution power is the counit followed by the unit of the algebra. -/
theorem convPow_zero_apply (u : UniversalEnveloping g) :
    convPow g f 0 u = algebraMap R A (counit g u) :=
  rfl

/-- The convolution powers are defined by convolving with `f` on the left. -/
theorem convPow_succ (n : ℕ) : convPow g f (n + 1) = convolve g f (convPow g f n) :=
  Function.iterate_succ_apply' _ _ _

/-- The zeroth convolution power at the unit is the unit. -/
theorem convPow_zero_one : convPow g f 0 1 = 1 := by
  rw [convPow_zero_apply, map_one, map_one]

/-- The zeroth convolution power vanishes on products with an element of `g`. -/
theorem convPow_zero_ι_mul (x : L) (u : UniversalEnveloping g) :
    convPow g f 0 (ι g x * u) = 0 := by
  rw [convPow_zero_apply, map_mul, counit_ι, zero_mul, map_zero]

/-- The zeroth convolution power vanishes on `g`. -/
theorem convPow_zero_ι (x : L) : convPow g f 0 (ι g x) = 0 := by
  rw [convPow_zero_apply, counit_ι, map_zero]

/-- The zeroth convolution power vanishes on the positive powers of an element of `g`. -/
theorem convPow_zero_ι_pow (x : L) (n : ℕ) : convPow g f 0 (ι g x ^ (n + 1)) = 0 := by
  rw [pow_succ', convPow_zero_ι_mul]

variable {f}

/-- The positive convolution powers of a map that vanishes at the unit vanish at the unit. -/
theorem convPow_succ_one (h1 : f 1 = 0) (n : ℕ) : convPow g f (n + 1) 1 = 0 := by
  rw [convPow_succ, convolve_one, h1, zero_mul]

/-- The first convolution power of a map that vanishes at the unit is that map on `g`. -/
theorem convPow_one_ι (h1 : f 1 = 0) (x : L) : convPow g f 1 (ι g x) = f (ι g x) := by
  rw [convPow_succ, convolve_ι, convPow_zero_one, convPow_zero_ι, h1, mul_one, mul_zero,
    add_zero]

/-- The first convolution power of a map that vanishes at the unit is that map on products of
two homogeneous elements of `g`. -/
theorem convPow_one_ι_mul_ι (h1 : f 1 = 0) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) : convPow g f 1 (ι g x * ι g y) = f (ι g x * ι g y) := by
  rw [convPow_succ, convolve_ι_mul_ι _ _ hx hy, convPow_zero_one, convPow_zero_ι,
    convPow_zero_ι, convPow_zero_ι_mul, h1, mul_one, mul_zero, mul_zero, mul_zero, smul_zero,
    add_zero, add_zero, add_zero]

/-- The second convolution power of a map `f` that vanishes at the unit, at a product of two
homogeneous elements `x`, `y` of `g`, is `f x f y + (-1)^(|x| |y|) f y f x`. -/
theorem convPow_two_ι_mul_ι (h1 : f 1 = 0) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    convPow g f 2 (ι g x * ι g y) =
      f (ι g x) * f (ι g y) + (-1 : R) ^ (i.val * j.val) • (f (ι g y) * f (ι g x)) := by
  rw [convPow_succ, convolve_ι_mul_ι _ _ hx hy, convPow_succ_one h1, convPow_one_ι h1,
    convPow_one_ι h1, h1, mul_zero, zero_mul, zero_add, add_zero]

/-- The first convolution power of a map is that map on the powers of an even element of `g`. -/
theorem convPow_one_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    convPow g f 1 (ι g x ^ n) = f (ι g x ^ n) := by
  rw [convPow_succ, convolve_ι_pow _ _ hx, Finset.sum_eq_single n]
  · rw [Nat.choose_self, Nat.sub_self, pow_zero, convPow_zero_one, mul_one, one_smul]
  · intro m hm hmn
    have hlt : m < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hmn
    obtain ⟨d, hd⟩ : ∃ d, n - m = d + 1 := ⟨n - m - 1, by omega⟩
    rw [hd, convPow_zero_ι_pow, mul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- Let `f` vanish at the unit and at the powers `xᵐ`, `m ≥ 2`, of an even element `x` of `g`.
Then the `n`-th convolution power of `f` sends `xⁿ` to `n! (f x)ⁿ`. -/
theorem convPow_ι_pow_self (h1 : f 1 = 0) {x : L} (hx : x ∈ g.part 0)
    (h2 : ∀ m : ℕ, f (ι g x ^ (m + 2)) = 0) (n : ℕ) :
    convPow g f n (ι g x ^ n) = n.factorial • f (ι g x) ^ n := by
  induction n with
  | zero => rw [pow_zero, convPow_zero_one, pow_zero, Nat.factorial_zero, one_smul]
  | succ n ih =>
    rw [convPow_succ, convolve_ι_pow _ _ hx, Finset.sum_eq_single 1]
    · rw [Nat.choose_one_right, pow_one, Nat.add_sub_cancel, ih, Nat.factorial_succ, pow_succ',
        mul_smul_comm, smul_smul]
    · intro m _ hm
      rcases m with _ | _ | m
      · rw [pow_zero, h1, zero_mul, smul_zero]
      · exact absurd rfl hm
      · rw [h2, zero_mul, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

/-- The second convolution power of a map on the powers of an even element of `g`. -/
theorem convPow_two_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    convPow g f 2 (ι g x ^ n) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • (f (ι g x ^ k) * f (ι g x ^ (n - k))) := by
  rw [convPow_succ, convolve_ι_pow _ _ hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [convPow_one_ι_pow hx]

/-- Let `f` vanish at the unit and at an even element `x` of `g`, so that `f` has no terms of
degree less than two along `x`.  Then the `m`-th convolution power of `f` vanishes at `xⁿ` for
`n < 2 m`. -/
theorem convPow_ι_pow_of_lt (h1 : f 1 = 0) {x : L} (hx : x ∈ g.part 0) (hι : f (ι g x) = 0)
    {m n : ℕ} (hn : n < 2 * m) : convPow g f m (ι g x ^ n) = 0 := by
  induction m generalizing n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
    rw [convPow_succ, convolve_ι_pow _ _ hx]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rcases i with _ | _ | i
    · rw [pow_zero, h1, zero_mul, smul_zero]
    · rw [pow_one, hι, zero_mul, smul_zero]
    · rw [ih (by omega), mul_zero, smul_zero]

end Convolution

section EvenGenerator

variable {A : Type*} [Ring A] [Algebra R A] (f h : UniversalEnveloping g →ₗ[R] A)

/-- The convolution at `x * u` for an even `x ∈ g`: `x` goes to the first or to the second
tensor factor of the coproduct of `u`. -/
theorem convolve_ι_mul_of_even {x : L} (hx : x ∈ g.part 0) (u : UniversalEnveloping g) :
    convolve g f h (ι g x * u) =
      convolve g (f ∘ₗ LinearMap.mulLeft R (ι g x)) h u +
        convolve g f (h ∘ₗ LinearMap.mulLeft R (ι g x)) u := by
  rw [convolve_apply, convolve_apply, convolve_apply, comul_ι_mul_of_even hx, add_mul, map_add,
    map_add]
  generalize comul g u = t
  congr 1
  · induction t using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      rfl
    | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, map_add, map_add]
  · induction t using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      rfl
    | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, map_add, map_add]

/-- A factor on the left of the first map comes out of the convolution. -/
theorem convolve_mulLeft_comp (a : A) (u : UniversalEnveloping g) :
    convolve g (LinearMap.mulLeft R a ∘ₗ f) h u = a * convolve g f h u := by
  rw [convolve_apply, convolve_apply]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht, mul_add]

/-- A factor on the left of the second map comes out of the convolution if it commutes with the
values of the first map. -/
theorem convolve_comp_mulLeft_of_commute (a : A) (hc : ∀ v, Commute a (f v))
    (u : UniversalEnveloping g) :
    convolve g f (LinearMap.mulLeft R a ∘ₗ h) u = a * convolve g f h u := by
  rw [convolve_apply, convolve_apply]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← (hc b).eq, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht, mul_add]

end EvenGenerator

section LinearPart

variable (hg : g.bracket = 0)

/-- When the bracket is zero, the operator on `R × L` attached to `u` sends `(1, 0)` to a pair
whose first entry is the counit of `u`, its component of degree zero. -/
theorem shiftHom_apply_fst (u : UniversalEnveloping g) :
    (shiftHom g hg u ((1 : R), (0 : L))).1 = counit g u := by
  induction u using induction_left with
  | one => rw [map_one, map_one, Module.End.one_apply]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, Prod.fst_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, LinearMap.smul_apply, Prod.smul_fst, ha]
  | ι_mul x a _ => rw [shiftHom_ι_mul_apply, map_mul, counit_ι, zero_mul]

/-- When the bracket is zero, the projection onto `g` of `x * u`, for `x ∈ g`, is the counit of
`u` times `x`. -/
theorem linearPart_ι_mul_eq_counit_smul (x : L) (u : UniversalEnveloping g) :
    linearPart g hg (ι g x * u) = counit g u • x := by
  rw [linearPart_ι_mul, shiftHom_apply_fst]

/-- The projection onto `g` preserves the degree: it sends the elements of degree `i` of `U(g)`
to elements of degree `i` of `g`. -/
theorem linearPart_mem_part {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i) :
    linearPart g hg u ∈ g.part i := by
  refine part_induction_left (P := fun i u => linearPart g hg u ∈ g.part i) ?_ ?_ ?_ ?_ ?_ hu
  · rw [linearPart_one]
    exact Submodule.zero_mem _
  · intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro i r a ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha
  · intro i j x u hx hu _
    rw [linearPart_ι_mul_eq_counit_smul]
    have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
    rcases hcases i with rfl | rfl
    · rw [add_zero]
      exact Submodule.smul_mem _ _ hx
    · rw [counit_of_mem_part_one hu, zero_smul]
      exact Submodule.zero_mem _

end LinearPart

section Bilinear

variable {A : Type*} [Ring A] [Algebra R A]

/-- The convolution is additive in the first map. -/
theorem convolve_add_left (f f' h : UniversalEnveloping g →ₗ[R] A) :
    convolve g (f + f') h = convolve g f h + convolve g f' h := by
  ext u
  rw [LinearMap.add_apply, convolve_apply, convolve_apply, convolve_apply,
    TensorProduct.map_add_left, LinearMap.add_apply, map_add]

/-- The convolution is additive in the second map. -/
theorem convolve_add_right (f h h' : UniversalEnveloping g →ₗ[R] A) :
    convolve g f (h + h') = convolve g f h + convolve g f h' := by
  ext u
  rw [LinearMap.add_apply, convolve_apply, convolve_apply, convolve_apply,
    TensorProduct.map_add_right, LinearMap.add_apply, map_add]

/-- The convolution is homogeneous in the first map. -/
theorem convolve_smul_left (c : R) (f h : UniversalEnveloping g →ₗ[R] A) :
    convolve g (c • f) h = c • convolve g f h := by
  ext u
  rw [LinearMap.smul_apply, convolve_apply, convolve_apply, TensorProduct.map_smul_left,
    LinearMap.smul_apply, map_smul]

/-- A factor on the right of the second map comes out of the convolution. -/
theorem convolve_mulRight_comp (a : A) (f h : UniversalEnveloping g →ₗ[R] A)
    (u : UniversalEnveloping g) :
    convolve g f (LinearMap.mulRight R a ∘ₗ h) u = convolve g f h u * a := by
  rw [convolve_apply, convolve_apply]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht, add_mul]

/-- A factor between the two maps of a convolution can be moved from the first to the second. -/
theorem convolve_mulRight_comp_left (a : A) (f h : UniversalEnveloping g →ₗ[R] A)
    (u : UniversalEnveloping g) :
    convolve g (LinearMap.mulRight R a ∘ₗ f) h u = convolve g f (LinearMap.mulLeft R a ∘ₗ h) u := by
  rw [convolve_apply, convolve_apply]
  generalize comul g u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- The commutator with an element `a` of the algebra is a derivation for the convolution:
`[a, f * h] = [a, f] * h + f * [a, h]`. -/
theorem mul_convolve_sub_convolve_mul (a : A) (f h : UniversalEnveloping g →ₗ[R] A)
    (u : UniversalEnveloping g) :
    a * convolve g f h u - convolve g f h u * a =
      convolve g (LinearMap.mulLeft R a ∘ₗ f - LinearMap.mulRight R a ∘ₗ f) h u +
        convolve g f (LinearMap.mulLeft R a ∘ₗ h - LinearMap.mulRight R a ∘ₗ h) u := by
  rw [sub_eq_add_neg (LinearMap.mulLeft R a ∘ₗ f), sub_eq_add_neg (LinearMap.mulLeft R a ∘ₗ h),
    convolve_add_left, convolve_add_right, LinearMap.add_apply, LinearMap.add_apply,
    convolve_mulLeft_comp, ← neg_one_smul R (LinearMap.mulRight R a ∘ₗ f),
    ← neg_one_smul R (LinearMap.mulRight R a ∘ₗ h), convolve_smul_left, LinearMap.smul_apply,
    convolve_mulRight_comp_left]
  have hr : convolve g f ((-1 : R) • (LinearMap.mulRight R a ∘ₗ h)) u =
      -(convolve g f h u * a) := by
    rw [← convolve_mulRight_comp, convolve_apply, convolve_apply, TensorProduct.map_smul_right,
      LinearMap.smul_apply, map_smul, neg_one_smul]
  rw [hr, neg_one_smul]
  abel

/-- The convolution with the zero map on the left is zero. -/
theorem convolve_zero_left (h : UniversalEnveloping g →ₗ[R] A) :
    convolve g (0 : UniversalEnveloping g →ₗ[R] A) h = 0 := by
  ext u
  rw [convolve_apply, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- The positive convolution powers of the zero map are zero. -/
theorem convPow_zero_map_succ (n : ℕ) :
    convPow g (0 : UniversalEnveloping g →ₗ[R] A) (n + 1) = 0 := by
  rw [convPow_succ, convolve_zero_left]

end Bilinear

section ByDegreeMore

variable (hg : g.bracket = 0) {M : Type*} [AddCommGroup M] [Module R M]

/-- The value of `Polynomial.lsum f` on a monomial. -/
theorem lsum_monomial {A : Type*} [Semiring A] [Module R A] (f : ℕ → A →ₗ[R] M) (n : ℕ)
    (a : A) : Polynomial.lsum f (Polynomial.monomial n a) = f n a := by
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  exact map_zero _

/-- The degree series of `x * u`, for `x ∈ g`, is `x X` times the degree series of `u`. -/
theorem degreeSeries_ι_mul (x : L) (u : UniversalEnveloping g) :
    degreeSeries g hg (ι g x * u) = Polynomial.monomial 1 (ι g x) * degreeSeries g hg u := by
  rw [map_mul, degreeSeries_ι]

/-- On `x * u`, for `x ∈ g`, the map `byDegree g hg f` applies `f (n + 1)` to `x` times the
component of degree `n` of `u`. -/
theorem byDegree_ι_mul (f : ℕ → UniversalEnveloping g →ₗ[R] M) (x : L)
    (u : UniversalEnveloping g) :
    byDegree g hg f (ι g x * u) =
      byDegree g hg (fun n => f (n + 1) ∘ₗ LinearMap.mulLeft R (ι g x)) u := by
  rw [byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply, degreeSeries_ι_mul, byDegree,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize degreeSeries g hg u = q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n b =>
    rw [Polynomial.monomial_mul_monomial, lsum_monomial, lsum_monomial, add_comm 1 n]
    rfl

/-- `byDegree g hg` is additive in the family of maps. -/
theorem byDegree_add (f f' : ℕ → UniversalEnveloping g →ₗ[R] M) (u : UniversalEnveloping g) :
    byDegree g hg (fun n => f n + f' n) u = byDegree g hg f u + byDegree g hg f' u := by
  rw [byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply, byDegree, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  generalize degreeSeries g hg u = q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; abel
  | monomial n b => rw [lsum_monomial, lsum_monomial, lsum_monomial, LinearMap.add_apply]

/-- A linear map applied after `byDegree g hg f` can be applied to each `f n`. -/
theorem byDegree_comp_left {M' : Type*} [AddCommGroup M'] [Module R M'] (T : M →ₗ[R] M')
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) (u : UniversalEnveloping g) :
    byDegree g hg (fun n => T ∘ₗ f n) u = T (byDegree g hg f u) := by
  rw [byDegree, LinearMap.comp_apply, AlgHom.toLinearMap_apply, byDegree, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  generalize degreeSeries g hg u = q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n b => rw [lsum_monomial, lsum_monomial, LinearMap.comp_apply]

/-- For a constant family of maps, `byDegree g hg` is the map of the family: an element is the
sum of its homogeneous components. -/
theorem byDegree_const (f : UniversalEnveloping g →ₗ[R] M) : byDegree g hg (fun _ => f) = f := by
  ext u
  induction u using induction_left generalizing f with
  | one => rw [byDegree_one]
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | smul r a ha => rw [map_smul, ha, map_smul]
  | ι_mul x v hv => rw [byDegree_ι_mul, hv, LinearMap.comp_apply, LinearMap.mulLeft_apply]

end ByDegreeMore

section Monomials

variable {A : Type*} [Ring A] [Algebra R A]

/-- The counit is a left unit for the convolution with any linear map: `∑ ε(u') h(u'') = h(u)`
for `Δ u = ∑ u' ⊗ u''`. -/
theorem counit_convolve (h : UniversalEnveloping g →ₗ[R] A) (u : UniversalEnveloping g) :
    convolve g (Algebra.linearMap R A ∘ₗ (counit g).toLinearMap) h u = h u := by
  have key : ∀ t : UniversalEnveloping g ⊗[R] UniversalEnveloping g,
      LinearMap.mul' R A (TensorProduct.map
        (Algebra.linearMap R A ∘ₗ (counit g).toLinearMap) h t) =
      h (LinearMap.mul' R (UniversalEnveloping g) (TensorProduct.map
        (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ (counit g).toLinearMap)
        LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Algebra.linearMap_apply, LinearMap.id_apply]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add, map_add]
  have h0 := counit_convolve_id (g := g) u
  rw [convolve_apply] at h0
  rw [convolve_apply, key, h0]

variable (hg : g.bracket = 0)

/-- For a linear map `φ` on `g`, read as a map on `U(g)` that vanishes off degree one, the
convolution of `φ` and `h` at a product `y₀ ⋯ yₘ` of even elements of `g` is the sum over `i` of
`φ (yᵢ)` times the value of `h` at the product without `yᵢ`. -/
theorem convolve_linearPart_prod (φ : L →ₗ[R] A) (h : UniversalEnveloping g →ₗ[R] A) (m : ℕ)
    (y : Fin (m + 1) → L) (hy : ∀ i, y i ∈ g.part 0) :
    convolve g (φ ∘ₗ linearPart g hg) h (List.ofFn fun i => ι g (y i)).prod =
      ∑ i : Fin (m + 1), φ (y i) * h (List.ofFn fun j => ι g (y (i.succAbove j))).prod := by
  have hfirst : ∀ (h : UniversalEnveloping g →ₗ[R] A) (x : L) (v : UniversalEnveloping g),
      convolve g ((φ ∘ₗ linearPart g hg) ∘ₗ LinearMap.mulLeft R (ι g x)) h v = φ x * h v := by
    intro h x v
    have e : (φ ∘ₗ linearPart g hg) ∘ₗ LinearMap.mulLeft R (ι g x) =
        LinearMap.mulLeft R (φ x) ∘ₗ (Algebra.linearMap R A ∘ₗ (counit g).toLinearMap) := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
        Algebra.linearMap_apply]
      rw [linearPart_ι_mul_eq_counit_smul, map_smul, Algebra.smul_def]
      exact Algebra.commutes _ _
    rw [e, convolve_mulLeft_comp, counit_convolve]
  induction m generalizing h with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      convolve_ι_mul_of_even _ _ (hy 0), hfirst, convolve_one, LinearMap.comp_apply,
      linearPart_one, map_zero, zero_mul, add_zero, Fin.sum_univ_one, List.ofFn_zero,
      List.prod_nil]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, convolve_ι_mul_of_even _ _ (hy 0), hfirst,
      ih (h := h ∘ₗ LinearMap.mulLeft R (ι g (y 0))) (y := fun i => y i.succ)
        (hy := fun i => hy i.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, List.ofFn_succ (n := m), List.prod_cons]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

/-- The degree series of a product of `m` elements of `g` is that product times `X ^ m`. -/
theorem degreeSeries_prod (m : ℕ) (y : Fin m → L) :
    degreeSeries g hg (List.ofFn fun i => ι g (y i)).prod =
      Polynomial.monomial m (List.ofFn fun i => ι g (y i)).prod := by
  induction m with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, map_one]
    rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, degreeSeries_ι_mul, ih (fun i => y i.succ),
      Polynomial.monomial_mul_monomial, add_comm]

/-- On a product of `m` elements of `g`, `byDegree g hg f` is `f m`. -/
theorem byDegree_prod {M : Type*} [AddCommGroup M] [Module R M]
    (f : ℕ → UniversalEnveloping g →ₗ[R] M) (m : ℕ) (y : Fin m → L) :
    byDegree g hg f (List.ofFn fun i => ι g (y i)).prod =
      f m (List.ofFn fun i => ι g (y i)).prod :=
  byDegree_of_degreeSeries hg f (degreeSeries_prod hg m y)

end Monomials

end UniversalEnveloping

end LieSuper
